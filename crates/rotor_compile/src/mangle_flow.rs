//! `--mangle-config`: property renaming decided by boundary flow.
//!
//! One JSON file carries every setting, so a new one never needs another command-line flag. Paths
//! inside it resolve against the file's own directory, which keeps a config readable from any
//! working directory.
//!
//! Shape:
//!
//! ```json
//! {
//!   "version": 1,
//!   "entries": ["src/client/client.client.ts"],
//!   "ownedRoots": [],
//!   "keepNames": [],
//!   "keepNameFiles": ["scripts/javascript/engineNames.json"],
//!   "passThrough": ["@rbxts/react#useMemo"],
//!   "report": "out/mangle.flow.json",
//!   "decisionsOut": "mangle.decisions.json",
//!   "decisions": "mangle.decisions.json",
//!   "analyzeOnly": false,
//!   "release": "1.4.0",
//!   "keyFile": ".secrets/mangle.key",
//!   "keyEnv": "PROPERTY_RENAMING_KEY"
//! }
//! ```
//!
//! Every field but `version` is optional. Parsing is strict about the ones present: a malformed
//! config must fail the build, because silently renaming nothing is the failure nobody notices.
//!
//! The two halves of a release build:
//!
//! - One analysis over everything the build owns writes `decisionsOut` and, with `analyzeOnly`,
//!   emits nothing.
//! - Each compile reads `decisions` instead of analysing, so a game and its packages compiled
//!   separately agree on every spelling. A compile whose sources the analysis did not see fails.
//!
//! Renaming happens only when `release` is set. Each renamed spelling's token is an HMAC of the
//! spelling under the secret key and the release, so the same source and key always give the same
//! build and nothing on disk maps a token back to its name. Without the key the build fails.

use std::collections::{BTreeMap, BTreeSet};

use rotor_support::gopath;
use rotor_transformer::{FlowAnalysis, FlowOptions};
use rotor_tsrs::compiler::Program;
use sha2::{Digest, Sha256};

use crate::compile::{Error, Failure};
use crate::package_layout::hex_sha256;

/// A parsed `--mangle-config` file.
#[derive(Clone, Debug, Default)]
pub struct MangleConfig {
	/// Absolute entry files whose import closure decides what is renamed.
	pub entries: Vec<String>,
	/// Absolute directories whose non-declaration files this build owns.
	pub owned_roots: Vec<String>,
	/// Spellings that keep their names whatever the analysis concludes.
	pub keep_names: BTreeSet<String>,
	/// Library functions, as `package#name`, that hand values through without reading their keys.
	pub pass_through: BTreeSet<String>,
	/// Where to write the analysis as JSON, when set.
	pub report: Option<String>,
	/// Where to write the decisions for later compiles, when set.
	pub decisions_out: Option<String>,
	/// Decisions to compile with instead of analysing, when set.
	pub decisions: Option<String>,
	/// Stop after the analysis: write the report and decisions, emit nothing.
	pub analyze_only: bool,
	/// The release the tokens belong to. Renaming is off without it.
	pub release: Option<String>,
	/// A file holding the secret key.
	pub key_file: Option<String>,
	/// An environment variable holding the secret key; read before `key_file`.
	pub key_env: Option<String>,
}

/// The shortest key accepted, in bytes. A short key would let anyone holding the open-source
/// compiler guess it and read every name back.
const MINIMUM_KEY_BYTES: usize = 32;

impl MangleConfig {
	/// Reads and validates a config file.
	///
	/// # Errors
	///
	/// Returns a [`Failure`] when the file, or a keep-name file it names, cannot be read or does
	/// not have the documented shape.
	pub fn load(path: &str) -> Result<Self, Failure> {
		let fail = |message: String| Failure::bare(Error::message(format!("mangle config {path}: {message}")));
		let text = std::fs::read_to_string(path).map_err(|error| fail(format!("cannot read: {error}")))?;
		let base = gopath::dir(&absolute_path(path).map_err(fail)?);
		let mut config = Self::parse(&text, &base).map_err(fail)?;
		config.read_keep_name_files(&text, &base).map_err(fail)?;
		Ok(config)
	}

	/// Parses config text, resolving its paths against `base`. Keep-name files are not read.
	///
	/// # Errors
	///
	/// Returns the reason the text is not a well-formed config.
	pub fn parse(text: &str, base: &str) -> Result<Self, String> {
		let object = root_object(text)?;
		if object.get("version").and_then(serde_json::Value::as_u64) != Some(1) {
			return Err("`version` must be 1".to_owned());
		}

		let resolve = |value: &str| {
			if gopath::is_abs(value) {
				gopath::to_slash(value).into_owned()
			} else {
				gopath::join(&[base, &gopath::to_slash(value)])
			}
		};
		let path = |key: &str| optional_string(&object, key).map(|value| value.map(|value| resolve(&value)));

		let analyze_only = match object.get("analyzeOnly") {
			None => false,
			Some(value) => value
				.as_bool()
				.ok_or_else(|| "`analyzeOnly` must be a boolean".to_owned())?,
		};

		let config = Self {
			entries: strings(&object, "entries")?
				.iter()
				.map(|entry| resolve(entry))
				.collect(),
			owned_roots: strings(&object, "ownedRoots")?
				.iter()
				.map(|root| resolve(root))
				.collect(),
			keep_names: strings(&object, "keepNames")?.into_iter().collect(),
			pass_through: strings(&object, "passThrough")?.into_iter().collect(),
			report: path("report")?,
			decisions_out: path("decisionsOut")?,
			decisions: path("decisions")?,
			analyze_only,
			release: optional_string(&object, "release")?,
			key_file: path("keyFile")?,
			key_env: optional_string(&object, "keyEnv")?,
		};

		if config.analyze_only && config.decisions.is_some() {
			return Err("`analyzeOnly` with `decisions` would neither analyse nor emit".to_owned());
		}

		Ok(config)
	}

	/// The options the analysis runs with.
	#[must_use]
	pub fn flow_options(&self) -> FlowOptions {
		FlowOptions {
			owned_roots: self.owned_roots.clone(),
			entries: self.entries.clone(),
			keep_names: self.keep_names.clone(),
			pass_through: self.pass_through.clone(),
		}
	}

	/// The secret key: `keyEnv` when it names a non-empty variable, else `keyFile`.
	///
	/// # Errors
	///
	/// Returns why no usable key was found. The message never contains the key.
	pub fn read_key(&self) -> Result<Vec<u8>, String> {
		if let Some(variable) = &self.key_env
			&& let Ok(value) = std::env::var(variable)
			&& !value.trim().is_empty()
		{
			return checked_key(value.trim().as_bytes().to_vec(), &format!("the `{variable}` variable"));
		}

		if let Some(path) = &self.key_file {
			match std::fs::read(path) {
				Ok(bytes) => {
					let text = String::from_utf8_lossy(&bytes);
					return checked_key(text.trim().as_bytes().to_vec(), &format!("the key file {path}"));
				}
				Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
				Err(error) => return Err(format!("cannot read the key file {path}: {error}")),
			}
		}

		Err(
			"renaming needs the secret key, and neither `keyEnv` nor `keyFile` provides one. A release \
			 build without it would ship names anyone can read back with the public compiler."
				.to_owned(),
		)
	}

	/// Adds the names from every `keepNameFiles` entry: a JSON array of strings, or an object whose
	/// `names` is one.
	fn read_keep_name_files(&mut self, text: &str, base: &str) -> Result<(), String> {
		let object = root_object(text)?;
		for file in strings(&object, "keepNameFiles")? {
			let path = if gopath::is_abs(&file) {
				file
			} else {
				gopath::join(&[base, &file])
			};
			let contents = std::fs::read_to_string(&path).map_err(|error| format!("cannot read {path}: {error}"))?;
			let value: serde_json::Value =
				serde_json::from_str(&contents).map_err(|error| format!("{path}: invalid JSON: {error}"))?;
			let names = value.get("names").unwrap_or(&value);
			let names = names
				.as_array()
				.ok_or_else(|| format!("{path}: expected an array of names, or an object whose `names` is one"))?;
			for name in names {
				let name = name
					.as_str()
					.ok_or_else(|| format!("{path}: every name must be a string"))?;
				self.keep_names.insert(name.to_owned());
			}
		}

		Ok(())
	}
}

fn checked_key(key: Vec<u8>, source: &str) -> Result<Vec<u8>, String> {
	if key.len() < MINIMUM_KEY_BYTES {
		return Err(format!(
			"{source} holds a key shorter than {MINIMUM_KEY_BYTES} bytes; generate a longer random one"
		));
	}

	Ok(key)
}

fn absolute_path(path: &str) -> Result<String, String> {
	if gopath::is_abs(path) {
		return Ok(gopath::to_slash(path).into_owned());
	}

	let cwd = std::env::current_dir().map_err(|error| error.to_string())?;
	Ok(gopath::join(&[
		&gopath::to_slash(&cwd.to_string_lossy()),
		&gopath::to_slash(path),
	]))
}

fn root_object(text: &str) -> Result<serde_json::Map<String, serde_json::Value>, String> {
	match serde_json::from_str(text).map_err(|error| format!("invalid JSON: {error}"))? {
		serde_json::Value::Object(object) => Ok(object),
		_ => Err("the root must be an object".to_owned()),
	}
}

fn optional_string(object: &serde_json::Map<String, serde_json::Value>, key: &str) -> Result<Option<String>, String> {
	object.get(key).map_or(Ok(None), |value| {
		value
			.as_str()
			.map(|value| Some(value.to_owned()))
			.ok_or_else(|| format!("`{key}` must be a string"))
	})
}

fn strings(object: &serde_json::Map<String, serde_json::Value>, key: &str) -> Result<Vec<String>, String> {
	let Some(value) = object.get(key) else {
		return Ok(Vec::new());
	};

	let array = value
		.as_array()
		.ok_or_else(|| format!("`{key}` must be an array of strings"))?;
	array
		.iter()
		.map(|entry| {
			entry
				.as_str()
				.map(str::to_owned)
				.ok_or_else(|| format!("every `{key}` entry must be a string"))
		})
		.collect()
}

/// What one analysis decided, in the form every later compile reads.
///
/// No tokens: those come from the key at compile time, so this file never maps a token back to a
/// name. `inputs` are the contents the analysis saw, by hash, so a compile of anything else fails
/// instead of renaming against a stale decision.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Decisions {
	/// Spellings to rename.
	pub renamed: BTreeSet<String>,
	/// Renamed spellings whose token does not change between releases.
	pub anchored: BTreeSet<String>,
	/// Spellings that keep their names; no token may equal one.
	pub reserved: BTreeSet<String>,
	/// SHA-256 of every owned source file the analysis read.
	pub inputs: BTreeSet<String>,
}

impl Decisions {
	/// The decisions an analysis of `program` reached.
	#[must_use]
	pub fn from_analysis(analysis: &FlowAnalysis, program: &'static Program) -> Self {
		let owned: BTreeSet<&str> = analysis.owned_files().iter().map(String::as_str).collect();
		let inputs = program
			.source_files()
			.iter()
			.filter(|file| owned.contains(file.file_name()))
			.map(|file| hex_sha256(file.text().as_bytes()))
			.collect();

		Self {
			renamed: analysis.renamed().keys().cloned().collect(),
			anchored: analysis.anchored().clone(),
			reserved: analysis.reserved().clone(),
			inputs,
		}
	}

	/// Reads a decisions file.
	///
	/// # Errors
	///
	/// Returns a [`Failure`] when the file cannot be read or does not have the shape
	/// [`Decisions::render`] writes.
	pub fn load(path: &str) -> Result<Self, Failure> {
		let fail = |message: String| Failure::bare(Error::message(format!("mangle decisions {path}: {message}")));
		let text = std::fs::read_to_string(path).map_err(|error| fail(format!("cannot read: {error}")))?;
		Self::parse(&text).map_err(fail)
	}

	/// Parses decisions text.
	///
	/// # Errors
	///
	/// Returns the reason the text is not well-formed.
	pub fn parse(text: &str) -> Result<Self, String> {
		let object = root_object(text)?;
		if object.get("version").and_then(serde_json::Value::as_u64) != Some(1) {
			return Err("`version` must be 1".to_owned());
		}

		let set = |key: &str| strings(&object, key).map(|values| values.into_iter().collect::<BTreeSet<String>>());
		Ok(Self {
			renamed: set("renamed")?,
			anchored: set("anchored")?,
			reserved: set("reserved")?,
			inputs: set("inputs")?,
		})
	}

	/// The decisions as JSON.
	#[must_use]
	pub fn render(&self) -> String {
		let report = serde_json::json!({
			"version": 1,
			"renamed": self.renamed,
			"anchored": self.anchored,
			"reserved": self.reserved,
			"inputs": self.inputs,
		});

		serde_json::to_string_pretty(&report).unwrap_or_else(|_| "{}".to_owned())
	}

	/// Fails when `program` compiles a source file the analysis never saw.
	///
	/// # Errors
	///
	/// Returns the files whose contents are not among the analysed inputs.
	pub fn verify_inputs(&self, program: &'static Program) -> Result<(), String> {
		let unseen: Vec<String> = program
			.source_files()
			.iter()
			.filter(|file| !file.is_declaration_file())
			.filter(|file| !self.inputs.contains(&hex_sha256(file.text().as_bytes())))
			.map(|file| file.file_name().to_owned())
			.collect();
		if unseen.is_empty() {
			return Ok(());
		}

		Err(format!(
			"the decisions were made without these files, or before they changed: {}. Rerun the analysis \
			 over the same sources this compile reads.",
			unseen.join(", ")
		))
	}
}

/// How many characters a token has after its `_`, before a collision lengthens it.
const TOKEN_LENGTH: usize = 5;

const TOKEN_ALPHABET: &[u8; 36] = b"abcdefghijklmnopqrstuvwxyz0123456789";

/// The token a renamed build gave each spelling, read from the config it compiled with and the
/// decisions it wrote (`decisions`, else `decisionsOut`).
///
/// For a test harness that drives a renamed build with code written against source names. It
/// needs the key, so it tells its caller nothing the key does not; the caller keeps the result in
/// memory and never writes it anywhere a shipped artifact or a log could carry it.
///
/// # Errors
///
/// Fails without a release, a decision list or the key.
pub fn spellings(config_path: &str) -> Result<BTreeMap<String, String>, Failure> {
	let fail = |message: String| Failure::bare(Error::message(format!("mangle config {config_path}: {message}")));
	let config = MangleConfig::load(config_path)?;
	let release = config
		.release
		.as_deref()
		.ok_or_else(|| fail("tokens need a `release`".to_owned()))?;
	let path = config
		.decisions
		.as_deref()
		.or(config.decisions_out.as_deref())
		.ok_or_else(|| fail("tokens need `decisions` or `decisionsOut` to name the decision list".to_owned()))?;
	let decisions = Decisions::load(path)?;
	let key = config.read_key().map_err(fail)?;
	assign_tokens(&key, release, &decisions).map_err(fail)
}

/// The token for every renamed spelling.
///
/// Anchored spellings are assigned first, from the key alone, so their tokens do not depend on
/// the release or on what else is renamed. The rest come from the key and the release, in sorted
/// order; a collision with a token already taken, a kept spelling or a renamed one lengthens the
/// later token. Every compile reads the same decisions, so every compile reaches the same map.
///
/// # Errors
///
/// Fails when two anchored spellings would share a token: lengthening one would change a token
/// that must stay fixed. The message names the spelling, never the token.
pub fn assign_tokens(key: &[u8], release: &str, decisions: &Decisions) -> Result<BTreeMap<String, String>, String> {
	let mut assigned = BTreeMap::new();
	let mut used = BTreeSet::new();
	let in_use = |token: &String, used: &BTreeSet<String>| {
		used.contains(token) || decisions.reserved.contains(token) || decisions.renamed.contains(token)
	};

	for name in decisions.renamed.intersection(&decisions.anchored) {
		let digest = hmac_sha256(key, format!("anchored\0{name}").as_bytes());
		let token = token_text(&digest, TOKEN_LENGTH);
		if in_use(&token, &used) {
			return Err(format!(
				"the anchored spelling `{name}` collides with another token; rename it or another anchored \
				 member"
			));
		}

		used.insert(token.clone());
		assigned.insert(name.clone(), token);
	}

	for name in decisions.renamed.difference(&decisions.anchored) {
		let digest = hmac_sha256(key, format!("release\0{release}\0{name}").as_bytes());
		let token = (TOKEN_LENGTH..=digest.len())
			.map(|length| token_text(&digest, length))
			.find(|token| !in_use(token, &used))
			.ok_or_else(|| format!("no free token for `{name}`"))?;
		used.insert(token.clone());
		assigned.insert(name.clone(), token);
	}

	Ok(assigned)
}

fn token_text(digest: &[u8; 32], length: usize) -> String {
	let mut text = String::with_capacity(length + 1);
	text.push('_');
	for &byte in &digest[..length] {
		text.push(char::from(TOKEN_ALPHABET[usize::from(byte) % TOKEN_ALPHABET.len()]));
	}

	text
}

/// HMAC-SHA-256 (RFC 2104).
fn hmac_sha256(key: &[u8], message: &[u8]) -> [u8; 32] {
	const BLOCK: usize = 64;
	let mut block = [0_u8; BLOCK];
	if key.len() > BLOCK {
		block[..32].copy_from_slice(&Sha256::digest(key));
	} else {
		block[..key.len()].copy_from_slice(key);
	}

	let mut inner = Sha256::new();
	inner.update(block.map(|byte| byte ^ 0x36));
	inner.update(message);
	let inner = inner.finalize();

	let mut outer = Sha256::new();
	outer.update(block.map(|byte| byte ^ 0x5c));
	outer.update(inner);
	outer.finalize().into()
}

/// What the incremental build must re-emit for: the config, the decisions it reads, and the key
/// in a form that cannot be reversed.
///
/// # Errors
///
/// Fails when the config or its decisions cannot be read.
pub fn incremental_fingerprint(config_path: &str) -> Result<String, Error> {
	let text = std::fs::read(config_path)
		.map_err(|error| Error::message(format!("mangle config {config_path}: cannot read: {error}")))?;
	let config = MangleConfig::load(config_path).map_err(|failure| failure.error)?;
	let mut fingerprint = Sha256::new();
	fingerprint.update(&text);
	if let Some(path) = &config.decisions {
		let decisions = std::fs::read(path)
			.map_err(|error| Error::message(format!("mangle decisions {path}: cannot read: {error}")))?;
		fingerprint.update(&decisions);
	}
	if config.release.is_some()
		&& let Ok(key) = config.read_key()
	{
		fingerprint.update(hmac_sha256(&key, b"incremental"));
	}

	Ok(hex_sha256(&fingerprint.finalize()))
}

/// The analysis as JSON.
///
/// `kept` names the line that kept each spelling, which is what makes a readable name in the
/// shipped build a question with an answer: open the site, and the value crossing the boundary is
/// there.
#[must_use]
pub fn render_flow_report(analysis: &FlowAnalysis) -> String {
	let mut by_reason: BTreeMap<&str, usize> = BTreeMap::new();
	for kept in analysis.kept().values() {
		*by_reason.entry(kept.reason.as_str()).or_default() += 1;
	}

	let kept: serde_json::Map<String, serde_json::Value> = analysis
		.kept()
		.iter()
		.map(|(name, kept)| {
			let mut entry = serde_json::json!({ "reason": kept.reason.as_str(), "site": kept.site });
			if let Some(via) = &kept.via {
				entry["via"] = serde_json::Value::String(via.clone());
			}
			(name.clone(), entry)
		})
		.collect();

	let report = serde_json::json!({
		"version": 1,
		"summary": {
			"renamed": analysis.renamed().len(),
			"kept": analysis.kept().len(),
			"keptByReason": by_reason,
			"decidingFiles": analysis.deciding_files().len(),
			"followingFiles": analysis.following_files(),
		},
		"renamed": analysis.renamed(),
		"kept": kept,
		"anchored": analysis.anchored(),
		"persistedConflicts": analysis.persisted_conflicts(),
		"decidingFiles": analysis.deciding_files(),
	});

	serde_json::to_string_pretty(&report).unwrap_or_else(|_| "{}".to_owned())
}

#[cfg(test)]
mod tests {
	use super::{Decisions, MangleConfig, assign_tokens, hmac_sha256};

	const KEY: &[u8] = b"an example key that is long enough for the check";

	fn decisions(renamed: &[&str], anchored: &[&str]) -> Decisions {
		Decisions {
			renamed: renamed.iter().map(|name| (*name).to_owned()).collect(),
			anchored: anchored.iter().map(|name| (*name).to_owned()).collect(),
			..Decisions::default()
		}
	}

	#[test]
	fn hmac_matches_the_rfc_4231_vector() {
		let digest = hmac_sha256(&[0x0b; 20], b"Hi There");
		let hex = digest.iter().fold(String::new(), |mut hex, byte| {
			use std::fmt::Write as _;
			let _ = write!(hex, "{byte:02x}");
			hex
		});
		assert_eq!(hex, "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7");
	}

	#[test]
	fn the_same_key_and_release_give_the_same_tokens() {
		let decisions = decisions(&["speed", "boost"], &[]);
		assert_eq!(
			assign_tokens(KEY, "1.0.0", &decisions).expect("tokens"),
			assign_tokens(KEY, "1.0.0", &decisions).expect("tokens")
		);
	}

	#[test]
	fn a_new_release_rotates_every_token_but_the_anchored_ones() {
		let decisions = decisions(&["speed", "tick"], &["tick"]);
		let first = assign_tokens(KEY, "1.0.0", &decisions).expect("tokens");
		let second = assign_tokens(KEY, "1.1.0", &decisions).expect("tokens");
		assert_ne!(first["speed"], second["speed"]);
		assert_eq!(first["tick"], second["tick"]);
	}

	#[test]
	fn a_different_key_gives_different_tokens() {
		let decisions = decisions(&["speed"], &[]);
		let other = b"another example key that is long enough for it";
		assert_ne!(
			assign_tokens(KEY, "1.0.0", &decisions).expect("tokens")["speed"],
			assign_tokens(other, "1.0.0", &decisions).expect("tokens")["speed"]
		);
	}

	#[test]
	fn tokens_are_identifiers_that_avoid_every_kept_spelling() {
		let mut decisions = decisions(&["speed"], &[]);
		let token = assign_tokens(KEY, "1.0.0", &decisions).expect("tokens")["speed"].clone();
		assert!(token.starts_with('_') && rotor_luau::is_valid_identifier(&token));
		decisions.reserved.insert(token.clone());
		let lengthened = assign_tokens(KEY, "1.0.0", &decisions).expect("tokens")["speed"].clone();
		assert_ne!(lengthened, token);
		assert!(lengthened.starts_with(&token));
	}

	#[test]
	fn a_missing_key_fails_closed() {
		let config = MangleConfig {
			key_env: Some("ROTOR_MANGLE_FLOW_TEST_KEY_UNSET".to_owned()),
			key_file: None,
			..MangleConfig::default()
		};
		let error = config.read_key().expect_err("no key");
		assert!(error.contains("secret key"));
	}

	#[test]
	fn decisions_round_trip() {
		let mut original = decisions(&["speed"], &["tick"]);
		original.reserved.insert("Position".to_owned());
		original.inputs.insert("abc".to_owned());
		assert_eq!(Decisions::parse(&original.render()).expect("decisions"), original);
	}

	#[test]
	fn analyze_only_with_decisions_is_refused() {
		let error = MangleConfig::parse(r#"{"version":1,"analyzeOnly":true,"decisions":"d.json"}"#, "/root")
			.expect_err("contradiction");
		assert!(error.contains("analyzeOnly"));
	}

	#[test]
	fn the_pass_through_list_reaches_the_analysis() {
		let config =
			MangleConfig::parse(r#"{"version":1,"passThrough":["@rbxts/react#useMemo"]}"#, "/root").expect("config");
		assert!(config.flow_options().pass_through.contains("@rbxts/react#useMemo"));
		let error = MangleConfig::parse(r#"{"version":1,"passThrough":[1]}"#, "/root").expect_err("a number");
		assert!(error.contains("passThrough"));
	}
}

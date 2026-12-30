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
//!   "report": "out/mangle.flow.json"
//! }
//! ```
//!
//! Every field but `version` is optional. Parsing is strict about the ones present: a malformed
//! config must fail the build, because silently renaming nothing is the failure nobody notices.

use std::collections::{BTreeMap, BTreeSet};

use rotor_support::gopath;
use rotor_transformer::{FlowAnalysis, FlowOptions};

use crate::compile::{Error, Failure};

/// A parsed `--mangle-config` file.
#[derive(Clone, Debug, Default)]
pub struct MangleConfig {
	/// Absolute entry files whose import closure decides what is renamed.
	pub entries: Vec<String>,
	/// Absolute directories whose non-declaration files this build owns.
	pub owned_roots: Vec<String>,
	/// Spellings that keep their names whatever the analysis concludes.
	pub keep_names: BTreeSet<String>,
	/// Where to write the analysis as JSON, when set.
	pub report: Option<String>,
}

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
		let absolute = if gopath::is_abs(path) {
			gopath::to_slash(path).into_owned()
		} else {
			let cwd = std::env::current_dir().map_err(|error| fail(error.to_string()))?;
			gopath::join(&[&gopath::to_slash(&cwd.to_string_lossy()), &gopath::to_slash(path)])
		};
		let base = gopath::dir(&absolute);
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

		let report = match object.get("report") {
			None => None,
			Some(value) => Some(resolve(
				value.as_str().ok_or_else(|| "`report` must be a string".to_owned())?,
			)),
		};

		Ok(Self {
			entries: strings(&object, "entries")?
				.iter()
				.map(|entry| resolve(entry))
				.collect(),
			owned_roots: strings(&object, "ownedRoots")?
				.iter()
				.map(|root| resolve(root))
				.collect(),
			keep_names: strings(&object, "keepNames")?.into_iter().collect(),
			report,
		})
	}

	/// The options the analysis runs with.
	#[must_use]
	pub fn flow_options(&self) -> FlowOptions {
		FlowOptions {
			owned_roots: self.owned_roots.clone(),
			entries: self.entries.clone(),
			keep_names: self.keep_names.clone(),
		}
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

fn root_object(text: &str) -> Result<serde_json::Map<String, serde_json::Value>, String> {
	match serde_json::from_str(text).map_err(|error| format!("invalid JSON: {error}"))? {
		serde_json::Value::Object(object) => Ok(object),
		_ => Err("the root must be an object".to_owned()),
	}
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

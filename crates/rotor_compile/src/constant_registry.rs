//! Compiler-completed constant registries.
//!
//! `constants.json` in source stays authored as-is. The emitted copy is completed with empty `{}`
//! entries for every derived constant group that a build compiles (including groups from
//! referenced source projects), and a deterministic receipt records the injected groups and the
//! entries added to each registry.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;

use rotor_rojo::PathTranslator;
use rotor_support::{fsutil, gopath};
use rotor_transformer::ConstantGroup;
use rotor_tsrs::ast::{SourceFile, SourceFileParseOptions};
use rotor_tsrs::compiler::Program;
use rotor_tsrs::tscore::ScriptKind;
use rotor_tsrs::{P, tspath};

use crate::compile::Error;
use crate::gojson;

const RECEIPT_FILE_NAME: &str = "rbxts.constants.json";

#[derive(Clone, Copy, PartialEq, Eq)]
enum GroupScope {
	Client,
	Server,
	Shared,
}

impl GroupScope {
	fn of_file(file: &str) -> Self {
		if file.split('/').any(|part| part == "client") {
			Self::Client
		} else if file.split('/').any(|part| part == "server") {
			Self::Server
		} else {
			Self::Shared
		}
	}
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RegistryScope {
	Client,
	Server,
	All,
}

impl RegistryScope {
	fn of_registry(registry_path: &str) -> Self {
		let parent = gopath::base(&gopath::dir(registry_path));
		match parent.as_str() {
			"client" => Self::Client,
			"server" => Self::Server,
			_ => Self::All,
		}
	}

	const fn includes(self, group: GroupScope) -> bool {
		match (self, group) {
			(Self::All, _)
			| (Self::Client, GroupScope::Client | GroupScope::Shared)
			| (Self::Server, GroupScope::Server | GroupScope::Shared) => true,
			(Self::Client | Self::Server, _) => false,
		}
	}
}

fn collect_referenced_groups(program: &Program) -> Vec<ConstantGroup> {
	let case_sensitive = rotor_tsrs::vfs::osvfs::fs().use_case_sensitive_file_names();
	let mut visited_configs = BTreeSet::new();
	let mut groups = Vec::new();
	program.range_resolved_project_reference(|path, config, _parent, _index| {
		let Some(config) = config else {
			return true;
		};
		let config_name = config.config_name();
		let config_path = if config_name.is_empty() {
			path.to_string()
		} else {
			config_name.to_owned()
		};
		if !visited_configs.insert(config_path.clone()) {
			return true;
		}
		let project_dir = gopath::dir(&gopath::from_slash(&config_path));
		for name in config.file_names() {
			if tspath::is_declaration_file_name(name) {
				continue;
			}
			let normalized = gopath::to_slash(name);
			if normalized.split('/').any(|part| part == "node_modules")
				|| !(normalized.ends_with(".ts") || normalized.ends_with(".tsx"))
			{
				continue;
			}
			let Ok(text) = fs::read_to_string(gopath::from_slash(name).as_ref()) else {
				continue;
			};
			if !text.contains("@lisachandra/constant") {
				continue;
			}
			let script_kind = if normalized.ends_with(".tsx") {
				ScriptKind::TSX
			} else {
				ScriptKind::TS
			};
			let parsed = rotor_tsrs::parser::parse_source_file(
				SourceFileParseOptions {
					file_name: name.clone(),
					path: tspath::to_path(name, &project_dir, case_sensitive),
					..SourceFileParseOptions::default()
				},
				&text,
				script_kind,
			);
			groups.extend(rotor_transformer::collect_from_source_file(&project_dir, parsed));
		}
		true
	});
	groups
}

fn merge_group(map: &mut BTreeMap<(String, String), ConstantGroup>, group: ConstantGroup) {
	map.entry((group.file.clone(), group.binding.clone())).or_insert(group);
}

fn collect_groups(dir: &str, source_files: &[P<SourceFile>], program: &Program) -> Vec<ConstantGroup> {
	let mut by_identity = BTreeMap::new();
	for group in rotor_transformer::collect_from_source_files(dir, source_files) {
		merge_group(&mut by_identity, group);
	}
	for group in collect_referenced_groups(program) {
		merge_group(&mut by_identity, group);
	}
	by_identity.into_values().collect()
}

fn find_constant_registries(root_dirs: &[String], out_dir: &str) -> Vec<String> {
	fn walk(dir: &str, out_dir: &str, found: &mut Vec<String>) {
		if same_path(dir, out_dir) {
			return;
		}
		let Ok(entries) = fs::read_dir(gopath::from_slash(dir).as_ref()) else {
			return;
		};
		let mut entries: Vec<(String, bool)> = entries
			.filter_map(Result::ok)
			.map(|entry| {
				let name = entry.file_name().to_string_lossy().into_owned();
				let is_dir = entry.file_type().is_ok_and(|kind| kind.is_dir());
				(name, is_dir)
			})
			.collect();
		entries.sort_by(|left, right| left.0.cmp(&right.0));
		for (name, is_dir) in entries {
			let child = gopath::join(&[dir, &name]);
			if is_dir {
				if name != "node_modules" && !name.starts_with('.') {
					walk(&child, out_dir, found);
				}
			} else if name == "constants.json" {
				found.push(child);
			}
		}
	}

	let mut found = Vec::new();
	for root_dir in root_dirs {
		walk(root_dir, out_dir, &mut found);
	}
	found.sort();
	found.dedup();
	found
}

fn same_path(left: &str, right: &str) -> bool {
	let left = gopath::clean(&gopath::from_slash(left));
	let right = gopath::clean(&gopath::from_slash(right));
	if left == right {
		return true;
	}
	rotor_rojo::canonical_file_name(&left, rotor_tsrs::vfs::osvfs::fs().use_case_sensitive_file_names())
		== rotor_rojo::canonical_file_name(&right, rotor_tsrs::vfs::osvfs::fs().use_case_sensitive_file_names())
}

fn add_missing_entries(data: &[u8], missing: &[String]) -> Result<Option<Vec<u8>>, Error> {
	if missing.is_empty() {
		return Ok(None);
	}
	let value = gojson::parse(data)
		.map_err(|message| Error::message(format!("constant registry is not valid JSON: {message}")))?;
	let object = value
		.as_object()
		.ok_or_else(|| Error::message("constant registry must be a JSON object"))?;
	let existing: BTreeSet<&str> = object.iter().map(|(key, _)| key.as_str()).collect();
	let mut additions = Vec::new();
	for id in missing {
		if !existing.contains(id.as_str()) {
			additions.push(id.clone());
		}
	}
	if additions.is_empty() {
		return Ok(None);
	}
	let text = std::str::from_utf8(data)
		.map_err(|error| Error::message(format!("constant registry is not UTF-8: {error}")))?;
	let trimmed_len = text.trim_end().len();
	if trimmed_len == 0 || !text[..trimmed_len].ends_with('}') {
		return Err(Error::message("constant registry must end with a JSON object"));
	}
	let closing = trimmed_len - 1;
	let previous_non_space = text[..closing].chars().rev().find(|ch| !ch.is_whitespace());
	let mut insert = String::new();
	for (index, id) in additions.iter().enumerate() {
		if index > 0 || previous_non_space.is_some_and(|ch| ch != '{') {
			insert.push(',');
		}
		insert.push_str(&gojson::string(id));
		insert.push_str(":{}");
	}
	let mut completed = String::with_capacity(text.len() + insert.len());
	completed.push_str(&text[..closing]);
	completed.push_str(&insert);
	completed.push_str(&text[closing..]);
	Ok(Some(completed.into_bytes()))
}

fn output_relative(out_dir: &str, path: &str) -> String {
	let out_dir = gopath::from_slash(out_dir);
	let path = gopath::from_slash(path);
	gopath::rel(&out_dir, &path).map_or_else(
		|_| gopath::to_slash(&path).into_owned(),
		|relative| gopath::to_slash(&relative).into_owned(),
	)
}

fn write_receipt(
	path_translator: &PathTranslator,
	groups: &[ConstantGroup],
	registries: &[(String, Vec<String>)],
) -> Result<(), Error> {
	let group_json = gojson::array(groups.iter().map(|group| {
		gojson::Object::new()
			.string("file", &group.file)
			.string("binding", &group.binding)
			.string("id", &group.id)
			.bool("explicit", group.explicit)
			.finish()
	}));
	let registry_json = gojson::array(registries.iter().map(|(path, added)| {
		gojson::Object::new()
			.string("path", path)
			.raw("added", &gojson::string_array(added))
			.finish()
	}));
	let payload = gojson::Object::new()
		.int("version", 1)
		.raw("groups", &group_json)
		.raw("registries", &registry_json)
		.finish();
	let path = gopath::join(&[&path_translator.out_dir, RECEIPT_FILE_NAME]);
	fsutil::write_file_if_changed(gopath::from_slash(&path).as_ref(), payload.as_bytes(), 0o644)
		.map_err(|error| Error::message(format!("write constant registry receipt {path}: {error}")))?;
	Ok(())
}

/// Complete the emitted `constants.json` copies for `program` and write the constant receipt.
///
/// Returns whether any emitted file changed.
///
/// # Errors
///
/// Reading or writing an emitted registry or writing the receipt fails.
pub(crate) fn complete_constant_registries(
	dir: &str,
	path_translator: &PathTranslator,
	root_dirs: &[String],
	source_files: &[P<SourceFile>],
	program: &Program,
) -> Result<bool, Error> {
	let groups = collect_groups(dir, source_files, program);
	if groups.is_empty() {
		return Ok(false);
	}
	let registries = find_constant_registries(root_dirs, &path_translator.out_dir);
	if registries.is_empty() {
		return Ok(false);
	}
	let mut changed = false;
	let mut receipt_registries = Vec::new();
	for registry in registries {
		let emitted = path_translator.get_output_path(&registry);
		let Ok(data) = fs::read(gopath::from_slash(&emitted).as_ref()) else {
			continue;
		};
		let registry_scope = RegistryScope::of_registry(&registry);
		let missing: Vec<String> = groups
			.iter()
			.filter(|group| registry_scope.includes(GroupScope::of_file(&group.file)))
			.map(|group| group.id.clone())
			.collect::<BTreeSet<_>>()
			.into_iter()
			.collect();
		let Some(completed) = add_missing_entries(&data, &missing)? else {
			receipt_registries.push((output_relative(&path_translator.out_dir, &emitted), Vec::new()));
			continue;
		};
		fsutil::write_file_if_changed(gopath::from_slash(&emitted).as_ref(), &completed, 0o644)
			.map_err(|error| Error::message(format!("write completed constant registry {emitted}: {error}")))?;
		changed = true;
		let existing: BTreeSet<String> = gojson::parse(&data)
			.ok()
			.and_then(|value| {
				value
					.as_object()
					.map(|members| members.iter().map(|(key, _)| key.clone()).collect())
			})
			.unwrap_or_default();
		let added: Vec<String> = missing.into_iter().filter(|id| !existing.contains(id)).collect();
		receipt_registries.push((output_relative(&path_translator.out_dir, &emitted), added));
	}
	write_receipt(path_translator, &groups, &receipt_registries)?;
	Ok(changed)
}

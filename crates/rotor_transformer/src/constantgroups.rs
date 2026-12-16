//! Opaque ids for constant groups declared with `@lisachandra/constant`.
//!
//! Source files omit the derived `g_...` key of a `new Constant()` builder. The transformer derives
//! it from the project-relative source path and the variable the builder initializes, so moving a
//! build's output directory (or a tuning staging directory) never changes the id. An explicit
//! string-literal key remains supported as an escape hatch for renames and persisted identities.

use std::fmt::Write as _;

use rustc_hash::FxHashSet;
use sha2::{Digest, Sha256};

use rotor_support::gopath;
use rotor_tsrs::ast::{self as tsast};

use crate::identifier::get_declaration_from_import;
use crate::prelude::*;

/// The package that exports the `Constant` builder.
pub const CONSTANT_MODULE: &str = "@lisachandra/constant";

/// One constant group found in a source file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstantGroup {
	/// The source path relative to the project directory, slash-separated.
	pub file: String,
	/// The variable the builder initializes.
	pub binding: String,
	/// The group's opaque key.
	pub id: String,
	/// Whether the key was authored explicitly or derived by the compiler.
	pub explicit: bool,
}

/// Derive the opaque id for a group: `g_` plus the first 24 hex digits of
/// `SHA-256("constant-group-v1:<project-relative-file>:<binding>")`.
#[must_use]
pub fn derive_id(file: &str, binding: &str) -> String {
	let mut hasher = Sha256::new();
	hasher.update(format!("constant-group-v1:{file}:{binding}").as_bytes());
	let digest = hasher.finalize();
	let mut id = String::with_capacity(26);
	id.push_str("g_");
	for byte in &digest[..12] {
		let _ = write!(id, "{byte:02x}");
	}
	id
}

/// A source file's path relative to its project directory, slash-separated.
#[must_use]
pub fn relative_file_path(project_path: &str, source_path: &str) -> String {
	let base = gopath::clean(&gopath::from_slash(project_path));
	let target = gopath::clean(&gopath::from_slash(source_path));
	let relative = gopath::rel(&base, &target).unwrap_or(target);
	gopath::to_slash(&relative).into_owned()
}

/// The directory a source file's project is rooted at: the Rojo project path when one is set,
/// else the directory holding the tsconfig.
#[must_use]
pub fn project_path_for_state(state: &State<'_>) -> String {
	if let Some(rojo) = state.rojo {
		return rojo.project_path.clone();
	}
	let config_path = &state.program.options().config_file_path;
	if config_path.is_empty() {
		String::new()
	} else {
		gopath::dir(&gopath::from_slash(config_path))
	}
}

fn string_literal_text(node: P<Node>) -> Option<String> {
	if !tsast::is_string_literal(node) {
		return None;
	}
	let text = node.text();
	for quote in ['"', '\''] {
		if let Some(inner) = text.strip_prefix(quote).and_then(|inner| inner.strip_suffix(quote)) {
			return Some(inner.to_owned());
		}
	}
	Some(text.to_owned())
}

/// The variable a `new Constant()` builder initializes, following its `.add()`/`.build()` chain
/// and any `as`/`satisfies`/parenthesized wrappers up to the variable declaration.
#[must_use]
pub fn constant_group_binding(node: P<Node>) -> Option<String> {
	let mut current = node;
	loop {
		let parent = current.parent()?;
		if tsast::is_property_access_expression(parent) {
			let access = parent.as_property_access_expression();
			if access.expression() != current {
				return None;
			}
			let method = access.name().text();
			if method != "add" && method != "build" {
				return None;
			}
			let call_node = parent.parent()?;
			if !tsast::is_call_expression(call_node) {
				return None;
			}
			let call = call_node.as_call_expression();
			if call.expression() != parent {
				return None;
			}
			current = call_node;
			continue;
		}
		if tsast::is_upwards_skip_kind(parent.kind()) && parent.expression() == Some(current) {
			current = parent;
			continue;
		}
		if tsast::is_variable_declaration(parent) {
			let declaration = parent.as_variable_declaration();
			if declaration.initializer() != Some(current) {
				return None;
			}
			let name = declaration.name();
			return tsast::is_identifier(name).then(|| name.text().to_owned());
		}
		return None;
	}
}

fn import_specifier_for_symbol(symbol: P<Symbol>) -> Option<P<Node>> {
	symbol.declarations().iter().copied().find_map(|declaration| {
		if tsast::is_import_specifier(declaration) {
			Some(declaration)
		} else {
			tsast::find_ancestor(declaration, tsast::is_import_specifier)
		}
	})
}

fn is_constant_import_specifier(specifier: P<Node>) -> bool {
	if !tsast::is_import_specifier(specifier) {
		return false;
	}
	let specifier = specifier.as_import_specifier();
	if specifier.is_type_only() {
		return false;
	}
	let imported = specifier.property_name().unwrap_or_else(|| specifier.name());
	if imported.text() != "Constant" {
		return false;
	}
	let Some(import_node) = tsast::find_ancestor(
		imported.parent().unwrap_or_else(|| specifier.name()),
		tsast::is_import_declaration,
	) else {
		return false;
	};
	let declaration = import_node.as_import_declaration();
	if string_literal_text(declaration.module_specifier()).as_deref() != Some(CONSTANT_MODULE) {
		return false;
	}
	if let Some(clause_node) = declaration.import_clause()
		&& clause_node.as_import_clause().phase_modifier() == Kind::TypeKeyword
	{
		return false;
	}
	true
}

/// Whether `callee` resolves to the `Constant` constructor imported from `@lisachandra/constant`.
#[must_use]
pub fn is_constant_constructor(state: &mut State<'_>, callee: P<Node>) -> bool {
	let callee = tsast::skip_downwards(callee);
	if !tsast::is_identifier(callee) {
		return false;
	}
	let Some(symbol) = state.ck().get_symbol_at_location(callee) else {
		return false;
	};
	let specifier = import_specifier_for_symbol(symbol)
		.or_else(|| get_declaration_from_import(symbol).filter(|declaration| tsast::is_import_specifier(*declaration)));
	let Some(specifier) = specifier else {
		return false;
	};
	is_constant_import_specifier(specifier)
}

/// The explicit key argument of `new Constant(key)`, when the call has a string literal in the
/// first argument position.
#[must_use]
pub fn explicit_id(new_expression: P<Node>) -> Option<String> {
	let expression = new_expression.as_new_expression();
	let arguments = expression.arguments()?;
	let first = arguments.nodes().first().copied()?;
	string_literal_text(tsast::skip_downwards(first))
}

fn collect_imported_constructors(source_file: P<SourceFile>) -> FxHashSet<String> {
	let mut constructors = FxHashSet::default();
	for &statement in source_file.statements().nodes() {
		if !tsast::is_import_declaration(statement) {
			continue;
		}
		let declaration = statement.as_import_declaration();
		if string_literal_text(declaration.module_specifier()).as_deref() != Some(CONSTANT_MODULE) {
			continue;
		}
		let Some(clause_node) = declaration.import_clause() else {
			continue;
		};
		let clause = clause_node.as_import_clause();
		if clause.phase_modifier() == Kind::TypeKeyword {
			continue;
		}
		let Some(bindings) = clause.named_bindings() else {
			continue;
		};
		if !tsast::is_named_imports(bindings) {
			continue;
		}
		for &element in bindings.as_named_imports().elements().nodes() {
			if !tsast::is_import_specifier(element) {
				continue;
			}
			let specifier = element.as_import_specifier();
			if specifier.is_type_only() {
				continue;
			}
			let imported = specifier.property_name().unwrap_or_else(|| specifier.name());
			if imported.text() == "Constant" {
				constructors.insert(specifier.name().text().to_owned());
			}
		}
	}
	constructors
}

fn collect_groups_from_node(node: P<Node>, constructors: &FxHashSet<String>, file: &str, out: &mut Vec<ConstantGroup>) {
	if tsast::is_new_expression(node) {
		let new_expression = node.as_new_expression();
		let callee = new_expression.expression;
		if tsast::is_identifier(callee)
			&& constructors.contains(callee.text())
			&& let Some(binding) = constant_group_binding(node)
		{
			let explicit = explicit_id(node);
			let id = explicit.clone().unwrap_or_else(|| derive_id(file, &binding));
			out.push(ConstantGroup {
				file: file.to_owned(),
				binding,
				id,
				explicit: explicit.is_some(),
			});
		}
	}
	let mut children = Vec::new();
	node.for_each_child(&mut |child| {
		children.push(child);
		false
	});
	for child in children {
		collect_groups_from_node(child, constructors, file, out);
	}
}

/// Collect constant groups from a parsed source file without requiring a checker.
#[must_use]
#[expect(
	clippy::case_sensitive_file_extension_comparisons,
	reason = "TypeScript source extensions are matched like the compiler's case-sensitive checks"
)]
pub fn collect_from_source_file(project_path: &str, source_file: P<SourceFile>) -> Vec<ConstantGroup> {
	if source_file.is_declaration_file() {
		return Vec::new();
	}
	let file_name = source_file.file_name();
	if !(file_name.ends_with(".ts") || file_name.ends_with(".tsx")) {
		return Vec::new();
	}
	let constructors = collect_imported_constructors(source_file);
	if constructors.is_empty() {
		return Vec::new();
	}
	let file = relative_file_path(project_path, file_name);
	let mut groups = Vec::new();
	collect_groups_from_node(source_file.as_node(), &constructors, &file, &mut groups);
	groups
}

/// Collect constant groups from every source file of a project.
#[must_use]
pub fn collect_from_source_files(project_path: &str, source_files: &[P<SourceFile>]) -> Vec<ConstantGroup> {
	let mut groups = Vec::new();
	for &source_file in source_files {
		groups.extend(collect_from_source_file(project_path, source_file));
	}
	groups
}

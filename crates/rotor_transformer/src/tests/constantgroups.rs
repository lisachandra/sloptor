//! Constant-group id derivation and builder-chain binding tests.

use rotor_tsrs::ast as tsast;

use super::render_node;
use crate::constantgroups;
use crate::newexpression::transform_new_expression;
use crate::prelude::*;
use crate::state::MultiState;

const CONSTANT_TSCONFIG: &str = r#"{
	"compilerOptions": {
		"module": "commonjs",
		"moduleResolution": "Node",
		"noLib": true,
		"moduleDetection": "force",
		"strict": true,
		"target": "ESNext",
		"typeRoots": ["node_modules/@lisachandra"],
		"rootDir": "src"
	},
	"include": ["src"]
}"#;

const CONSTANT_DECLARATION: &str = "export class Constant<T extends object = object> {\n\
	constructor(sourceKey?: string);\n\
	add<K extends string, V>(key: K, value: V): Constant<T & { [P in K]: V }>;\n\
	build(): T;\n\
}\n";

const GLOBAL_STUBS: &str = "declare function print(...params: Array<unknown>): void;\n\
	interface Array<T> {}\ninterface Boolean {}\ninterface CallableFunction {}\n\
	interface Function {}\ninterface IArguments {}\ninterface NewableFunction {}\n\
	interface Number {}\ninterface Object {}\ninterface RegExp {}\ninterface String {}\n";

fn first_new_expression(node: P<Node>) -> Option<P<Node>> {
	if tsast::is_new_expression(node) {
		return Some(node);
	}
	let mut children = Vec::new();
	node.for_each_child(&mut |child| {
		children.push(child);
		false
	});
	for child in children {
		if let Some(found) = first_new_expression(child) {
			return Some(found);
		}
	}
	None
}

fn with_constant_project<R: Send>(source: &str, test: impl FnOnce(&mut State<'_>) -> R + Send) -> R {
	let temporary_root = super::repo_root().join(".tmp");
	std::fs::create_dir_all(&temporary_root).expect("temporary root");
	let directory = tempfile::tempdir_in(temporary_root).expect("fixture directory");
	std::fs::write(directory.path().join("tsconfig.json"), CONSTANT_TSCONFIG).expect("tsconfig");
	std::fs::create_dir(directory.path().join("src")).expect("source directory");
	std::fs::create_dir_all(directory.path().join("node_modules/@lisachandra/constant"))
		.expect("constant package directory");
	std::fs::write(
		directory.path().join("node_modules/@lisachandra/constant/package.json"),
		r#"{"name":"@lisachandra/constant","version":"1.0.0","types":"index.d.ts","main":"index.luau"}"#,
	)
	.expect("constant package manifest");
	std::fs::write(
		directory.path().join("node_modules/@lisachandra/constant/index.d.ts"),
		CONSTANT_DECLARATION,
	)
	.expect("constant package declaration");
	std::fs::write(directory.path().join("src/globals.d.ts"), GLOBAL_STUBS).expect("globals");
	std::fs::write(directory.path().join("src/test.ts"), source).expect("source");
	let root = rotor_support::fsutil::real_path(directory.path()).expect("fixture path");
	build_constant_state(&root, test)
}

fn build_constant_state<R: Send>(root: &std::path::Path, test: impl FnOnce(&mut State<'_>) -> R + Send) -> R {
	let project = root.to_path_buf();
	rotor_tsrs::with_large_stack(move || {
		let loaded = rotor_tsrs::load_project(
			&project.join("tsconfig.json"),
			&rotor_tsrs::ProjectOptions {
				checkers: Some(1),
				single_threaded: Some(true),
				skip_validation: true,
			},
		)
		.expect("the project loads");
		let file_name = format!("{}/src/test.ts", loaded.directory());
		let source_file = loaded
			.program
			.source_files()
			.iter()
			.copied()
			.find(|file| file.file_name() == file_name)
			.expect("source file in program");
		let context = rotor_tsrs::Context::default();
		let diagnostics = loaded.program.get_semantic_diagnostics(&context, Some(source_file));
		assert!(
			diagnostics.is_empty(),
			"unexpected semantic diagnostics: {diagnostics:?}"
		);
		let mut multi = MultiState::new();
		let mut checker = loaded.program.get_type_checker_for_file(&context, source_file);
		let mut state = State::new(
			loaded.program,
			&mut checker,
			source_file,
			&mut multi,
			crate::state::StateOptions::default(),
		);
		let result = test(&mut state);
		drop(state);
		drop(checker);
		result
	})
}

fn render_new_expression(state: &mut State<'_>) -> String {
	let expression = first_new_expression(state.source_file.as_node()).expect("new expression");
	let transformed = state.no_prereqs(|state| transform_new_expression(state, expression));
	let rendered = render_node(state, transformed);
	let diagnostics = state.diags.flush();
	assert!(diagnostics.is_empty(), "unexpected diagnostics: {diagnostics:?}");
	rendered
}

#[test]
fn derives_id_for_keyless_constant_builder() {
	with_constant_project(
		"import { Constant } from \"@lisachandra/constant\";\nexport const c = new Constant().add(\"A\", 1).build();\n",
		|state| {
			let emitted = render_new_expression(state);
			assert!(
				emitted.contains(r#"Constant.new("g_c0fb6e4f255e613e3b7b0504")"#),
				"missing derived group id:\n{emitted}"
			);
		},
	);
}

#[test]
fn preserves_explicit_constant_id_escape_hatch() {
	with_constant_project(
		"import { Constant } from \"@lisachandra/constant\";\nexport const explicit = new Constant(\"g_0123456789abcdef01234567\").add(\"A\", 1).build();\n",
		|state| {
			let emitted = render_new_expression(state);
			assert!(
				emitted.contains(r#"Constant.new("g_0123456789abcdef01234567")"#),
				"explicit id was not preserved:\n{emitted}"
			);
		},
	);
}

#[test]
fn derives_id_through_import_alias_and_satisfies_wrapper() {
	with_constant_project(
		"import { Constant as Group } from \"@lisachandra/constant\";\nexport const wrapped = (new Group().add(\"A\", 1).build() satisfies { A: number });\n",
		|state| {
			let emitted = render_new_expression(state);
			assert!(
				emitted.contains(r#"Group.new("g_44611b64c2cf70c199a57f10")"#),
				"missing alias-derived group id:\n{emitted}"
			);
		},
	);
}

#[test]
fn ignores_unrelated_constant_classes() {
	with_constant_project(
		"class Constant { constructor(_key?: string) {} }\nconst value = new Constant();\nprint(value);\n",
		|state| {
			let emitted = render_new_expression(state);
			assert_eq!(emitted, "Constant.new()", "local class must not gain a key:\n{emitted}");
		},
	);
}

#[test]
fn derives_the_same_id_from_project_relative_paths() {
	assert_eq!(
		constantgroups::derive_id("src/test.ts", "c"),
		"g_c0fb6e4f255e613e3b7b0504"
	);
	assert_eq!(
		constantgroups::derive_id("src/request-tracker.ts", "RequestLimits"),
		"g_3a2f02c747c337257e7d18ff"
	);
}

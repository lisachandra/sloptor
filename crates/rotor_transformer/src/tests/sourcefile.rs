//! `sourcefile_test.go`

use super::{render_list, with_test_state};
use crate::exports::{ExportShape, choose_export_shape};
use crate::prelude::*;
use crate::sourcefile::{ensure_module_return, prepend_header};

/// Producer keys, re-export reads and namespace keys must share the same map.
#[test]
fn mangled_export_forms_share_runtime_keys() {
	let temporary_root = super::repo_root().join(".tmp");
	std::fs::create_dir_all(&temporary_root).expect("temporary root");
	let directory = tempfile::tempdir_in(temporary_root).expect("fixture directory");
	let files = [
		(
			"tsconfig.json",
			r#"{"compilerOptions":{"noLib":true,"strict":true,"moduleResolution":"node"},"include":["*.ts"]}"#,
		),
		(
			"owned.ts",
			"export const original = 1; export function compute() { return original; } export default compute;",
		),
		(
			"barrel.ts",
			"export { original as renamed } from './owned'; export * as namespace from './owned'; export * from './owned';",
		),
		(
			"consumer.ts",
			"import main, { original as localName } from './owned'; import * as namespace from './owned'; export const result = localName + namespace.original; main();",
		),
	];
	for (name, source) in files {
		std::fs::write(directory.path().join(name), source).expect("fixture source");
	}
	let root = rotor_support::fsutil::real_path(directory.path()).expect("fixture path");
	let root_text = root.to_string_lossy().into_owned();
	let output = format!("{root_text}/out");
	let rojo = Box::leak(Box::new(crate::state::RojoContext {
		resolver: rotor_rojo::RojoResolver::synthetic(&output),
		path_translator: rotor_rojo::PathTranslator::new(&root_text, &output, "", false, true),
		runtime_lib_rbx_path: None,
		project_path: root_text.clone(),
		pkg_rojo_resolvers: Vec::new(),
		node_modules_path_mapping: crate::nodemodulespath::NodeModulesPathMapping::default(),
		project_reference_paths: std::collections::HashMap::new(),
		node_modules_path: format!("{root_text}/node_modules"),
		runtime_roots: Vec::new(),
		type_roots: Vec::new(),
		use_case_sensitive_file_names: true,
	}));
	let rojo: &'static crate::state::RojoContext = rojo;
	for file in ["owned.ts", "barrel.ts", "consumer.ts"] {
		super::with_state(&root, file, |state| {
			state.set_rojo_context(rojo, Some(crate::state::ProjectType::Package));
			static MAP: std::sync::LazyLock<std::collections::BTreeMap<String, String>> =
				std::sync::LazyLock::new(|| {
					["original", "compute", "renamed", "namespace"]
						.into_iter()
						.map(|name| (name.to_owned(), format!("opaque_{name}")))
						.collect()
				});
			state.property_mangles = Some(&MAP);
			let statements = crate::sourcefile::transform_source_file(state);
			let emitted = render_list(state, statements);
			if file == "owned.ts" {
				assert!(emitted.contains("opaque_original = original"), "{emitted}");
				assert!(emitted.contains("opaque_compute = compute"), "{emitted}");
				assert!(emitted.contains("default = compute"), "{emitted}");
			} else if file == "consumer.ts" {
				assert!(
					emitted.contains("local localName = _owned.opaque_original"),
					"{emitted}"
				);
				assert!(emitted.contains("namespace.opaque_original"), "{emitted}");
				assert!(emitted.contains("local main = _owned.default"), "{emitted}");
			} else {
				assert!(
					emitted.contains(
						"exports.opaque_renamed = TS.import(script, script.Parent, \"owned\").opaque_original"
					),
					"{emitted}"
				);
				assert!(
					emitted.contains("exports.opaque_namespace = TS.import(script, script.Parent, \"owned\")"),
					"{emitted}"
				);
				assert!(emitted.contains("exports[_k] = _v"), "{emitted}");
			}
		});
	}
}

#[test]
fn choose_export_shape_cases() {
	let cases = [
		("no exports", false, false, false, false, ExportShape::None),
		("export equals", true, false, false, false, ExportShape::ExportEquals),
		(
			"export equals wins over everything",
			true,
			true,
			true,
			true,
			ExportShape::ExportEquals,
		),
		(
			"export from forces exports table",
			false,
			true,
			false,
			false,
			ExportShape::ExportsTable,
		),
		(
			"mutable export forces exports table",
			false,
			false,
			true,
			false,
			ExportShape::ExportsTable,
		),
		(
			"mutable + immutable still exports table",
			false,
			false,
			true,
			true,
			ExportShape::ExportsTable,
		),
		(
			"only immutable exports return map",
			false,
			false,
			false,
			true,
			ExportShape::ReturnMap,
		),
	];
	for (name, export_equals, export_from, mutable, immutable, want) in cases {
		assert_eq!(
			choose_export_shape(export_equals, export_from, mutable, immutable),
			want,
			"{name}"
		);
	}
}

#[test]
fn ensure_module_return_cases() {
	with_test_state(|s| {
		// empty ModuleScript gets return nil
		let list = s.ast.new_list();
		ensure_module_return(&mut s.ast, list, true);
		assert_eq!(render_list(s, list), "return nil\n");

		// non-return last statement gets return nil
		let list = s.ast.new_list();
		let x = s.ast.id("x");
		let one = s.ast.num(1.0);
		let declaration = s.ast.variable_declaration(x, Some(one.into()));
		s.ast.list_push(list, declaration);
		ensure_module_return(&mut s.ast, list, true);
		assert_eq!(render_list(s, list), "local x = 1\nreturn nil\n");

		// existing return suppresses return nil
		let list = s.ast.new_list();
		let exports = s.ast.global_id("exports");
		let statement = s.ast.return_statement(exports);
		s.ast.list_push(list, statement);
		ensure_module_return(&mut s.ast, list, true);
		assert_eq!(render_list(s, list), "return exports\n");

		// trailing comments are skipped when finding the return
		let list = s.ast.new_list();
		let exports = s.ast.global_id("exports");
		let statement = s.ast.return_statement(exports);
		s.ast.list_push(list, statement);
		let comment = s.ast.comment(" trailing");
		s.ast.list_push(list, comment);
		ensure_module_return(&mut s.ast, list, true);
		assert_eq!(render_list(s, list), "return exports\n-- trailing\n");

		// non-ModuleScript never gets return nil
		let list = s.ast.new_list();
		let x = s.ast.id("x");
		let one = s.ast.num(1.0);
		let declaration = s.ast.variable_declaration(x, Some(one.into()));
		s.ast.list_push(list, declaration);
		ensure_module_return(&mut s.ast, list, false);
		assert_eq!(render_list(s, list), "local x = 1\n");
	});
}

fn push_return_nil(s: &mut State<'_>, list: Statements) {
	let nil = s.ast.nil();
	let statement = s.ast.return_statement(nil);
	s.ast.list_push(list, statement);
}

fn push_comment(s: &mut State<'_>, list: Statements, text: &str) {
	let comment = s.ast.comment(text);
	s.ast.list_push(list, comment);
}

#[test]
fn prepend_header_cases() {
	// header is the first line
	with_test_state(|s| {
		let list = s.ast.new_list();
		push_return_nil(s, list);
		prepend_header(s, list);
		assert_eq!(
			render_list(s, list),
			"-- Compiled with sloptor v3.0.0-beta.4-fork.3\nreturn nil\n"
		);
	});

	// directive comments hoist above the header
	with_test_state(|s| {
		let list = s.ast.new_list();
		push_comment(s, list, "!strict");
		push_comment(s, list, " regular comment");
		push_return_nil(s, list);
		prepend_header(s, list);
		assert_eq!(
			render_list(s, list),
			"--!strict\n-- Compiled with sloptor v3.0.0-beta.4-fork.3\n-- regular comment\nreturn nil\n"
		);
	});

	// the runtime-lib import joins the header after the version comment; without a Rojo
	// context the state lands on the Package `_G[script]` form
	with_test_state(|s| {
		s.uses_runtime_lib = true;
		let list = s.ast.new_list();
		push_comment(s, list, "!strict");
		push_return_nil(s, list);
		prepend_header(s, list);
		assert_eq!(
			render_list(s, list),
			"--!strict\n-- Compiled with sloptor v3.0.0-beta.4-fork.3\nlocal TS = _G[script]\nreturn nil\n"
		);
	});

	// the directive scan stops at the first non-directive
	with_test_state(|s| {
		let list = s.ast.new_list();
		push_comment(s, list, " leading");
		push_comment(s, list, "!native"); // not at head: stays below the header
		push_return_nil(s, list);
		prepend_header(s, list);
		assert_eq!(
			render_list(s, list),
			"-- Compiled with sloptor v3.0.0-beta.4-fork.3\n-- leading\n--!native\nreturn nil\n"
		);
	});
}

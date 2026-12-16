//! Emitted constant-registry completion and receipt tests.

use std::fs;

use rotor_transformer::derive_id;
use serde_json::Value;

use super::output::build;
use super::{NO_LIB_GLOBAL_STUBS, Temp, write_project};
use crate::ProjectOptions;

const TSCONFIG: &str = r#"{
	"compilerOptions": {
		"allowSyntheticDefaultImports": true,
		"module": "CommonJS",
		"moduleResolution": "Node",
		"noLib": true,
		"moduleDetection": "force",
		"strict": true,
		"target": "ESNext",
		"types": [],
		"typeRoots": ["node_modules/@lisachandra"],
		"rootDir": "src",
		"outDir": "out"
	},
	"include": ["src"]
}"#;

const CONSTANT_DECLARATION: &str = "export class Constant<T extends object = object> {\n\
	constructor(sourceKey?: string);\n\
	add<K extends string, V>(key: K, value: V): Constant<T & { [P in K]: V }>;\n\
	build(): T;\n\
}\n";

fn read_json(path: &std::path::Path) -> Value {
	serde_json::from_slice(&fs::read(path).expect("JSON reads")).expect("valid JSON")
}

fn registry_fixture() -> Temp {
	let temp = write_project("@scope/constants-fixture", "");
	temp.write("tsconfig.json", TSCONFIG);
	temp.write(
		"node_modules/@lisachandra/constant/package.json",
		r#"{"name":"@lisachandra/constant","version":"1.0.0","main":"out/init.luau","types":"out/index.d.ts"}"#,
	);
	temp.write(
		"node_modules/@lisachandra/constant/out/index.d.ts",
		CONSTANT_DECLARATION,
	);
	temp.write("node_modules/@lisachandra/constant/out/init.luau", "return {}\n");
	temp.write(
		"src/client/constants.json",
		r#"{"g_0123456789abcdef01234567":{"VALUE":7}}"#,
	);
	temp.write("src/server/constants.json", "{}");
	temp.write(
		"src/shared/thing.ts",
		"import { Constant } from \"@lisachandra/constant\";\nexport const sharedC = new Constant().add(\"SHARED\", 1).build();\n",
	);
	temp.write(
		"src/client/only.ts",
		"import { Constant } from \"@lisachandra/constant\";\nexport const clientC = new Constant().add(\"CLIENT\", 1).build();\n",
	);
	temp.write(
		"src/server/only.ts",
		"import { Constant } from \"@lisachandra/constant\";\nexport const serverC = new Constant().add(\"SERVER\", 1).build();\n",
	);
	temp
}

#[test]
fn build_completes_emitted_constant_registries_without_touching_source() {
	let temp = registry_fixture();
	let shared_id = derive_id("src/shared/thing.ts", "sharedC");
	let client_id = derive_id("src/client/only.ts", "clientC");
	let server_id = derive_id("src/server/only.ts", "serverC");
	let source_client = fs::read(temp.join("src/client/constants.json")).expect("source registry");
	let source_server = fs::read(temp.join("src/server/constants.json")).expect("source registry");

	let result = build(&temp.dir(), &ProjectOptions::default());
	assert!(result.diagnostics.is_empty(), "diagnostics: {:?}", result.diagnostics);

	for (rel, id) in [
		("out/shared/thing.luau", &shared_id),
		("out/client/only.luau", &client_id),
		("out/server/only.luau", &server_id),
	] {
		let text = fs::read_to_string(temp.join(rel)).expect("compiled output");
		assert!(
			text.contains(&format!("Constant.new(\"{id}\")")),
			"{rel} missing derived id {id}:\n{text}"
		);
	}

	let client = read_json(&temp.join("out/client/constants.json"));
	let client_object = client.as_object().expect("client registry object");
	assert_eq!(
		client_object
			.get("g_0123456789abcdef01234567")
			.and_then(|v| v.get("VALUE")),
		Some(&Value::from(7))
	);
	assert!(
		client_object.contains_key(&shared_id),
		"client registry missing {shared_id}"
	);
	assert!(
		client_object.contains_key(&client_id),
		"client registry missing {client_id}"
	);
	assert!(
		!client_object.contains_key(&server_id),
		"client registry must not include server group"
	);

	let server = read_json(&temp.join("out/server/constants.json"));
	let server_object = server.as_object().expect("server registry object");
	assert!(
		server_object.contains_key(&shared_id),
		"server registry missing {shared_id}"
	);
	assert!(
		server_object.contains_key(&server_id),
		"server registry missing {server_id}"
	);
	assert!(
		!server_object.contains_key(&client_id),
		"server registry must not include client group"
	);

	assert_eq!(
		fs::read(temp.join("src/client/constants.json")).expect("source registry"),
		source_client,
		"source client registry was modified"
	);
	assert_eq!(
		fs::read(temp.join("src/server/constants.json")).expect("source registry"),
		source_server,
		"source server registry was modified"
	);

	let receipt = read_json(&temp.join("out/rbxts.constants.json"));
	assert_eq!(receipt.get("version"), Some(&Value::from(1)));
	let registries = receipt
		.get("registries")
		.and_then(Value::as_array)
		.expect("receipt registries");
	assert_eq!(registries.len(), 2, "receipt registries: {registries:?}");
	assert_eq!(registries[0].get("path"), Some(&Value::from("client/constants.json")));
	assert_eq!(registries[1].get("path"), Some(&Value::from("server/constants.json")));
	let added = |index: usize| -> Vec<String> {
		registries[index]
			.get("added")
			.and_then(Value::as_array)
			.expect("added array")
			.iter()
			.map(|value| value.as_str().expect("added id").to_owned())
			.collect()
	};
	let mut want_client = vec![shared_id.clone(), client_id.clone()];
	let mut want_server = vec![shared_id.clone(), server_id.clone()];
	want_client.sort();
	want_server.sort();
	let mut got_client = added(0);
	let mut got_server = added(1);
	got_client.sort();
	got_server.sort();
	assert_eq!(got_client, want_client);
	assert_eq!(got_server, want_server);

	let groups = receipt.get("groups").and_then(Value::as_array).expect("receipt groups");
	let ids: Vec<&str> = groups
		.iter()
		.map(|group| group.get("id").and_then(Value::as_str).expect("group id"))
		.collect();
	assert!(ids.contains(&shared_id.as_str()));
	assert!(ids.contains(&client_id.as_str()));
	assert!(ids.contains(&server_id.as_str()));
}

#[test]
fn build_completes_registry_with_groups_from_referenced_project() {
	let temp = Temp::new();
	temp.write("package.json", r#"{"name":"@scope/root"}"#);
	temp.write(
		"tsconfig.json",
		r#"{
	"compilerOptions": {
		"allowSyntheticDefaultImports": true,
		"module": "CommonJS",
		"moduleResolution": "Node",
		"noLib": true,
		"moduleDetection": "force",
		"strict": true,
		"target": "ESNext",
		"types": [],
		"typeRoots": ["node_modules/@lisachandra"],
		"rootDir": "src",
		"outDir": "out"
	},
	"include": ["src"],
	"references": [{ "path": "./packages/tether" }]
}"#,
	);
	temp.write("src/globals.d.ts", NO_LIB_GLOBAL_STUBS);
	temp.write("src/client/constants.json", "{}");
	temp.write("src/shared/root.ts", "export {};\n");
	temp.write(
		"node_modules/@lisachandra/constant/package.json",
		r#"{"name":"@lisachandra/constant","version":"1.0.0","main":"out/init.luau","types":"out/index.d.ts"}"#,
	);
	temp.write(
		"node_modules/@lisachandra/constant/out/index.d.ts",
		CONSTANT_DECLARATION,
	);
	temp.write("node_modules/@lisachandra/constant/out/init.luau", "return {}\n");
	temp.write(
		"packages/tether/package.json",
		r#"{"name":"@scope/tether","version":"1.0.0","main":"out/init.luau","types":"out/index.d.ts"}"#,
	);
	temp.write(
		"packages/tether/tsconfig.json",
		r#"{
	"compilerOptions": {
		"allowSyntheticDefaultImports": true,
		"composite": true,
		"module": "CommonJS",
		"moduleResolution": "Node",
		"noLib": true,
		"moduleDetection": "force",
		"strict": true,
		"target": "ESNext",
		"types": [],
		"typeRoots": ["node_modules/@lisachandra"],
		"rootDir": "src",
		"outDir": "out"
	},
	"include": ["src"]
}"#,
	);
	temp.write("packages/tether/src/globals.d.ts", NO_LIB_GLOBAL_STUBS);
	temp.write("packages/tether/src/index.ts", "export {};\n");
	temp.write(
		"packages/tether/src/group.ts",
		"import { Constant } from \"@lisachandra/constant\";\nexport const tetherC = new Constant().add(\"TETHER\", 1).build();\n",
	);
	temp.write(
		"packages/tether/node_modules/@lisachandra/constant/package.json",
		r#"{"name":"@lisachandra/constant","version":"1.0.0","main":"out/init.luau","types":"out/index.d.ts"}"#,
	);
	temp.write(
		"packages/tether/node_modules/@lisachandra/constant/out/index.d.ts",
		CONSTANT_DECLARATION,
	);
	temp.write(
		"packages/tether/node_modules/@lisachandra/constant/out/init.luau",
		"return {}\n",
	);
	build(
		&temp.join("packages/tether").to_string_lossy(),
		&ProjectOptions::default(),
	);
	let result = build(&temp.dir(), &ProjectOptions::default());
	assert!(result.diagnostics.is_empty(), "diagnostics: {:?}", result.diagnostics);
	let tether_id = derive_id("src/group.ts", "tetherC");
	let registry = read_json(&temp.join("out/client/constants.json"));
	assert!(
		registry
			.as_object()
			.is_some_and(|object| object.contains_key(&tether_id)),
		"root registry missing referenced group {tether_id}: {registry}"
	);
}

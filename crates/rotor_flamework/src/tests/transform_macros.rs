//! `transform_macros_test.go`

use std::rc::Rc;

use super::{StateSpec, collect_call_expressions, emit_node, with_state};
use crate::transform_macro_types::MacroRuntime;
use crate::transform_macros::transform_flamework_call;

fn fixed_uuid(uuid: &'static str) -> MacroRuntime {
	MacroRuntime {
		uuid: Some(Rc::new(move || Ok(uuid.to_owned()))),
		..MacroRuntime::default()
	}
}

/// Every call in `src/main.ts` transformed with `runtime`, printed; `prime` calls are transformed
/// first and not printed.
fn transform_calls(tsconfig: &str, lines: &[&str], runtime: fn() -> MacroRuntime, prime: usize) -> Vec<String> {
	let spec = StateSpec::new(
		vec![
			(
				"package.json",
				r#"{"name":"fixture-game","version":"1.0.0"}"#.to_owned(),
			),
			("tsconfig.json", tsconfig.to_owned()),
			("src/main.ts", lines.join("\n")),
		],
		"src/main.ts",
	);
	with_state(&spec, |state, file| {
		let mut runtime = runtime();
		if runtime.build_guard.is_none() {
			runtime.build_guard = state.macro_runtime().build_guard;
		}
		state.macro_runtime = runtime.clone();
		collect_call_expressions(file)
			.into_iter()
			.enumerate()
			.filter_map(|(index, call)| {
				let result = transform_flamework_call(state, call, &runtime)
					.unwrap_or_else(|error| panic!("transformFlameworkCall({index}) error = {error}"));
				(index >= prime).then(|| emit_node(result.expression.expect("macro expression"), file))
			})
			.collect()
	})
}

const STRICT: &str = r#"{"compilerOptions":{"strict":true},"include":["src/**/*.ts"]}"#;

#[test]
fn transform_flamework_call_builds_generic_literal_caller_and_tuple_macros() {
	let printed = transform_calls(
		STRICT,
		&[
			"type Generic<T, M extends string> = { _flamework_macro_generic: [T, M] };",
			"type Caller<M extends string> = { _flamework_macro_caller: M };",
			"type Many<T> = { _flamework_macro_many: T };",
			"declare function inspect<T>(value?: T): T;",
			r#"inspect<Generic<"payload", "text">>();"#,
			r#"inspect<Many<["left", 7, true, undefined]>>();"#,
			r#"inspect<Many<Array<"left" | 7>>>();"#,
			r#"inspect<Caller<"line">>();"#,
		],
		|| fixed_uuid("00000000-0000-4000-8000-000000000000"),
		0,
	);

	assert_eq!(
		printed,
		[
			r#"inspect<Generic<"payload", "text">>("\"payload\"" as never)"#,
			"inspect<Many<[\n    \"left\",\n    7,\n    true,\n    undefined\n]>>([\n    \"left\" as never,\n    7 as never,\n    true as never,\n    undefined as never\n] as never)",
			"inspect<Many<Array<\"left\" | 7>>>([\n    \"left\" as never,\n    7 as never\n] as never)",
			r#"inspect<Caller<"line">>(8 as never)"#,
		]
	);
}

#[test]
fn transform_flamework_call_builds_mapped_generic_many_from_original_program_call() {
	let printed = transform_calls(
		r#"{"compilerOptions":{"noLib":true,"strict":true},"files":["src/main.ts"]}"#,
		&[
			"interface GenericMetadata<T> { id: string; text: string; }",
			"type Many<T> = T & { _flamework_macro_many: T };",
			"type Generic<T, M extends keyof GenericMetadata<T>> = GenericMetadata<T>[M] & { _flamework_macro_generic: [T, M] };",
			"type GenericMany<T, M extends keyof GenericMetadata<T>> = Many<{ [K in M]: Generic<T, K> }>;",
			"declare function inspect<T>(value?: Many<T>): T;",
			"interface Payload { count: number; enabled: boolean; label: string; }",
			r#"inspect<GenericMany<Payload, "id" | "text">>();"#,
		],
		MacroRuntime::default,
		0,
	);

	assert_eq!(printed.len(), 1, "call count");
	assert!(
		printed[0].contains(r#""id":"#) && printed[0].contains(r#""text":"#),
		"mapped GenericMany output = {:?}, want id and text members",
		printed[0]
	);
}

#[test]
fn macro_guards_rename_nested_fields_without_changing_literal_values() {
	let printed = transform_calls(
		STRICT,
		&[
			"type Generic<T, M extends string> = { _flamework_macro_generic: [T, M] };",
			"declare function inspect<T>(value?: Generic<T, \"guard\">): T;",
			"interface Base { count: number; }",
			"interface Payload extends Base { nested: { kind: \"count\" }; }",
			"inspect<Payload>();",
		],
		|| MacroRuntime {
			property_renamer: Some(Rc::new(|name| format!("opaque_{name}"))),
			..MacroRuntime::default()
		},
		0,
	);
	let emitted = printed[0].split("Payload>(").last().expect("macro argument");
	for key in ["count", "nested", "kind"] {
		assert!(emitted.contains(&format!("\"opaque_{key}\"")), "{emitted}");
	}
	assert!(emitted.contains("[\"literal\"](\"count\")"), "{emitted}");
}

#[test]
fn reflected_property_keys_rename_without_changing_matching_literal_values() {
	let printed = transform_calls(
		STRICT,
		&[
			"type Many<T> = { _flamework_macro_many: T };",
			"type ReflectedKey<T extends string> = T & { _flamework_intrinsic: [\"property-key\", T] };",
			"declare function inspect<T>(value?: Many<T>): T;",
			r#"inspect<["object_raw", [ReflectedKey<"string">, "string"], ReflectedKey<"ok">, "ok"]>();"#,
		],
		|| MacroRuntime {
			property_renamer: Some(Rc::new(|name| match name {
				"string" => "opaqueField".to_owned(),
				"ok" => "opaqueDiscriminator".to_owned(),
				_ => name.to_owned(),
			})),
			..MacroRuntime::default()
		},
		0,
	);
	assert_eq!(printed.len(), 1);
	let emitted = printed[0].split(">>(").last().expect("macro argument");
	assert!(emitted.contains("\"opaqueField\""), "{emitted}");
	assert!(emitted.contains("\"opaqueDiscriminator\""), "{emitted}");
	assert!(emitted.contains("\"object_raw\""), "{emitted}");
	assert!(emitted.contains("\"string\" as never"), "{emitted}");
	assert!(emitted.contains("\"ok\" as never"), "{emitted}");
}

#[test]
fn reflected_property_keys_survive_mapped_nested_and_discriminated_schemas() {
	let printed = transform_calls(
		STRICT,
		&[
			"type Many<T> = { _flamework_macro_many: T };",
			"type ReflectedKey<T> = T & { readonly _flamework_intrinsic: [\"property-key\", T] };",
			"type ObjectSchema<T> = [\"object_raw\", { [K in keyof T]-?: [ReflectedKey<K>, Schema<T[K]>] }[keyof T][]];",
			"type Schema<T> = T extends string ? [\"literal\", T] : T extends number ? [\"number\"] : ObjectSchema<T>;",
			"type Discriminator<T> = { [K in keyof T]: T[K] extends string ? K : never }[keyof T];",
			"type UnionSchema<T> = [\"union\", ReflectedKey<Discriminator<T>>, Discriminator<T> extends infer D ? (T extends T ? [T[D & keyof T], ObjectSchema<Omit<T, D & keyof T>>] : never)[] : never];",
			"interface Base { string: number; }",
			"interface Payload extends Base { nested: { kind: \"string\" }; }",
			"declare function inspect<T>(value?: Many<T>): T;",
			"inspect<ObjectSchema<Payload>>();",
			"inspect<UnionSchema<{ kind: \"string\"; count: number } | { kind: \"number\"; count: number }>>();",
		],
		|| MacroRuntime {
			property_renamer: Some(Rc::new(|name| format!("opaque_{name}"))),
			..MacroRuntime::default()
		},
		0,
	);
	assert_eq!(printed.len(), 2);
	let object = printed[0].split(">>(").last().expect("object schema");
	for key in ["string", "nested", "kind"] {
		assert!(object.contains(&format!("\"opaque_{key}\"")), "{object}");
	}
	assert!(object.contains("\"object_raw\" as never"), "{object}");
	assert!(object.contains("\"string\" as never"), "{object}");
	let union = printed[1].split(">>(").last().expect("union schema");
	assert!(union.contains("\"opaque_kind\""), "{union}");
	assert!(union.contains("\"opaque_count\""), "{union}");
	assert!(union.contains("\"string\" as never"), "{union}");
	assert!(union.contains("\"number\" as never"), "{union}");
	assert!(!union.contains("\"opaque_string\""), "{union}");
}

#[test]
#[should_panic(expected = "A property-key intrinsic requires one string literal")]
fn reflected_property_keys_reject_nonliteral_inputs() {
	transform_calls(
		STRICT,
		&[
			"type Many<T> = { _flamework_macro_many: T };",
			"type ReflectedKey<T> = T & { _flamework_intrinsic: [\"property-key\", T] };",
			"declare function inspect<T>(value?: Many<T>): T;",
			"inspect<[ReflectedKey<number>]>();",
		],
		MacroRuntime::default,
		0,
	);
}

#[test]
#[should_panic(expected = "Invalid property-key intrinsic usage")]
fn reflected_property_keys_reject_missing_inputs() {
	transform_calls(
		STRICT,
		&[
			"type Many<T> = { _flamework_macro_many: T };",
			"type ReflectedKey = { _flamework_intrinsic: [\"property-key\"] };",
			"declare function inspect<T>(value?: Many<T>): T;",
			"inspect<[ReflectedKey]>();",
		],
		MacroRuntime::default,
		0,
	);
}

#[test]
#[should_panic(expected = "Invalid property-key intrinsic usage")]
fn reflected_property_keys_reject_extra_inputs() {
	transform_calls(
		STRICT,
		&[
			"type Many<T> = { _flamework_macro_many: T };",
			"type ReflectedKey = { _flamework_intrinsic: [\"property-key\", \"first\", \"second\"] };",
			"declare function inspect<T>(value?: Many<T>): T;",
			"inspect<[ReflectedKey]>();",
		],
		MacroRuntime::default,
		0,
	);
}

#[test]
fn reflected_property_keys_remain_readable_without_a_renamer() {
	let printed = transform_calls(
		STRICT,
		&[
			"type Many<T> = { _flamework_macro_many: T };",
			"type ReflectedKey<T> = T & { _flamework_intrinsic: [\"property-key\", T] };",
			"declare function inspect<T>(value?: Many<T>): T;",
			"inspect<[ReflectedKey<\"field\">, \"field\"]>();",
		],
		MacroRuntime::default,
		0,
	);
	let emitted = printed[0].split(">>(").last().expect("macro argument");
	assert_eq!(emitted.matches("\"field\" as never").count(), 2, "{emitted}");
}

#[test]
fn transform_flamework_call_preserves_caller_many_literal_creation_order() {
	let printed = transform_calls(
		STRICT,
		&[
			"interface GenericMetadata<T> { id: string; text: string; }",
			"interface Payload { value: string; }",
			"type Many<T> = T & { _flamework_macro_many: T };",
			"type Generic<T, M extends keyof GenericMetadata<T>> = GenericMetadata<T>[M] & { _flamework_macro_generic: [T, M] };",
			"type GenericMany<T, M extends keyof GenericMetadata<T>> = Many<{ [K in M]: Generic<T, K> }>;",
			"type Caller<M extends string> = { _flamework_macro_caller: M };",
			"type CallerMany<M extends string> = Many<{ [K in M]: Caller<K> }>;",
			"declare function inspect<T>(value?: Many<T>): T;",
			r#"inspect<GenericMany<Payload, "id" | "text">>();"#,
			r#"inspect<CallerMany<"line" | "character" | "text" | "uuid">>();"#,
		],
		|| fixed_uuid("00000000-0000-4000-8000-000000000004"),
		1,
	);

	assert_eq!(
		printed,
		[
			r#"inspect<CallerMany<"line" | "character" | "text" | "uuid">>({ "text": "inspect<CallerMany<\"line\" | \"character\" | \"text\" | \"uuid\">>()" as never, "line": 10 as never, "character": 1 as never, "uuid": "00000000-0000-4000-8000-000000000004" as never } as never)"#
		]
	);
}

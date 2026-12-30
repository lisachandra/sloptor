//! `--mangle-config` end to end: what a renamed build emits, and when it refuses to build.

use super::output::{build, try_build};
use super::{Temp, write_project};
use crate::ProjectOptions;

const KEY: &str = "a test key that is comfortably longer than thirty-two bytes";

const SOURCE: &str = r"
declare function send(value: unknown): void;
interface Car { speed: number; handling: number }
interface Payload { sentField: number }
function make(): Car { return { speed: 1, handling: 2 }; }
const car = make();
print(car.speed + car.handling);
const payload: Payload = { sentField: 1 };
send(payload);
";

fn project(config: &str) -> (Temp, ProjectOptions) {
	let temp = write_project("@scope/mangle-flow", "");
	temp.write("src/main.ts", SOURCE);
	temp.write("key.txt", KEY);
	temp.write("mangle.config.json", config);
	let options = ProjectOptions {
		mangle_config_path: temp.join("mangle.config.json").to_string_lossy().into_owned(),
		..ProjectOptions::default()
	};
	(temp, options)
}

fn output(temp: &Temp) -> String {
	std::fs::read_to_string(temp.join("out/main.luau")).expect("emitted module")
}

fn failure(temp: &Temp, options: &ProjectOptions) -> String {
	match try_build(&temp.dir(), options) {
		Ok(_) => panic!("the build should fail"),
		Err(failure) => format!("{} {:?}", failure.failure, failure.failure.messages()),
	}
}

#[test]
fn owned_fields_are_renamed_and_boundary_fields_stay_readable() {
	let (temp, options) = project(r#"{"version":1,"release":"1.0.0","keyFile":"key.txt"}"#);
	build(&temp.dir(), &options);
	let text = output(&temp);
	assert!(!text.contains("speed") && !text.contains("handling"), "{text}");
	assert!(text.contains("sentField"), "{text}");
}

#[test]
fn without_a_release_the_build_stays_readable() {
	let (temp, options) = project(r#"{"version":1,"report":"flow.json"}"#);
	build(&temp.dir(), &options);
	assert!(output(&temp).contains("speed"));
	assert!(temp.join("flow.json").exists());
}

#[test]
fn a_release_without_the_key_fails_closed() {
	let (temp, options) = project(r#"{"version":1,"release":"1.0.0","keyFile":"missing.txt"}"#);
	assert!(failure(&temp, &options).contains("secret key"));
}

#[test]
fn a_compile_reads_the_decisions_an_earlier_analysis_wrote() {
	let (temp, analyze) = project(r#"{"version":1,"analyzeOnly":true,"decisionsOut":"decisions.json"}"#);
	build(&temp.dir(), &analyze);
	assert!(temp.join("decisions.json").exists());
	assert!(!temp.join("out/main.luau").exists(), "an analysis-only build emitted");

	temp.write(
		"compile.config.json",
		r#"{"version":1,"decisions":"decisions.json","release":"1.0.0","keyFile":"key.txt"}"#,
	);
	let compile = ProjectOptions {
		mangle_config_path: temp.join("compile.config.json").to_string_lossy().into_owned(),
		..ProjectOptions::default()
	};
	build(&temp.dir(), &compile);
	let text = output(&temp);
	assert!(!text.contains("speed") && text.contains("sentField"), "{text}");

	temp.write("src/main.ts", format!("{SOURCE}\nprint(1);\n"));
	assert!(failure(&temp, &compile).contains("decisions were made without"));
}

#[test]
fn spellings_match_the_tokens_the_build_emitted() {
	let (temp, options) =
		project(r#"{"version":1,"release":"1.0.0","keyFile":"key.txt","decisionsOut":"decisions.json"}"#);
	build(&temp.dir(), &options);
	let text = output(&temp);
	let config = temp.join("mangle.config.json").to_string_lossy().into_owned();
	let spellings = crate::mangle_flow::spellings(&config).expect("spellings");
	let speed = spellings.get("speed").expect("a token for a renamed spelling");
	assert!(
		text.contains(&format!("car.{speed}")),
		"{speed} is not what the build emitted:\n{text}"
	);
	assert!(!spellings.contains_key("sentField"), "a kept spelling has a token");

	temp.write(
		"mangle.config.json",
		r#"{"version":1,"release":"1.0.0","keyFile":"key.txt"}"#,
	);
	let error = crate::mangle_flow::spellings(&config).expect_err("no decision list");
	assert!(error.to_string().contains("decision list"), "{error}");
}

#[test]
fn the_same_key_and_release_emit_the_same_bytes() {
	let (first, options) = project(r#"{"version":1,"release":"1.0.0","keyFile":"key.txt"}"#);
	build(&first.dir(), &options);
	let (second, options) = project(r#"{"version":1,"release":"1.0.0","keyFile":"key.txt"}"#);
	build(&second.dir(), &options);
	assert_eq!(output(&first), output(&second));
}

#[test]
fn a_persisted_name_that_would_be_renamed_fails_the_build() {
	let (temp, options) = project(r#"{"version":1,"release":"1.0.0","keyFile":"key.txt"}"#);
	temp.write(
		"src/main.ts",
		"/** @persisted */\ninterface Save { coins: number }\nconst save: Save = { coins: 1 };\nprint(save.coins);\n",
	);
	assert!(failure(&temp, &options).contains("@persisted"));
}

#[test]
fn a_super_call_reaches_the_renamed_method() {
	let (temp, options) = project(r#"{"version":1,"release":"1.0.0","keyFile":"key.txt"}"#);
	temp.write(
		"src/main.ts",
		"class Base { greetOnce(): number { return 1; } }\n\
		 class Derived extends Base { greetOnce(): number { return super.greetOnce() + 1; } }\n\
		 print(new Derived().greetOnce());\n",
	);
	build(&temp.dir(), &options);
	let text = output(&temp);
	assert!(!text.contains("greetOnce"), "{text}");
}

#[test]
fn a_runtime_name_is_spelled_the_way_the_build_spells_the_member() {
	let with_names = format!(
		"{SOURCE}\n/** @runtimeName */\nfunction runtimeName(name: string): string {{ return name; }}\n\
		 print(runtimeName(\"speed\"), runtimeName(\"sentField\"));\n"
	);
	let (temp, options) = project(r#"{"version":1,"release":"1.0.0","keyFile":"key.txt"}"#);
	temp.write("src/main.ts", &with_names);
	build(&temp.dir(), &options);
	let text = output(&temp);
	assert!(
		!text.contains("speed"),
		"a renamed member's runtime name kept its spelling:\n{text}"
	);
	assert!(
		text.contains("\"sentField\""),
		"a kept member's runtime name changed:\n{text}"
	);

	let (readable, options) = project(r#"{"version":1}"#);
	readable.write("src/main.ts", &with_names);
	build(&readable.dir(), &options);
	assert!(output(&readable).contains("\"speed\""));
}

#[test]
fn a_map_literal_keyed_by_a_renamed_spelling_keeps_its_keys() {
	// The map's keys are strings the program wrote; only the member is renamed.
	let with_map = format!("{SOURCE}\nconst speeds = new Map<string, number>([[\"speed\", 2]]);\nprint(speeds);\n");
	let (temp, options) = project(r#"{"version":1,"release":"1.0.0","keyFile":"key.txt"}"#);
	temp.write("src/main.ts", &with_map);
	temp.write(
		"src/map.d.ts",
		"interface Map<K, V> { readonly size: number }\n\
		 interface MapConstructor { new <K, V>(entries: ReadonlyArray<readonly [K, V]>): Map<K, V> }\n\
		 declare const Map: MapConstructor;\n",
	);
	build(&temp.dir(), &options);
	let text = output(&temp);
	assert!(!text.contains("car.speed"), "the member kept its spelling:\n{text}");
	assert!(text.contains("speed = 2"), "the map lost its key:\n{text}");
}

#[test]
fn every_member_form_shares_one_token() {
	let (temp, options) = project(r#"{"version":1,"release":"1.0.0","keyFile":"key.txt"}"#);
	temp.write(
		"src/main.ts",
		"class Counter {\n\
		 \tstatic created = 0;\n\
		 \tcount = 0;\n\
		 \tconstructor(private readonly stepSize: number) {}\n\
		 \tbump(): number { this.count += this.stepSize; Counter.created += 1; return this.count; }\n\
		 \tdoubled(): number { return this.count * 2; }\n\
		 }\n\
		 const counter = new Counter(2);\n\
		 const { count } = counter;\n\
		 const holder = { counter, label: \"x\", read() { return this.label; } };\n\
		 print(counter.bump(), counter.doubled(), count, holder.counter.count, holder.read(), Counter.created);\n",
	);
	build(&temp.dir(), &options);
	let text = output(&temp);
	for name in [
		"created", "count", "stepSize", "bump", "doubled", "counter", "label", "read",
	] {
		let accessed = [".", ":"]
			.iter()
			.any(|prefix| text.contains(&format!("{prefix}{name}")));
		// `local count = …` is the destructured local, not a field; a table key starts its line.
		let keyed = text
			.lines()
			.any(|line| line.trim_start().starts_with(&format!("{name} =")));
		assert!(!accessed && !keyed, "`{name}` survives as a field:\n{text}");
	}
}

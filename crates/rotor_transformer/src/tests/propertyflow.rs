//! Property renaming by boundary flow: a name moves only while every value carrying it stays
//! between types the build owns.
//!
//! Each case is one way a value can leave, or one way it stays inside. The ones that leave are the
//! regressions the old rule list kept missing: a subtype passed through a narrower interface and
//! then serialised, a value handed to `unknown`, a key read at runtime.

use rotor_tsrs::{ProjectOptions, load_project, with_large_stack};

use crate::{FlowAnalysis, FlowOptions, KeepReason};

/// Global declarations standing in for the engine: a `.d.ts` outside any package.
const ENGINE: &str = r#"
declare function send(value: unknown): void;
declare function sendTyped<T>(value: T): void;
"#;

/// Stand-ins for the language's own library, at the path the analysis treats as built in.
const BUILTIN: &str = r#"
declare function pairs<T>(value: T): T;
declare function keep<T>(value: T): T;
"#;

/// A project holding `files` (paths relative to the project root), analysed with `options`. A
/// `tsconfig.json` among them replaces the default one.
///
/// `options` receives the project root, so a case can name entries and owned roots absolutely, the
/// way the compiler receives them.
fn analyze(
	files: &[(&str, &str)],
	options: impl FnOnce(&str) -> FlowOptions + Send,
	test: impl FnOnce(&FlowAnalysis) + Send,
) {
	let files: Vec<(String, String)> = files
		.iter()
		.map(|(path, text)| ((*path).to_owned(), (*text).to_owned()))
		.collect();
	with_large_stack(move || {
		let directory = tempfile::tempdir().expect("a temporary directory");
		let tsconfig = r#"{
	"compilerOptions": {
		"module": "commonjs",
		"moduleResolution": "Node",
		"noLib": true,
		"moduleDetection": "force",
		"strict": true,
		"target": "ESNext",
		"rootDir": "src"
	},
	"include": ["src"]
}"#;
		if !files.iter().any(|(path, _)| path == "tsconfig.json") {
			std::fs::write(directory.path().join("tsconfig.json"), tsconfig).expect("the tsconfig writes");
		}

		let mut all = vec![
			("src/engine.d.ts".to_owned(), ENGINE.to_owned()),
			("src/@rbxts/compiler-types/lua.d.ts".to_owned(), BUILTIN.to_owned()),
		];
		all.extend(files);
		for (path, text) in &all {
			let path = directory.path().join(path);
			std::fs::create_dir_all(path.parent().expect("a parent directory")).expect("the directory");
			std::fs::write(path, text).expect("the file writes");
		}

		let root = rotor_support::fsutil::real_path(directory.path()).expect("the directory resolves");
		let project = ProjectOptions {
			checkers: Some(1),
			single_threaded: Some(true),
			skip_validation: true,
		};
		let loaded = load_project(&root.join("tsconfig.json"), &project).expect("the project loads");
		let root = root.to_string_lossy().replace('\\', "/");
		let analysis = crate::analyze_flows(loaded.program, &options(&root));
		test(&analysis);
	});
}

fn reason(analysis: &FlowAnalysis, name: &str) -> Option<KeepReason> {
	analysis.kept().get(name).map(|kept| kept.reason)
}

#[track_caller]
fn assert_renamed(analysis: &FlowAnalysis, name: &str) {
	assert!(
		analysis.renamed().contains_key(name),
		"`{name}` should be renamed, but it was kept: {:?}",
		analysis.kept().get(name),
	);
}

#[track_caller]
fn assert_kept(analysis: &FlowAnalysis, name: &str, expected: KeepReason) {
	assert_eq!(
		reason(analysis, name),
		Some(expected),
		"`{name}` should be kept as {expected:?}"
	);
	assert!(
		!analysis.renamed().contains_key(name),
		"`{name}` is both kept and renamed"
	);
}

#[test]
fn members_that_stay_between_owned_types_are_renamed() {
	let source = r#"
interface Car { speed: number; boostAmount: number }
function make(): Car { return { speed: 1, boostAmount: 2 }; }
function total(car: Car) { return car.speed + car.boostAmount; }
total(make());
"#;
	analyze(
		&[("src/main.ts", source)],
		|_| FlowOptions::default(),
		|analysis| {
			assert_renamed(analysis, "speed");
			assert_renamed(analysis, "boostAmount");
		},
	);
}

#[test]
fn a_value_handed_to_the_engine_keeps_every_name_it_carries() {
	let source = r#"
interface Payload { score: number; nested: { inner: number } }
const payload: Payload = { score: 1, nested: { inner: 2 } };
send(payload);
"#;
	analyze(
		&[("src/main.ts", source)],
		|_| FlowOptions::default(),
		|analysis| {
			assert_kept(analysis, "score", KeepReason::Boundary);
			assert_kept(analysis, "nested", KeepReason::Boundary);
			assert_kept(analysis, "inner", KeepReason::Boundary);
		},
	);
}

#[test]
fn a_value_moved_into_an_owned_unknown_slot_keeps_its_names() {
	let source = r#"
interface Record_ { stored: number }
function store(value: unknown) { return value; }
const record: Record_ = { stored: 1 };
store(record);
"#;
	analyze(
		&[("src/main.ts", source)],
		|_| FlowOptions::default(),
		|analysis| {
			assert_kept(analysis, "stored", KeepReason::Boundary);
		},
	);
}

#[test]
fn a_subtype_passed_through_a_narrower_interface_keeps_the_members_it_hides() {
	let source = r#"
interface Narrow { id: number }
interface Wide extends Narrow { secret: number }
interface Unrelated { nearby: number }
function forward(value: Narrow) { send(value); }
const wide: Wide = { id: 1, secret: 2 };
forward(wide);
const unrelated: Unrelated = { nearby: 3 };
unrelated.nearby;
"#;
	analyze(
		&[("src/main.ts", source)],
		|_| FlowOptions::default(),
		|analysis| {
			assert_kept(analysis, "id", KeepReason::Boundary);
			assert_kept(analysis, "secret", KeepReason::Boundary);
			assert_renamed(analysis, "nearby");
		},
	);
}

#[test]
fn pairs_keeps_the_table_keys_but_not_the_values_shapes() {
	let source = r#"
interface Inner { deep: number }
interface Table { shallow: Inner }
const table: Table = { shallow: { deep: 1 } };
pairs(table);
"#;
	analyze(
		&[("src/main.ts", source)],
		|_| FlowOptions::default(),
		|analysis| {
			assert_kept(analysis, "shallow", KeepReason::DynamicKey);
			assert_renamed(analysis, "deep");
		},
	);
}

#[test]
fn a_builtin_that_passes_values_through_is_not_a_boundary() {
	let source = r#"
interface Car { wheel: number }
const car: Car = keep({ wheel: 1 });
car.wheel;
"#;
	analyze(
		&[("src/main.ts", source)],
		|_| FlowOptions::default(),
		|analysis| {
			assert_renamed(analysis, "wheel");
		},
	);
}

#[test]
fn a_key_known_only_at_runtime_keeps_the_receivers_names() {
	let source = r#"
interface Settings { volume: number; brightness: number }
const settings: Settings = { volume: 1, brightness: 2 };
function read(key: keyof Settings) { return settings[key]; }
read("volume");
"#;
	analyze(
		&[("src/main.ts", source)],
		|_| FlowOptions::default(),
		|analysis| {
			assert_kept(analysis, "volume", KeepReason::DynamicKey);
			assert_kept(analysis, "brightness", KeepReason::DynamicKey);
		},
	);
}

#[test]
fn a_literal_held_by_an_index_signature_keeps_its_keys() {
	let source = r#"
interface Entry { label: string }
const replacements: Readonly<Record<string, Readonly<Record<string, string>>>> = {
	first: { oldId: "newId" },
};
const entries: { [id: string]: Entry } = { someEntry: { label: "x" } };
function lookup(version: string, id: string) { return replacements[version]?.[id]; }
print(lookup("first", "oldId"), entries["someEntry"]?.label);
"#;
	analyze(
		&[("src/main.ts", source)],
		|_| FlowOptions::default(),
		|analysis| {
			// `Readonly<…>` maps its members through `T[P]`, which hides them: a boundary either way.
			for name in ["first", "oldId"] {
				assert!(analysis.kept().contains_key(name), "`{name}` should be kept");
			}
			assert_kept(analysis, "someEntry", KeepReason::DynamicKey);
			// The value behind the key is still this build's own shape.
			assert_renamed(analysis, "label");
		},
	);
}

#[test]
fn a_string_written_as_a_key_keeps_its_spelling() {
	let source = r#"
interface Settings { quoted: number }
const settings: Settings = { quoted: 1 };
settings["quoted"];
"#;
	analyze(
		&[("src/main.ts", source)],
		|_| FlowOptions::default(),
		|analysis| {
			assert_kept(analysis, "quoted", KeepReason::StringKey);
		},
	);
}

#[test]
fn an_enum_member_keeps_its_name() {
	let source = r#"
enum Mode { Fast, Slow }
const mode = Mode.Fast;
"#;
	analyze(
		&[("src/main.ts", source)],
		|_| FlowOptions::default(),
		|analysis| {
			assert_kept(analysis, "Fast", KeepReason::EnumMember);
			assert_kept(analysis, "Slow", KeepReason::EnumMember);
		},
	);
}

#[test]
fn a_value_given_to_a_library_keeps_its_names() {
	let package = r#"export declare function register<T>(value: T): void;"#;
	let manifest = r#"{ "name": "pkg", "version": "1.0.0", "types": "index.d.ts" }"#;
	let source = r#"
import { register } from "pkg";
register({ hidden: 1 });
"#;
	analyze(
		&[
			("node_modules/pkg/package.json", manifest),
			("node_modules/pkg/index.d.ts", package),
			("src/main.ts", source),
		],
		|_| FlowOptions::default(),
		|analysis| {
			assert_kept(analysis, "hidden", KeepReason::Boundary);
		},
	);
}

#[test]
fn a_spec_follows_the_decision_instead_of_making_it() {
	let main = r#"
export interface Car { follower: number }
export const car: Car = { follower: 1 };
"#;
	let spec = r#"
import { car } from "./main";
send(car);
"#;
	analyze(
		&[("src/main.ts", main), ("src/main.spec.ts", spec)],
		|root| FlowOptions {
			entries: vec![format!("{root}/src/main.ts")],
			..FlowOptions::default()
		},
		|analysis| {
			assert_renamed(analysis, "follower");
			assert_eq!(analysis.following_files(), 1);
		},
	);
}

#[test]
fn without_entries_every_non_spec_file_decides() {
	let main = r#"
export interface Car { decider: number }
export const car: Car = { decider: 1 };
"#;
	let other = r#"
import { car } from "./main";
send(car);
"#;
	analyze(
		&[("src/main.ts", main), ("src/other.ts", other)],
		|_| FlowOptions::default(),
		|analysis| {
			assert_kept(analysis, "decider", KeepReason::Boundary);
		},
	);
}

#[test]
fn the_keep_list_keeps_a_name_the_analysis_would_rename() {
	let source = r#"
interface Car { Position: number }
const car: Car = { Position: 1 };
car.Position;
"#;
	analyze(
		&[("src/main.ts", source)],
		|_| FlowOptions {
			keep_names: ["Position".to_owned()].into_iter().collect(),
			..FlowOptions::default()
		},
		|analysis| {
			assert_kept(analysis, "Position", KeepReason::KeepList);
		},
	);
}

#[test]
fn a_public_marker_keeps_the_name() {
	let source = r#"
interface Api {
	/** @public */
	exposed: number;
}
const api: Api = { exposed: 1 };
api.exposed;
"#;
	analyze(
		&[("src/main.ts", source)],
		|_| FlowOptions::default(),
		|analysis| {
			assert_kept(analysis, "exposed", KeepReason::PublicMarker);
		},
	);
}

#[test]
fn an_anchored_boundary_renames_with_a_fixed_token() {
	let source = r#"
/** @anchored */
interface Wire { tick: number }
const wire: Wire = { tick: 1 };
send(wire);
"#;
	analyze(
		&[("src/main.ts", source)],
		|_| FlowOptions::default(),
		|analysis| {
			assert_renamed(analysis, "tick");
			assert!(analysis.anchored().contains("tick"));
		},
	);
}

#[test]
fn a_persisted_name_the_rule_would_rename_is_a_conflict() {
	let source = r#"
/** @persisted */
interface Save { coins: number }
const save: Save = { coins: 1 };
save.coins;
"#;
	analyze(
		&[("src/main.ts", source)],
		|_| FlowOptions::default(),
		|analysis| {
			assert!(analysis.persisted_conflicts().contains_key("coins"));
		},
	);
}

#[test]
fn a_persisted_name_that_reaches_the_store_is_not_a_conflict() {
	let source = r#"
/** @persisted */
interface Save { gems: number }
const save: Save = { gems: 1 };
send(save);
"#;
	analyze(
		&[("src/main.ts", source)],
		|_| FlowOptions::default(),
		|analysis| {
			assert_kept(analysis, "gems", KeepReason::Boundary);
			assert!(analysis.persisted_conflicts().is_empty());
		},
	);
}

#[test]
fn a_type_argument_ties_a_generic_containers_slot_to_the_callers_type() {
	let source = r#"
interface Box<T> { held: T; flush(): void }
interface Doc { field: number }
function makeBox<T>(held: T): Box<T> {
	return { held, flush: () => sendTyped(held) };
}
const box = makeBox<Doc>({ field: 1 });
box.held.field;
"#;
	analyze(
		&[("src/main.ts", source)],
		|_| FlowOptions::default(),
		|analysis| {
			assert_kept(analysis, "field", KeepReason::Boundary);
			assert_renamed(analysis, "flush");
		},
	);
}

#[test]
fn a_spread_reaches_the_spread_values_members() {
	let source = r#"
interface Extra { spreadMember: number }
const extra: Extra = { spreadMember: 1 };
send({ ...extra, own: 2 });
"#;
	analyze(
		&[("src/main.ts", source)],
		|_| FlowOptions::default(),
		|analysis| {
			assert_kept(analysis, "spreadMember", KeepReason::Boundary);
			assert_kept(analysis, "own", KeepReason::Boundary);
		},
	);
}

#[test]
fn a_cast_through_unknown_keeps_the_names() {
	let source = r#"
interface Shape { casted: number }
const shape: Shape = { casted: 1 };
const opaque = shape as unknown;
"#;
	analyze(
		&[("src/main.ts", source)],
		|_| FlowOptions::default(),
		|analysis| {
			assert_kept(analysis, "casted", KeepReason::Boundary);
		},
	);
}

#[test]
fn a_decorated_member_keeps_its_name_and_hands_over_its_class() {
	let source = r#"
declare function Command(options: { name: string }): (target: object, key: string) => void;
class Commands {
	@Command({ name: "predict" })
	predict(mode: string): void {}

	helper(state: { settled: number }): void {}
}
new Commands().helper({ settled: 1 });
"#;
	analyze(
		&[("src/main.ts", source)],
		|_| FlowOptions::default(),
		|analysis| {
			assert_kept(analysis, "predict", KeepReason::Boundary);
			assert_kept(analysis, "helper", KeepReason::Boundary);
			assert_kept(analysis, "settled", KeepReason::Boundary);
		},
	);
}

#[test]
fn a_name_declared_by_a_file_a_library_imports_keeps_its_spelling() {
	let index = r#"export { Motion } from "./motion";"#;
	let motion = r#"export interface Motion { dispose(): void }"#;
	let manifest = r#"{ "name": "pkg", "version": "1.0.0", "types": "index.d.ts" }"#;
	let source = r#"
import type { Motion } from "pkg";
interface Owned { dispose(): void }
const owned: Owned = { dispose: () => {} };
owned.dispose();
export type Unused = Motion;
"#;
	analyze(
		&[
			("node_modules/pkg/package.json", manifest),
			("node_modules/pkg/index.d.ts", index),
			("node_modules/pkg/motion.d.ts", motion),
			("src/main.ts", source),
		],
		|_| FlowOptions::default(),
		|analysis| {
			assert_kept(analysis, "dispose", KeepReason::ForeignDeclaration);
		},
	);
}

#[test]
fn an_entry_that_matches_no_file_is_reported() {
	analyze(
		&[("src/main.ts", "export const value = 1;")],
		|root| FlowOptions {
			entries: vec![format!("{root}/src/missing.ts")],
			..FlowOptions::default()
		},
		|analysis| {
			assert_eq!(analysis.missing_entries().len(), 1);
		},
	);
}

#[test]
fn members_added_to_a_library_interface_reach_its_store() {
	let package = r#"
export interface Document {}
export declare function save(document: Document): void;
"#;
	let manifest = r#"{ "name": "pkg", "version": "1.0.0", "types": "index.d.ts" }"#;
	let source = r#"
import { save, type Document } from "pkg";
interface Preset { payload: string }
declare module "pkg" {
	interface Document { presets?: { latest?: Preset } }
}
const document: Document = { presets: { latest: { payload: "x" } } };
save(document);
"#;
	analyze(
		&[
			("node_modules/pkg/package.json", manifest),
			("node_modules/pkg/index.d.ts", package),
			("src/main.ts", source),
		],
		|_| FlowOptions::default(),
		|analysis| {
			assert_kept(analysis, "presets", KeepReason::ForeignDeclaration);
			assert_kept(analysis, "payload", KeepReason::Boundary);
		},
	);
}

#[test]
fn members_added_to_a_library_interface_keep_their_names_without_a_store() {
	// The matter shape: a registry the library fills and reads by the names it is sent.
	let package = r#"
export interface Components {}
export declare const Components: Components;
"#;
	let manifest = r#"{ "name": "pkg", "version": "1.0.0", "types": "index.d.ts" }"#;
	let source = r#"
import { Components } from "pkg";
declare module "pkg" {
	interface Components { MatchState: { blueScore: number } }
}
print(Components.MatchState.blueScore);
"#;
	analyze(
		&[
			("node_modules/pkg/package.json", manifest),
			("node_modules/pkg/index.d.ts", package),
			("src/main.ts", source),
		],
		|_| FlowOptions::default(),
		|analysis| {
			assert_kept(analysis, "MatchState", KeepReason::ForeignDeclaration);
			assert_kept(analysis, "blueScore", KeepReason::Boundary);
		},
	);
}

/// A hooks library: two functions the cases list, and one they do not.
const HOOKS: &str = r#"
export declare function useMemo<T>(factory: () => T, deps: ReadonlyArray<unknown>): T;
export declare function useEffect(effect: () => void, deps?: ReadonlyArray<unknown>): void;
export declare function remember<T>(value: T): T;
"#;

const HOOKS_MANIFEST: &str = r#"{ "name": "@scope/hooks", "version": "1.0.0", "types": "index.d.ts" }"#;

const ARRAYS: &str = r#"
interface Array<T> { length: number; [index: number]: T }
interface ReadonlyArray<T> { readonly length: number; readonly [index: number]: T }
"#;

fn hooks_options(_: &str) -> FlowOptions {
	FlowOptions {
		pass_through: ["@scope/hooks#useMemo", "@scope/hooks#useEffect"]
			.into_iter()
			.map(str::to_owned)
			.collect(),
		..FlowOptions::default()
	}
}

#[test]
fn a_listed_library_function_hands_values_through_without_keeping_their_names() {
	let source = r#"
import { useMemo, useEffect, remember } from "@scope/hooks";
interface Model { score: number; label: string }
interface Other { hidden: number }
declare function show(text: string): void;
function render(model: Model) {
	const view = useMemo(() => ({ total: model.score }), [model]);
	useEffect(() => { show(model.label); }, [view.total, model]);
	remember<Other>({ hidden: view.total });
}
render({ score: 1, label: "x" });
"#;
	analyze(
		&[
			("node_modules/@scope/hooks/package.json", HOOKS_MANIFEST),
			("node_modules/@scope/hooks/index.d.ts", HOOKS),
			("src/@rbxts/compiler-types/array.d.ts", ARRAYS),
			("src/main.ts", source),
		],
		hooks_options,
		|analysis| {
			assert_renamed(analysis, "score");
			assert_renamed(analysis, "label");
			assert_renamed(analysis, "total");
			assert_kept(analysis, "hidden", KeepReason::Boundary);
		},
	);
}

#[test]
fn an_unlisted_library_function_keeps_what_it_is_given() {
	let source = r#"
import { useMemo } from "@scope/hooks";
interface Model { score: number }
function render(model: Model) {
	return useMemo(() => model.score, [model]);
}
render({ score: 1 });
"#;
	analyze(
		&[
			("node_modules/@scope/hooks/package.json", HOOKS_MANIFEST),
			("node_modules/@scope/hooks/index.d.ts", HOOKS),
			("src/@rbxts/compiler-types/array.d.ts", ARRAYS),
			("src/main.ts", source),
		],
		|_| FlowOptions::default(),
		|analysis| assert_kept(analysis, "score", KeepReason::Boundary),
	);
}

#[test]
fn a_listed_function_does_not_hide_what_this_build_hands_it_opaquely() {
	// The promise covers the library's own slots, not an `any` or `unknown` of this build's.
	let source = r#"
import { useMemo } from "@scope/hooks";
interface Saved { coins: number }
interface Holder { inner: unknown }
declare const decoded: any;
declare function count(value: number): void;
function render() {
	const saved = useMemo<Saved>(() => decoded, []);
	count(saved.coins);
	const holder = useMemo<Holder>(() => ({ inner: { secret: 1 } }), []);
	return holder;
}
render();
"#;
	analyze(
		&[
			("node_modules/@scope/hooks/package.json", HOOKS_MANIFEST),
			("node_modules/@scope/hooks/index.d.ts", HOOKS),
			("src/@rbxts/compiler-types/array.d.ts", ARRAYS),
			("src/main.ts", source),
		],
		hooks_options,
		|analysis| {
			assert_kept(analysis, "coins", KeepReason::Boundary);
			assert_kept(analysis, "secret", KeepReason::Boundary);
			assert_renamed(analysis, "inner");
		},
	);
}

/// The hooks the game lists, declared the way `@rbxts/react` declares them: functions in an
/// exported namespace, and a setter that is a type alias.
const REACT_HOOKS: &str = r#"
export = React;
declare namespace React {
	type SetStateAction<S> = S | ((prevState: S) => S);
	type Dispatch<A> = (value: A) => void;
	type DependencyList = readonly any[];
	type EffectCallback = () => void;
	interface MutableRefObject<T> { current: T }
	function useState<S>(initialState: S | (() => S)): [S, Dispatch<SetStateAction<S>>];
	function useRef<T>(initialValue: T): MutableRefObject<T>;
	function useCallback<T extends (...args: any[]) => any>(callback: T, deps: DependencyList): T;
	function useEffect(effect: EffectCallback, deps?: DependencyList): void;
	function useLayoutEffect(effect: EffectCallback, deps?: DependencyList): void;
	function useMemo<T>(factory: () => T, deps: DependencyList | undefined): T;
}
"#;

const REACT_HOOKS_SOURCE: &str = r#"
import { useState, useRef, useCallback, useEffect, useLayoutEffect, useMemo } from "@rbxts/react";
interface Draft { title: string; count: number }
declare function show(text: string): void;
function edit(start: Draft) {
	const [draft, setDraft] = useState(start);
	const latest = useRef(draft);
	const bump = useCallback(() => setDraft((previous) => ({ ...previous, count: previous.count + 1 })), [draft]);
	const heading = useMemo(() => ({ caption: draft.title }), [draft]);
	useEffect(() => show(latest.current.title), [draft.title]);
	useLayoutEffect(() => show(heading.caption), [heading]);
	return bump;
}
edit({ title: "x", count: 1 });
"#;

/// Every hook the source calls; the cases drop one to show it keeps.
const REACT_HOOKS_LISTED: [&str; 7] = [
	"@rbxts/react#useState",
	"@rbxts/react#Dispatch",
	"@rbxts/react#useRef",
	"@rbxts/react#useCallback",
	"@rbxts/react#useEffect",
	"@rbxts/react#useLayoutEffect",
	"@rbxts/react#useMemo",
];

fn react_hooks(pass_through: &[&str], test: impl FnOnce(&FlowAnalysis) + Send) {
	let pass_through: Vec<String> = pass_through.iter().map(|&entry| entry.to_owned()).collect();
	analyze(
		&[
			("node_modules/@rbxts/react/package.json", RENDERER_MANIFEST),
			("node_modules/@rbxts/react/index.d.ts", REACT_HOOKS),
			("src/@rbxts/compiler-types/array.d.ts", ARRAYS),
			("src/main.ts", REACT_HOOKS_SOURCE),
		],
		move |_| FlowOptions {
			pass_through: pass_through.into_iter().collect(),
			..FlowOptions::default()
		},
		test,
	);
}

#[test]
fn state_refs_callbacks_memos_and_effects_hand_values_through_when_listed() {
	react_hooks(&REACT_HOOKS_LISTED, |analysis| {
		assert_renamed(analysis, "title");
		assert_renamed(analysis, "count");
		assert_renamed(analysis, "caption");
	});
}

#[test]
fn a_setter_whose_alias_is_not_listed_keeps_what_it_is_given() {
	let listed: Vec<&str> = REACT_HOOKS_LISTED
		.into_iter()
		.filter(|&entry| entry != "@rbxts/react#Dispatch")
		.collect();
	react_hooks(&listed, |analysis| assert_kept(analysis, "count", KeepReason::Boundary));
}

#[test]
fn a_layout_effect_that_is_not_listed_keeps_its_dependencies() {
	let listed: Vec<&str> = REACT_HOOKS_LISTED
		.into_iter()
		.filter(|&entry| entry != "@rbxts/react#useLayoutEffect")
		.collect();
	react_hooks(&listed, |analysis| {
		assert_kept(analysis, "caption", KeepReason::Boundary)
	});
}

/// A renderer standing in for `@rbxts/react`, with one intrinsic element.
const RENDERER: &str = r#"
export declare function createElement(...args: ReadonlyArray<unknown>): unknown;
declare global {
	namespace JSX {
		interface Element {}
		interface IntrinsicElements { frame: { Size?: number; Tint?: number } }
	}
}
"#;

const RENDERER_MANIFEST: &str = r#"{ "name": "@rbxts/react", "version": "1.0.0", "types": "index.d.ts" }"#;

const JSX_TSCONFIG: &str = r#"{
	"compilerOptions": {
		"module": "commonjs",
		"moduleResolution": "Node",
		"noLib": true,
		"moduleDetection": "force",
		"strict": true,
		"target": "ESNext",
		"rootDir": "src",
		"jsx": "react",
		"jsxFactory": "React.createElement"
	},
	"include": ["src"]
}"#;

fn jsx(source: &str, pass_through: &[&str], test: impl FnOnce(&FlowAnalysis) + Send) {
	let pass_through: Vec<String> = pass_through.iter().map(|&entry| entry.to_owned()).collect();
	analyze(
		&[
			("tsconfig.json", JSX_TSCONFIG),
			("node_modules/@rbxts/react/package.json", RENDERER_MANIFEST),
			("node_modules/@rbxts/react/index.d.ts", RENDERER),
			("src/@rbxts/compiler-types/array.d.ts", ARRAYS),
			("src/main.tsx", source),
		],
		move |_| FlowOptions {
			pass_through: pass_through.into_iter().collect(),
			..FlowOptions::default()
		},
		test,
	);
}

const BUTTON: &str = r#"
import * as React from "@rbxts/react";
interface ButtonProps { caption: string; width: number }
declare function show(text: string): void;
function Button(props: ButtonProps) {
	show(props.caption);
	return <frame Size={props.width} />;
}
export const view = <Button caption="x" width={2} />;
"#;

#[test]
fn jsx_on_an_owned_component_hands_its_attributes_to_the_component_when_the_renderer_is_listed() {
	jsx(BUTTON, &["@rbxts/react#createElement"], |analysis| {
		assert_renamed(analysis, "caption");
		assert_renamed(analysis, "width");
		assert_kept(analysis, "Size", KeepReason::ForeignDeclaration);
	});
}

#[test]
fn jsx_on_an_owned_component_keeps_its_attributes_when_the_renderer_is_not_listed() {
	jsx(BUTTON, &[], |analysis| {
		assert_kept(analysis, "caption", KeepReason::Boundary)
	});
}

#[test]
fn props_an_owned_component_spreads_onto_an_intrinsic_element_keep_their_names() {
	let source = r#"
import * as React from "@rbxts/react";
interface PanelProps { Tint?: number; shade: number }
function Panel(props: PanelProps) {
	return <frame {...props} />;
}
export const view = <Panel shade={1} />;
"#;
	jsx(source, &["@rbxts/react#createElement"], |analysis| {
		assert_kept(analysis, "shade", KeepReason::Boundary);
	});
}

#[test]
fn a_wider_value_spread_onto_an_owned_component_keeps_what_the_component_passes_on() {
	// The renderer copies every key of the spread, so `accent` reaches the frame too.
	let source = r#"
import * as React from "@rbxts/react";
interface Look { Tint?: number; glow: number }
interface Theme extends Look { accent: number }
function Panel(props: Look) {
	return <frame {...props} />;
}
declare const theme: Theme;
export const view = <Panel {...theme} />;
"#;
	jsx(source, &["@rbxts/react#createElement"], |analysis| {
		assert_kept(analysis, "accent", KeepReason::Boundary);
	});
}

#[test]
fn a_spread_document_written_through_a_union_slot_reaches_nested_owned_members() {
	let package = r#"
export interface Document {}
export declare function save(document: Document): void;
"#;
	let manifest = r#"{ "name": "pkg", "version": "1.0.0", "types": "index.d.ts" }"#;
	let builtin = r#"
interface ReadonlyArray<T> { readonly first: T }
"#;
	let source = r#"
import { save, type Document } from "pkg";
interface Preset { ruleset: string }
declare module "pkg" {
	interface Document { presets?: ReadonlyArray<Preset>; club?: string }
}
type Write = Document | ((current: Document) => Document);
interface Adapter { read(): Document; write(update: Write): void }
function apply(adapter: Adapter) {
	const current = adapter.read();
	adapter.write({ ...current, club: "x" });
}
"#;
	analyze(
		&[
			("node_modules/pkg/package.json", manifest),
			("node_modules/pkg/index.d.ts", package),
			("src/@rbxts/compiler-types/array.d.ts", builtin),
			("src/main.ts", source),
		],
		|_| FlowOptions::default(),
		|analysis| {
			assert_kept(analysis, "presets", KeepReason::ForeignDeclaration);
			assert_kept(analysis, "ruleset", KeepReason::Boundary);
		},
	);
}

#[test]
fn an_anchored_spelling_that_also_reaches_an_unanchored_store_keeps_its_name() {
	let source = r#"
/** @anchored */
interface Draft { payload: string }
interface Saved { payload: string }
const draft: Draft = { payload: "a" };
send(draft);
const saved: Saved = { payload: "b" };
send(saved);
"#;
	analyze(
		&[("src/main.ts", source)],
		|_| FlowOptions::default(),
		|analysis| {
			assert_kept(analysis, "payload", KeepReason::Boundary);
			assert!(analysis.anchored().is_empty());
		},
	);
}

#[test]
fn a_literal_of_an_anchored_shape_is_anchored_too() {
	let source = r#"
/** @anchored */
interface Draft { lease: { owner: string } }
function write(draft: Draft) { send(draft); }
write({ lease: { owner: "x" } });
"#;
	analyze(
		&[("src/main.ts", source)],
		|_| FlowOptions::default(),
		|analysis| {
			assert_renamed(analysis, "lease");
			assert_renamed(analysis, "owner");
			assert!(analysis.anchored().contains("lease") && analysis.anchored().contains("owner"));
		},
	);
}

#[test]
fn constructing_an_owned_class_without_a_constructor_is_not_a_boundary() {
	let source = r#"
class Base { greetOnce(): number { return 1; } }
class Derived extends Base { greetTwice(): number { return this.greetOnce() * 2; } }
new Derived().greetTwice();
"#;
	analyze(
		&[("src/main.ts", source)],
		|_| FlowOptions::default(),
		|analysis| {
			assert_renamed(analysis, "greetOnce");
			assert_renamed(analysis, "greetTwice");
		},
	);
}

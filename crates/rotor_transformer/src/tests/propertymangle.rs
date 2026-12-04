//! The property-mangling analysis (#836): which names may be rewritten.
//!
//! These pin the two rules that decide whether a rename is safe, at the level the analysis
//! actually reasons: a name is a candidate only when the pass can see every access to it, and a
//! declaration it does not own excludes the name. The regression the first test covers was a
//! shipped build break, not a hypothetical: a nested instance name was renamed out from under
//! `ReactTemplate.fromInstance`, which resolves children by `.Name` at runtime.

use std::collections::BTreeSet;

use rotor_tsrs::{ProjectOptions, load_project, with_large_stack};

/// A one-file project holding `source`, plus a `.d.ts` holding `declarations`.
///
/// The declarations file is what stands in for the generated instance typings: `include` must pick
/// it up so the analysis treats it as a foreign declaration, exactly as it does in the game build.
fn with_declarations<R: Send>(
	declarations: &str,
	source: &str,
	test: impl FnOnce(&'static rotor_tsrs::compiler::Program) -> R + Send,
) -> R {
	with_package(declarations, None, source, test)
}

/// [`with_declarations`], optionally also writing a `node_modules/pkg` package.
///
/// A package under `node_modules` is the only way to exercise `is_foreign_path`'s first rule: a
/// `declare module "pkg"` block inside an ordinary source file is *not* foreign, and asserting on
/// one would test a different thing than the game build hits.
fn with_package<R: Send>(
	declarations: &str,
	package_declarations: Option<&str>,
	source: &str,
	test: impl FnOnce(&'static rotor_tsrs::compiler::Program) -> R + Send,
) -> R {
	with_large_stack(move || {
		let directory = tempfile::tempdir().expect("a temporary directory");
		/*
		 * No `typeRoots`: these fixtures declare everything they use, so the project needs no
		 * `@rbxts` types and stays independent of the testdata tree other cases rely on.
		 */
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

		std::fs::write(directory.path().join("tsconfig.json"), tsconfig).expect("the tsconfig writes");
		std::fs::create_dir(directory.path().join("src")).expect("the source directory");
		std::fs::write(directory.path().join("src/instances.d.ts"), declarations).expect("the declarations write");
		std::fs::write(directory.path().join("src/test.ts"), source).expect("the source writes");

		/*
		 * A real package shape, not a `declare module` block: `is_foreign_path` keys off the
		 * `node_modules/` segment of the declaring file's path, which only exists when the package
		 * is written as one.
		 */
		if let Some(package_declarations) = package_declarations {
			let package_directory = directory.path().join("node_modules/pkg");
			std::fs::create_dir_all(&package_directory).expect("the package directory");
			std::fs::write(
				package_directory.join("package.json"),
				r#"{ "name": "pkg", "version": "1.0.0", "types": "index.d.ts" }"#,
			)
			.expect("the package manifest writes");
			std::fs::write(package_directory.join("index.d.ts"), package_declarations)
				.expect("the package declarations write");
		}

		let root = rotor_support::fsutil::real_path(directory.path()).expect("the directory resolves");
		let options = ProjectOptions {
			checkers: Some(1),
			single_threaded: Some(true),
			skip_validation: true,
		};
		let loaded = load_project(&root.join("tsconfig.json"), &options).expect("the project loads");
		test(loaded.program)
	})
}

/// A generated instance tree, the shape that broke the game build.
///
/// `MatchHud: Folder & { BoostGauge: Frame & { BoostInner: Frame & { ValueText: TextLabel } } }`
/// nests one level per child, which is what the old walker stopped short of.
const NESTED_INSTANCE_TREE: &str = r#"
declare interface TextLabel { Text?: string; }
declare interface Frame { Size?: number; }
declare interface Folder { Name?: string; }

declare const ReplicatedStorage: {
	UI: {
		MatchHud: Folder & {
			BoostGauge: Frame & {
				BoostInner: Frame & {
					ValueText: TextLabel;
				};
				DirectChild: TextLabel;
			};
		};
	};
};
export { ReplicatedStorage };
"#;

/// A component whose props are a protocol table resolved by name at runtime.
const PROTOCOL_SOURCE: &str = r#"
interface Widget {
	readonly size: number;
	readonly templateChildren?: Record<string, unknown>;
}

export function build(): Widget {
	return {
		size: 1,
		templateChildren: { Inner: { Text: "hi" } },
	};
}
"#;

#[test]
fn nested_generated_instance_names_are_foreign_declarations() {
	with_declarations(NESTED_INSTANCE_TREE, PROTOCOL_SOURCE, |program| {
		let analysis = crate::analyze(program, &BTreeSet::new());
		let exemptions = analysis.exemptions();

		/*
		 * The names are members of a `.d.ts` the build does not own, so they must never be
		 * rewritten. Only the outermost level resolved before the walker was fixed, which is what
		 * left `BoostInner` a candidate while `BoostGauge` was exempt.
		 */
		for name in ["BoostInner", "ValueText", "DirectChild", "BoostGauge", "MatchHud"] {
			assert!(
				exemptions.contains_key(name),
				"{name} must be exempt: it names a Roblox Instance, resolved by .Name at runtime"
			);
			assert!(!analysis.is_mangled(name), "{name} must not be a candidate");
		}
	});
}

#[test]
fn a_registry_allowlist_entry_exempts_the_name() {
	/*
	 * `templateChildren` is the escape hatch's motivating case. The string lives in prebuilt Luau
	 * (`childrenSymbol = "templateChildren"`), so no rule in this crate can see it; the registry's
	 * authored list is the only thing that can hold it back.
	 */
	with_declarations(NESTED_INSTANCE_TREE, PROTOCOL_SOURCE, |program| {
		let mut allowlist = BTreeSet::new();
		allowlist.insert("templateChildren".to_owned());

		let analysis = crate::analyze(program, &allowlist);

		assert!(
			!analysis.is_mangled("templateChildren"),
			"an allowlisted name must not be rewritten"
		);
		assert_eq!(
			analysis
				.exemptions()
				.get("templateChildren")
				.map(|reason| reason.as_str()),
			Some("allowlisted"),
		);
	});
}

#[test]
fn an_unlisted_protocol_key_stays_a_candidate() {
	/*
	 * The other direction, so the test above cannot pass for the wrong reason: without the
	 * allowlist entry the same name *is* mangleable. An exemption that fired regardless would
	 * hide a whole class of real coverage, and the gate in `mangleSentinel.mjs` cannot tell the
	 * difference.
	 */
	with_declarations(NESTED_INSTANCE_TREE, PROTOCOL_SOURCE, |program| {
		let analysis = crate::analyze(program, &BTreeSet::new());

		assert!(
			analysis.is_mangled("templateChildren"),
			"templateChildren is a plain property name; only the allowlist exempts it"
		);
	});
}

/// A spec that satisfies a package interface with an object literal.
///
/// This is the shape that broke `centurionAccessConfig.spec`: `CommandContext` is a package
/// interface, so a fake built as a literal must keep the *declared* spelling of every method the
/// package's own Luau calls. Renaming a literal key is the write-side twin of renaming a read.
const FOREIGN_INTERFACE_SOURCE: &str = r#"
import type { CommandContext } from "pkg";

export function fakeContext(): CommandContext {
	return {
		getData: () => "test",
		reply: (_text: string) => {},
	} as unknown as CommandContext;
}
"#;

/// A package whose interface declares `getData` and `reply`.
const FOREIGN_INTERFACE_DECLARATIONS: &str = r#"
export interface CommandContext {
	getData(): string;
	reply(text: string): void;
}
"#;

#[test]
fn an_object_literal_key_for_a_foreign_interface_is_exempt() {
	with_package(
		NESTED_INSTANCE_TREE,
		Some(FOREIGN_INTERFACE_DECLARATIONS),
		FOREIGN_INTERFACE_SOURCE,
		|program| {
			let analysis = crate::analyze(program, &BTreeSet::new());
			let exemptions = analysis.exemptions();

			/*
			 * The package's prebuilt Luau calls `context:getData()`. A local spelling is only safe
			 * when the declaration is local too; here it is not.
			 */
			for name in ["getData", "reply"] {
				assert!(
					exemptions.contains_key(name),
					"{name} is declared in a package's .d.ts and must keep its spelling"
				);
				assert!(!analysis.is_mangled(name), "{name} must not be a candidate");
			}
		},
	);
}

/// A barrel whose leaf is reached by a walk, plus the dotted path that names it as text.
///
/// This is the `serverRole.spec` shape: the path is *built* from runtime keys and compared to a
/// literal, so mangling the keys renames the left side and not the right.
const DOTTED_PATH_SOURCE: &str = r#"
interface Leaf {
	readonly meta: object;
}

export const barrel = {
	authority: {
		metaless: { nativeAnnouncer: {} as Leaf },
	},
};

export const expectedPaths = [
	"authority.metaless.nativeAnnouncer",
];
"#;

#[test]
fn a_dotted_path_literal_exempts_each_segment() {
	with_declarations(NESTED_INSTANCE_TREE, DOTTED_PATH_SOURCE, |program| {
		let analysis = crate::analyze(program, &BTreeSet::new());
		let exemptions = analysis.exemptions();

		/*
		 * `authority` and `nativeAnnouncer` are exempt for other reasons in the game build; the
		 * point here is that the *path* rule reaches a segment nothing else would hold back.
		 * `metaless` is the one this test introduces, so it is the one asserted.
		 */
		for name in ["metaless", "authority", "nativeAnnouncer"] {
			assert!(
				!analysis.is_mangled(name),
				"{name} appears in a dotted path literal and must keep its spelling"
			);
			assert!(exemptions.contains_key(name), "{name} must be exempt");
		}
	});
}

/// An engine class declared the way `@rbxts/types` declares `Pages`.
///
/// The distinction the regression turns on: `IsFinished` is a *property* signature, while
/// `GetCurrentPage` and `AdvanceToNextPageAsync` are *method* signatures. A collector that only
/// knew properties exempted the first and renamed the other two.
const ENGINE_PAGES_DECLARATIONS: &str = r#"
declare class Pages<T = unknown> {
	readonly IsFinished: boolean;
	GetCurrentPage(this: Pages): Array<T>;
	AdvanceToNextPageAsync(this: Pages): void;
}

declare const players: {
	getBanHistoryAsync(userId: number): Pages<{ IsEligibleForUnban: boolean }>;
};

export { players };
"#;

/// The shape in `src/server/security/banAuthority.ts`: an engine object re-declared locally.
///
/// The cast is what makes this dangerous. `getBanHistoryAsync` is typed by the *engine* to return
/// `Pages<T>`, but the local `as { ... }` throws that away and substitutes a type literal the build
/// owns — so `is_foreign_declaration` sees a `.ts` declaration and calls the member ours.
const ENGINE_METHOD_SOURCE: &str = r#"
import { players } from "./instances";

interface BanHistoryEntry {
	readonly IsEligibleForUnban: boolean;
}

export function readActiveBans(userId: number): ReadonlyArray<BanHistoryEntry> {
	const entries: Array<BanHistoryEntry> = [];
	let pages = players.getBanHistoryAsync(userId) as {
		AdvanceToNextPageAsync: () => void;
		GetCurrentPage: () => ReadonlyArray<BanHistoryEntry>;
		IsFinished: boolean;
	};
	while (true) {
		const page = pages.GetCurrentPage();
		for (const entry of page) {
			if (entry.IsEligibleForUnban) {
				entries.push(entry);
			}
		}

		if (pages.IsFinished) {
			break;
		}

		pages.AdvanceToNextPageAsync();
	}

	return entries;
}
"#;

#[test]
fn an_engine_method_redeclared_by_a_local_cast_is_exempt() {
	with_declarations(ENGINE_PAGES_DECLARATIONS, ENGINE_METHOD_SOURCE, |program| {
		let analysis = crate::analyze(program, &BTreeSet::new());
		let exemptions = analysis.exemptions();

		/*
		 * These two are *methods* in the engine's `.d.ts`. Renaming them emits `pages.sxg0at()`,
		 * which the engine does not answer — and the failure is invisible to the test suite, because
		 * a spec's mock is rewritten in lockstep. `readActiveBans` catches the error and reports "no
		 * bans", so the symptom is a silently disabled security check rather than a crash.
		 */
		for name in ["GetCurrentPage", "AdvanceToNextPageAsync"] {
			assert!(
				exemptions.contains_key(name),
				"{name} is an engine method and must keep its spelling"
			);
			assert!(!analysis.is_mangled(name), "{name} must not be a candidate");
		}

		// The property-form member, which the collector already handled, stays exempt too.
		assert!(!analysis.is_mangled("IsFinished"), "IsFinished must not be a candidate");
	});
}

/// A package exposing a macro, an interface the game owns, and a nested shape under it.
///
/// This is the `MessageEmitter.create<T>()` shape, which broke four specs at once: the macro bakes
/// the type's field names into the emitted module as `serializerMetadata`, so those names are data
/// the transform never rewrites. The nested interface is the part a one-level walk misses — the
/// emitted schema descends the same way the type does.
const MACRO_PACKAGE_DECLARATIONS: &str = r#"
/** @metadata macro */
export declare function createEmitter<T>(): void;

export declare function plainUtility<T>(): void;
"#;

/// The game-side source: one type argument to a foreign macro, one nested interface behind it, and
/// one type argument to a foreign function that is *not* a macro.
const MACRO_TYPE_ARGUMENT_SOURCE: &str = r#"
import { createEmitter, plainUtility } from "pkg";

interface LevelProgress {
	readonly level: number;
	readonly xpForNextLevel: number;
}

interface ProgressionMessage {
	readonly cadence: number;
	readonly progress: LevelProgress;
}

interface PlainPayload {
	readonly unclaimed: number;
}

export const emitter = createEmitter<ProgressionMessage>();
export const plain = plainUtility<PlainPayload>();

export function readCadence(message: ProgressionMessage): number {
	return message.cadence + message.progress.xpForNextLevel;
}

export function readPlain(payload: PlainPayload): number {
	return payload.unclaimed;
}
"#;

#[test]
fn a_type_argument_to_a_foreign_macro_exempts_its_members() {
	with_package(
		NESTED_INSTANCE_TREE,
		Some(MACRO_PACKAGE_DECLARATIONS),
		MACRO_TYPE_ARGUMENT_SOURCE,
		|program| {
			let analysis = crate::analyze(program, &BTreeSet::new());
			let exemptions = analysis.exemptions();

			/*
			 * The macro emits `{ { "cadence", ... }, { "progress", ... } }` into the module. Renaming
			 * `message.cadence` while that table keeps the original spelling makes the serializer read
			 * nil for a field the schema called required, and it throws from inside the package.
			 */
			for name in ["cadence", "progress"] {
				assert_eq!(
					exemptions.get(name),
					Some(&crate::propertymangle::ExemptionReason::MacroTypeArgument),
					"{name} is a member of a type handed to a foreign macro"
				);
				assert!(!analysis.is_mangled(name), "{name} must not be a candidate");
			}

			/*
			 * One level is not enough. `serializerMetadata` nests `xpForNextLevel` under
			 * `progress`, so a walk that stopped at the top-level fields left it renamed while the
			 * metadata still spelled it.
			 */
			for name in ["level", "xpForNextLevel"] {
				assert!(
					exemptions.contains_key(name),
					"{name} is nested under a macro type argument and must keep its spelling"
				);
			}

			/*
			 * And the other direction, which is what #844 was about: a foreign function without the
			 * tag erases its type argument, so nothing it is handed is baked anywhere.
			 * `component<T>()` is the real instance — it expands to `component("Name")` and reads no
			 * type at all, and exempting through it held 47 names readable for nothing.
			 */
			assert!(
				analysis.is_mangled("unclaimed"),
				"a type argument to a foreign non-macro is erased, so its members must mangle"
			);
		},
	);
}

/// A message whose collection member holds the type the schema has to spell.
///
/// This is the `ProgressionMessageMap` shape: `quests: ReadonlyArray<PublicQuestEntry>` puts the
/// fields one level below a type *argument* of the member's type, not on a member of it. A walk
/// that followed only members missed `cadence` entirely and never noticed, because an unrelated
/// `new Array<PublicQuestEntry>()` in another module was exempting it by accident.
const COLLECTION_MEMBER_SOURCE: &str = r#"
import { createEmitter } from "pkg";

interface QuestEntry {
	readonly cadence: string;
	readonly granted: boolean;
}

interface Projection {
	readonly quests: ReadonlyArray<QuestEntry>;
}

export const emitter = createEmitter<Projection>();

export function readCadence(projection: Projection): string {
	return projection.quests[0].cadence;
}
"#;

/// Declarations for the collection-member test: `noLib` is on, so `ReadonlyArray` has to exist.
///
/// Without it the member's type does not resolve to a reference at all, so there is no type argument
/// to follow and the test would pass for the wrong reason.
const COLLECTION_DECLARATIONS: &str = r#"
declare interface ReadonlyArray<T> {
	readonly length: number;
	readonly [index: number]: T;
}
"#;

#[test]
fn a_collection_member_exempts_its_element_types_members() {
	with_package(
		COLLECTION_DECLARATIONS,
		Some(MACRO_PACKAGE_DECLARATIONS),
		COLLECTION_MEMBER_SOURCE,
		|program| {
			let analysis = crate::analyze(program, &BTreeSet::new());
			let exemptions = analysis.exemptions();

			/*
			 * `serializerMetadata` spells `{ "quests", { "list", { "object", { { "cadence", ... } } } } }`,
			 * so `cadence` and `granted` are data the transform never rewrites. The element type's
			 * members are reachable only through `ReadonlyArray`'s own type argument.
			 *
			 * The *reason* recorded is first-wins, so a name the ordinary walk already exempted keeps
			 * that reason; what matters is that it is not a candidate. Asserting the reason here would
			 * pin an ordering between exemption passes rather than the rule under test.
			 */
			for name in ["cadence", "granted"] {
				assert!(
					exemptions.contains_key(name),
					"{name} is nested under a collection member of a macro type argument"
				);
				assert!(!analysis.is_mangled(name), "{name} must not be a candidate");
			}
		},
	);
}

/// A message arm reached through a union, the `PartyQueuePartyReturn` shape.
///
/// Four party messages share this return type, and its payload fields live in one arm of a union.
/// `get_properties_of_type` on a union answers only the members common to every arm, so a walk
/// that treated the union like an interface saw nothing and left `memberUserIds`, `queuedEntryId`
/// and `partyVersionAtEnqueue` as candidates — while `serializerMetadata` spelled all three. A
/// wire-key desync in a live message, found by auditing rather than by a failing spec because the
/// specs' mocks are rewritten in lockstep.
const UNION_ARM_SOURCE: &str = r#"
import { createEmitter } from "pkg";

interface ErrorResult {
	readonly error: string;
	readonly ok: false;
}

interface PartyPayload {
	readonly leaderUserId: number;
	readonly memberUserIds: ReadonlyArray<number>;
	readonly queuedEntryId?: string;
}

type PartyReturn = ErrorResult | { readonly ok: true; readonly party?: PartyPayload };

interface PartyMessageMap {
	readonly queueReturn: PartyReturn;
}

export const emitter = createEmitter<PartyMessageMap>();

export function readHead(payload: PartyReturn): number | undefined {
	return payload.ok && payload.party ? payload.party.memberUserIds[0] : undefined;
}
"#;

#[test]
fn a_union_arm_exempts_the_payload_members_it_carries() {
	with_package(
		COLLECTION_DECLARATIONS,
		Some(MACRO_PACKAGE_DECLARATIONS),
		UNION_ARM_SOURCE,
		|program| {
			let analysis = crate::analyze(program, &BTreeSet::new());
			let exemptions = analysis.exemptions();

			for name in ["memberUserIds", "queuedEntryId", "leaderUserId"] {
				assert!(
					exemptions.contains_key(name),
					"{name} is carried by a union arm of a macro type argument"
				);
				assert!(!analysis.is_mangled(name), "{name} must not be a candidate");
			}
		},
	);
}

/// A local generic: the type argument stays a candidate, because no macro can exist here.
const LOCAL_GENERIC_SOURCE: &str = r#"
interface LocalMessage {
	readonly cadence: number;
}

function identity<T>(value: T): T {
	return value;
}

export const wrapped = identity<LocalMessage>({ cadence: 1 });

export function readCadence(message: LocalMessage): number {
	return message.cadence;
}
"#;

#[test]
fn a_type_argument_to_a_local_function_stays_a_candidate() {
	with_package(NESTED_INSTANCE_TREE, None, LOCAL_GENERIC_SOURCE, |program| {
		let analysis = crate::analyze(program, &BTreeSet::new());

		/*
		 * The rule keys off the callee's declaration being foreign. A local function is expanded by
		 * nobody, so its type argument carries no baked-in names and the field stays mangleable —
		 * this is what keeps the exemption from swallowing the whole program.
		 */
		assert!(
			analysis.is_mangled("cadence"),
			"cadence belongs to a local type argument and must stay a candidate"
		);
	});
}

/// A `new` expression over a package generic: the Flamework-macro shape cannot occur here.
const NEW_EXPRESSION_SOURCE: &str = r#"
interface AudioEvent {
	readonly cue: string;
}

export function makeEvents(): Array<AudioEvent> {
	const events = new Array<AudioEvent>();
	return events;
}

export function readCue(event: AudioEvent): string {
	return event.cue;
}
"#;

#[test]
fn a_type_argument_to_a_new_expression_does_not_exempt() {
	with_package(NESTED_INSTANCE_TREE, None, NEW_EXPRESSION_SOURCE, |program| {
		let analysis = crate::analyze(program, &BTreeSet::new());

		/*
		 * A macro is a decorated function that expands to an expression, so it can only occupy the
		 * callee of a *call*. `new Array<AudioEvent>()` can never be one, and admitting `new` cost
		 * 877 constructor applications in this repo — `Array`, `Map` and `Set` alone accounted for
		 * 859 — each exempting every member of its type argument for no reason.
		 */
		assert!(
			analysis.is_mangled("cue"),
			"cue belongs to a type argument under `new`, where no macro can run"
		);
	});
}

/// A record read through a key the analysis cannot resolve, next to a name it can.
///
/// `total` is the shape the fail-closed check exists for: `summary[field]` can land on any member,
/// so the analysis cannot prove it sees every access. `label` sits on a *different* type that
/// nothing indexes, which is what makes it provable — and it matters that they are separate
/// types: a dynamic key exempts every declared member of the type it indexes, so a member of
/// `Summary` could never be the provable case, however it is read.
const UNRESOLVABLE_ACCESS_SOURCE: &str = r#"
interface Summary {
	readonly total: number;
}

interface Heading {
	readonly label: string;
}

export function readTotal(summary: Summary, field: string): number {
	return summary[field] as number;
}

export function readLabel(view: Heading): string {
	return view.label;
}
"#;

#[test]
fn an_allowlisted_name_the_analysis_cannot_prove_is_a_conflict() {
	/*
	 * Both answers are individually reasonable and they contradict each other. The registry says an
	 * author reviewed `total` and it must keep its spelling; the analysis says it cannot see every
	 * access. Exempting either way keeps the name readable, so this is not a correctness failure —
	 * it is the one case where an allowlist entry silently becomes a claim nobody verified. The
	 * build must refuse it; see `apply_property_mangling`.
	 */
	with_declarations(NESTED_INSTANCE_TREE, UNRESOLVABLE_ACCESS_SOURCE, |program| {
		let mut allowlist = BTreeSet::new();
		allowlist.insert("total".to_owned());

		let analysis = crate::analyze(program, &allowlist);

		let conflict = analysis
			.allowlist_conflicts()
			.get("total")
			.expect("an allowlisted name reached by an unresolvable access must be a conflict");

		assert_eq!(
			conflict.reason.as_str(),
			"dynamic access",
			"the conflict records why the analysis reached the name"
		);
		assert!(
			!conflict.sites.is_empty(),
			"the conflict points at the site that reached it, or it cannot be acted on: {conflict:?}"
		);
		assert!(
			!analysis.is_mangled("total"),
			"the exemption still wins, so the build is correct even while it fails"
		);
	});
}

#[test]
fn an_allowlisted_name_the_analysis_proves_needs_no_conflict() {
	/*
	 * The check must be about the intersection, not about allowlisting. `label` is allowlisted and
	 * the analysis agrees it may stay readable — but for a reason the entry does not address and
	 * does not need to. A redundant entry costs coverage; it does not contradict anything.
	 */
	with_declarations(NESTED_INSTANCE_TREE, UNRESOLVABLE_ACCESS_SOURCE, |program| {
		let mut allowlist = BTreeSet::new();
		allowlist.insert("label".to_owned());

		let analysis = crate::analyze(program, &allowlist);

		assert!(
			analysis.allowlist_conflicts().is_empty(),
			"a name the analysis can rewrite is not a conflict: {:?}",
			analysis.allowlist_conflicts()
		);
		assert_eq!(
			analysis.exemptions().get("label").map(|reason| reason.as_str()),
			Some("allowlisted"),
			"the report still shows the authored reason, which is the more specific statement"
		);
	});
}

#[test]
fn the_conflict_is_recorded_because_the_allowlist_overwrites_the_reason() {
	/*
	 * The ordering this depends on is easy to get wrong and leaves no trace if it is. Build applies
	 * the allowlist with `insert`, so reading the exemption map afterwards shows `allowlisted` for
	 * every entry — including ones the walk had already exempted for a reason of its own. That is
	 * why the conflict has to be recorded during the walk. This asserts the overwrite is what the
	 * report shows, so a future refactor that drops the recording fails here rather than silently
	 * reporting nothing.
	 */
	with_declarations(NESTED_INSTANCE_TREE, UNRESOLVABLE_ACCESS_SOURCE, |program| {
		let mut allowlist = BTreeSet::new();
		allowlist.insert("total".to_owned());

		let analysis = crate::analyze(program, &allowlist);

		assert_eq!(
			analysis.exemptions().get("total").map(|reason| reason.as_str()),
			Some("allowlisted"),
			"the map alone cannot distinguish `reviewed` from `reviewed and also dynamic`"
		);
		assert!(
			analysis.allowlist_conflicts().contains_key("total"),
			"so the conflict has to be kept separately"
		);
	});
}

/// A member marked `@public`, a member whose interface is marked, and an unmarked sibling.
///
/// Spec §1's authoring escape hatch, both forms it documents: the marker on the declaration and the
/// marker on the containing interface.
const PUBLIC_MARKER_SOURCE: &str = r#"
interface TelemetryProjection {
	/** @public */
	readonly dashboardKey: string;
	readonly internalOnly: number;
}

/** @public */
interface ExternalReport {
	readonly reportedField: number;
}

export function read(projection: TelemetryProjection, report: ExternalReport): number {
	return projection.dashboardKey.length + projection.internalOnly + report.reportedField;
}
"#;

#[test]
fn an_at_public_marker_exempts_the_declaration() {
	with_declarations(NESTED_INSTANCE_TREE, PUBLIC_MARKER_SOURCE, |program| {
		let analysis = crate::analyze(program, &BTreeSet::new());

		assert_eq!(
			analysis.exemptions().get("dashboardKey").map(|reason| reason.as_str()),
			Some("public marker"),
			"a member marked @public keeps its spelling"
		);
		assert!(!analysis.is_mangled("dashboardKey"));
	});
}

#[test]
fn an_at_public_marker_on_the_interface_exempts_its_members() {
	with_declarations(NESTED_INSTANCE_TREE, PUBLIC_MARKER_SOURCE, |program| {
		let analysis = crate::analyze(program, &BTreeSet::new());

		assert_eq!(
			analysis.exemptions().get("reportedField").map(|reason| reason.as_str()),
			Some("public marker"),
			"a member of a @public interface keeps its spelling without repeating the marker"
		);
	});
}

/// A document shape that outlives one release.
///
/// The three cases a persisted marker has to tell apart: a member marked on its own, a member
/// carried by a marked interface, and an unmarked member of an unmarked interface that must stay a
/// candidate. The last one is what stops `@persisted` from becoming an opt-in scheme.
const PERSISTED_MARKER_SOURCE: &str = r#"
interface PlayerDocument {
	/** @persisted */
	readonly clubTagCache: string;
	readonly clubId: number;
}

/** @persisted */
interface SaveLedger {
	readonly grantedReceipts: ReadonlyArray<string>;
}

export function read(document_: PlayerDocument, ledger: SaveLedger): number {
	return document_.clubTagCache.length + document_.clubId + ledger.grantedReceipts.size();
}
"#;

#[test]
fn an_at_persisted_marker_exempts_the_declaration() {
	with_declarations(NESTED_INSTANCE_TREE, PERSISTED_MARKER_SOURCE, |program| {
		let analysis = crate::analyze(program, &BTreeSet::new());

		assert_eq!(
			analysis.exemptions().get("clubTagCache").map(|reason| reason.as_str()),
			Some("persisted"),
			"a member marked @persisted keeps its spelling: a saved document already has that key"
		);
		assert!(!analysis.is_mangled("clubTagCache"));
	});
}

#[test]
fn an_at_persisted_marker_on_the_interface_exempts_its_members() {
	with_declarations(NESTED_INSTANCE_TREE, PERSISTED_MARKER_SOURCE, |program| {
		let analysis = crate::analyze(program, &BTreeSet::new());

		assert_eq!(
			analysis
				.exemptions()
				.get("grantedReceipts")
				.map(|reason| reason.as_str()),
			Some("persisted"),
			"a member of a @persisted interface keeps its spelling without repeating the marker"
		);
	});
}

#[test]
fn persisted_is_reported_apart_from_public() {
	with_declarations(NESTED_INSTANCE_TREE, PERSISTED_MARKER_SOURCE, |program| {
		let analysis = crate::analyze(program, &BTreeSet::new());

		/*
		 * The two reasons are different obligations: `public marker` is answered by shipping reader
		 * and writer together, `persisted` only by a migration. A report that blurred them would
		 * hide which names carry the migration.
		 */
		let persisted = analysis.exemptions().get("clubTagCache").map(|reason| reason.as_str());
		assert_eq!(persisted, Some("persisted"));
		assert_ne!(persisted, Some("public marker"));
	});
}

#[test]
fn an_unmarked_member_of_an_unmarked_document_still_mangles() {
	with_declarations(NESTED_INSTANCE_TREE, PERSISTED_MARKER_SOURCE, |program| {
		let analysis = crate::analyze(program, &BTreeSet::new());

		assert!(
			!analysis.exemptions().contains_key("clubId"),
			"an unmarked member of an unmarked interface must stay a candidate, or the marker \
			 becomes an opt-in scheme for the whole shape"
		);
	});
}

#[test]
fn an_unmarked_sibling_still_mangles() {
	/*
	 * The marker has to be narrow, or the rule becomes "every interface with one public field is
	 * readable" — which would be the opt-in scheme §1 rejected.
	 */
	with_declarations(NESTED_INSTANCE_TREE, PUBLIC_MARKER_SOURCE, |program| {
		let analysis = crate::analyze(program, &BTreeSet::new());

		assert!(
			analysis.is_mangled("internalOnly"),
			"a member with no marker and no marked interface is still a candidate"
		);
	});
}

const ANCHORED_MARKER_SOURCE: &str = r#"
/** @anchored */
interface StoredRecord {
	readonly leaseOwner: string;
	readonly expiresAt: number;
}

interface TeleportPayload {
	/** @anchored */
	readonly sessionReference: string;
	readonly launchAttempt: number;
}

export function read(record: StoredRecord, payload: TeleportPayload): number {
	return record.expiresAt + payload.launchAttempt + record.leaseOwner.size() + payload.sessionReference.size();
}
"#;

#[test]
fn an_at_anchored_marker_anchors_the_declaration() {
	with_declarations(NESTED_INSTANCE_TREE, ANCHORED_MARKER_SOURCE, |program| {
		let analysis = crate::analyze(program, &BTreeSet::new());

		assert!(
			analysis.anchored_names().contains("sessionReference"),
			"a member marked @anchored is mangled from a fixed seed, not the release seed"
		);
	});
}

#[test]
fn an_at_anchored_marker_on_the_interface_anchors_its_members() {
	with_declarations(NESTED_INSTANCE_TREE, ANCHORED_MARKER_SOURCE, |program| {
		let analysis = crate::analyze(program, &BTreeSet::new());

		assert!(
			analysis.anchored_names().contains("leaseOwner"),
			"a member of an @anchored interface is anchored without repeating the marker"
		);
		assert!(
			analysis.anchored_names().contains("expiresAt"),
			"every member of the marked interface is anchored, not just the first"
		);
	});
}

#[test]
fn an_anchored_name_is_still_mangled() {
	with_declarations(NESTED_INSTANCE_TREE, ANCHORED_MARKER_SOURCE, |program| {
		let analysis = crate::analyze(program, &BTreeSet::new());

		/*
		 * The whole point of the marker is stability, not readability. Routing it through the
		 * exemption list instead would make a cross-server field readable to a decompiler in
		 * exchange for a problem the seed can solve on its own.
		 */
		assert!(
			analysis.is_mangled("leaseOwner"),
			"anchoring changes the seed, never the candidacy: the name must still be rewritten"
		);
		assert!(
			!analysis.exemptions().contains_key("leaseOwner"),
			"an anchored name is not an exemption and must not appear in the exemption report"
		);
	});
}

#[test]
fn an_unmarked_member_of_an_anchored_interface_shape_is_not_anchored() {
	with_declarations(NESTED_INSTANCE_TREE, ANCHORED_MARKER_SOURCE, |program| {
		let analysis = crate::analyze(program, &BTreeSet::new());

		assert!(
			!analysis.anchored_names().contains("launchAttempt"),
			"a sibling of a marked member in an unmarked interface stays on the release seed"
		);
		assert!(
			analysis.is_mangled("launchAttempt"),
			"not being anchored does not make it exempt"
		);
	});
}

#[test]
fn an_anchored_name_is_anchored_only_while_it_is_a_candidate() {
	with_declarations(NESTED_INSTANCE_TREE, ANCHORED_MARKER_SOURCE, |program| {
		let analysis = crate::analyze(program, &BTreeSet::new());

		/*
		 * An exempt name never reaches the registry, so reporting it as anchored would make the
		 * generator derive a replacement nothing uses. The two lists are disjoint by construction.
		 */
		for name in analysis.anchored_names() {
			assert!(
				analysis.is_mangled(name),
				"{name} is anchored but not a candidate: the report would carry a dead entry"
			);
		}
	});
}

/// An array-destructuring element binds a position, never a member.
const ARRAY_DESTRUCTURE_SOURCE: &str = r#"
export function channelName(parts: ReadonlyArray<string>): string {
	const [, h] = parts;
	return h;
}
"#;

#[test]
fn an_array_destructuring_element_is_not_a_property_candidate() {
	with_declarations("", ARRAY_DESTRUCTURE_SOURCE, |program| {
		let analysis = crate::analyze(program, &BTreeSet::new());

		/*
		 * `const [, h] = parts` reads `parts[1]`; `h` is a fresh local, so no table field is
		 * involved and the name must never reach the registry. It did, as a one-character entry,
		 * and then collided with darklua's minified locals, so the sentinel reported `h` as a leaked
		 * key in the bundled client when there was no leak. 143 names were phantom this way — every
		 * one a `const [a, b] = pcall(...)` binding — and none was read as a key anywhere in the
		 * emitted tree. The pattern's kind decides, so `{ assembly: local }` is unaffected.
		 */
		assert!(
			!analysis.is_mangled("h"),
			"an array element binds a local, so it must not be a candidate"
		);
	});
}

/// Only explicitly cooperating macros release their reflected payload keys.
#[test]
fn cooperating_macros_allow_payload_keys_but_legacy_macros_remain_exempt() {
	with_package(
		"",
		Some(
			r#"
/** @metadata macro mangle-keys */
export declare function supported<T>(): void;
/** @metadata macro */
export declare function legacy<T>(): void;
"#,
		),
		r#"
import { supported, legacy } from "pkg";
interface Supported { wirePayload: number; }
interface Legacy { unhandledPayload: number; }
supported<Supported>();
legacy<Legacy>();
"#,
		|program| {
			let analysis = crate::analyze(program, &BTreeSet::new());
			assert!(analysis.is_mangled("wirePayload"));
			assert!(!analysis.is_mangled("unhandledPayload"));
		},
	);
}

#[test]
fn owned_runtime_exports_are_candidates_without_namespace_accesses() {
	with_declarations(
		"",
		r#"
export function deriveSessionKey(): number { return 1; }
export const policyLimit = 2;
export let mutableBudget = 3;
const internalValue = 4;
export { internalValue as publishedValue };
export interface TypeOnlyShape {}
export type TypeOnlyAlias = number;
export default function main(): number { return policyLimit; }
"#,
		|program| {
			let analysis = crate::analyze(program, &BTreeSet::new());
			for name in ["deriveSessionKey", "policyLimit", "mutableBudget", "publishedValue"] {
				assert!(
					analysis.is_mangled(name),
					"owned runtime export {name} must enter analysis"
				);
			}
			for name in ["internalValue", "TypeOnlyShape", "TypeOnlyAlias", "default", "main"] {
				assert!(!analysis.is_mangled(name), "{name} is not an emitted named export key");
			}
		},
	);
}

const OBJECT_DESTRUCTURE_SOURCE: &str = r#"
interface Part {
	readonly assembly: string;
}

export function readAssembly(part: Part): string {
	const { assembly: local } = part;
	return local;
}
"#;

#[test]
fn an_object_destructuring_element_is_still_a_property_candidate() {
	with_declarations("", OBJECT_DESTRUCTURE_SOURCE, |program| {
		let analysis = crate::analyze(program, &BTreeSet::new());

		/* The other half of the fix: an object pattern does read a member. */
		assert!(
			analysis.is_mangled("assembly"),
			"an object pattern reads a member, so it must remain a candidate"
		);
		assert!(
			!analysis.is_mangled("local"),
			"the renamed binding is a local, not the member"
		);
	});
}

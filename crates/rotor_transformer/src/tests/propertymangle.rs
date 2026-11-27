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
export declare function createEmitter<T>(): void;

export declare function plainUtility<T>(): void;
"#;

/// The game-side source: one type argument to a foreign macro, one nested interface behind it.
const MACRO_TYPE_ARGUMENT_SOURCE: &str = r#"
import { createEmitter } from "pkg";

interface LevelProgress {
	readonly level: number;
	readonly xpForNextLevel: number;
}

interface ProgressionMessage {
	readonly cadence: number;
	readonly progress: LevelProgress;
}

export const emitter = createEmitter<ProgressionMessage>();

export function readCadence(message: ProgressionMessage): number {
	return message.cadence + message.progress.xpForNextLevel;
}
"#;

#[test]
fn a_type_argument_to_a_foreign_callable_exempts_its_members() {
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


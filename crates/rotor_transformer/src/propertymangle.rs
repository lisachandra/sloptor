//! Property mangling: the program-wide pass that decides which property names may be rewritten.
//!
//! Spec: `docs/security/2026-11-26-property-mangling-spec.md` §1–§4, in
//! `rocket-powered-blox-cars`. This is the analysis half; `access.rs` applies the map.
//!
//! The rule is default-mangle with explicit exemptions, so the interesting part is what has to be
//! *proven* exempt. The two failure directions are not symmetric: a wrong exemption leaves a name
//! readable (the obfuscation layer is simply weaker), while a wrong inclusion breaks the game (a
//! wire key or a `FindFirstChild` string stops matching). So this pass is deliberately
//! conservative and reports a reason for every exemption.
//!
//! Three sources of exemption:
//!
//! - **Declared outside this compilation unit.** Engine types (`@rbxts/types`,
//!   `@rbxts/compiler-types`) and packages consumed as prebuilt bytes (`node_modules`,
//!   `packages/@lisachandra`, `packages/@internal`). Those bytes are not rewritten, so renaming
//!   our side of the call would break it.
//! - **Reached through an unresolvable dynamic access.** One `obj[key]` with a non-literal key
//!   means the program can reach *any* member of that value, so the members it could reach are
//!   exempted rather than the whole compilation. That is the safe direction — a wrong exemption
//!   only leaves a name readable, while a wrong rename breaks the game — and it is why blocking
//!   on dynamic access would be too broad: a single `Record` assertion would ship an unmangled
//!   bundle.
//! - **Named in the published registry's `exemptions` list**, the audited allowlist (#837).
//!
//! The one case that *does* fail the build is the two disagreeing: a name the allowlist excuses
//! and the analysis also has to exempt for an unresolvable access. See [`AllowlistConflict`].

use std::collections::{BTreeMap, BTreeSet};

use rotor_tsrs::ast::{self as tsast, ModifierFlags, SymbolFlags};
use rotor_tsrs::checker::{LiteralValue, ObjectFlags, TypeChecker, TypeFlags};
use rotor_tsrs::compiler::Program;
use rotor_tsrs::{Context, P};

use crate::prelude::*;

/// Why one property name was left readable.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ExemptionReason {
	/// Named in the registry's audited `exemptions` list (#837).
	Allowlisted,
	/// Marked `/** @public */`, on the declaration or on its containing interface: an author
	/// stating that the name leaves this program.
	PublicMarker,
	/// Marked `/** @persisted */`, on the declaration or on its containing interface: the name is
	/// written into storage that outlives this release, so renaming it is a data migration.
	///
	/// Distinct from `PublicMarker` on purpose. "Something outside reads this name" and "a document
	/// written by a past release already has this name" are different facts with different exits:
	/// the first is answered by shipping the reader and the writer together, the second only by a
	/// migration. Collapsing them would hide a migration obligation behind a marker that reads like
	/// a visibility decision.
	Persisted,
	/// Exported from a module, so its spelling is part of that module's seam.
	Exported,
	/// A member of an `enum`: a value read, not a key.
	EnumMember,
	/// Declared by a file this build does not compile: a `.d.ts`, the engine's types, or a
	/// prebuilt package.
	ForeignDeclaration,
	/// A member of a type reached through a key this pass cannot rewrite, so renaming it here
	/// would not rename the lookup.
	DynamicAccess,
	/// Reached through `a["name"]`, which the emitter writes through untouched.
	StringIndexed,
	/// No declaration resolved for the member, so the checker cannot say whose it is.
	Unresolved,
	/// Spelled as a string literal somewhere in the program, so some runtime path can still turn
	/// that text into the original key.
	StringLiteral,
	/// Passed as a type argument to a call declared in a file this build does not compile, so a
	/// macro inside that callable may have reflected over the type and baked its member names
	/// into its own output as data.
	MacroTypeArgument,
}

impl ExemptionReason {
	/// Whether this reason is the analysis saying "I cannot prove every site that reaches this
	/// name", as opposed to "this name is provably not mine to rename".
	///
	/// Only the former can contradict an allowlist entry. Being exported, a foreign declaration or
	/// a string literal are stable facts about where a name lives; a dynamic access is a claim
	/// about what the pass could not see, which an author's allowlist entry is precisely the kind
	/// of evidence that may resolve.
	#[must_use]
	pub const fn resolves_dynamic_access(self) -> bool {
		matches!(self, Self::DynamicAccess | Self::StringIndexed | Self::Unresolved)
	}
}

impl ExemptionReason {
	/// The reason's spelling, used in the report.
	#[must_use]
	pub const fn as_str(self) -> &'static str {
		match self {
			Self::Allowlisted => "allowlisted",
			Self::PublicMarker => "public marker",
			Self::Persisted => "persisted",
			Self::Exported => "exported",
			Self::EnumMember => "enum member",
			Self::ForeignDeclaration => "foreign declaration",
			Self::DynamicAccess => "dynamic access",
			Self::StringIndexed => "string indexed",
			Self::Unresolved => "unresolved",
			Self::StringLiteral => "string literal",
			Self::MacroTypeArgument => "macro type argument",
		}
	}
}

/// One mangleable property and the sites that declared it.
#[derive(Clone, Debug, Default, Eq, Ord, PartialEq, PartialOrd)]
pub struct MangleTarget {
	/// Declaration sites, as `file:offset`. Capped by [`MAX_DECLARATION_SITES`] so a widely used
	/// name cannot make the report unbounded.
	pub declarations: Vec<String>,
}

/// One dynamic-access site and how many names it exempted.
///
/// A single `obj[key]` can exempt an entire type's surface, which is a much larger coverage loss
/// than the one access suggests. The report carries the widest of these so "why is this name still
/// readable" is a lookup rather than a mystery — a warning, never a build failure, because dynamic
/// access is sometimes the right design and the pass stays correct either way.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct WideExemption {
	/// Names the site exempted, for ranking.
	pub count: usize,
	/// The site, as `file:offset`.
	pub site: String,
}

/// An allowlisted name the analysis *also* had to exempt for an unresolvable access.
///
/// The two answers contradict each other. The allowlist says "an author reviewed this name and it
/// must stay readable"; the unresolvable access says "I cannot prove every site that reaches this
/// name, so renaming is unsafe". Either the allowlist entry is stale — the name is no longer the
/// hard case it was added for — or an access the author did not know about appeared. Both are
/// worth stopping the build over, because the next reader of the registry takes the entry as a
/// statement that the reason is understood.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct AllowlistConflict {
	/// The name that is both allowlisted and reached by an unresolvable access.
	pub name: String,
	/// The reason the analysis reached, which the allowlist cannot resolve.
	pub reason: ExemptionReason,
	/// The sites that reached it, as `file:offset`. Capped by [`MAX_DECLARATION_SITES`].
	pub sites: Vec<String>,
}

/// The property-mangling analysis for one compilation.
#[derive(Debug, Default)]
pub struct MangleAnalysis {
	/// Property names that may be rewritten.
	mangled: BTreeMap<String, MangleTarget>,
	/// Property names that must keep their spelling.
	exempt: BTreeMap<String, ExemptionReason>,
	/// Names that may be rewritten, but only to a value that does not change between releases.
	///
	/// Not an exemption: the name is still mangled, and still unreadable at decompile time. What
	/// it changes is which seed the registry derives the replacement from. See
	/// [`MangleAnalysis::anchored_names`].
	anchored: BTreeSet<String>,
	/// Dynamic-access sites that exempted more than [`WIDE_EXEMPTION_THRESHOLD`] names.
	wide_exemptions: Vec<WideExemption>,
	/// The registry's audited allowlist, kept so an exemption can be checked against it as the
	/// walk reaches it. See [`AllowlistConflict`].
	allowlist: BTreeSet<String>,
	/// Allowlisted names the analysis also exempted for an unresolvable access. A non-empty list
	/// is a build failure; see [`MangleAnalysis::allowlist_conflicts`].
	conflicts: BTreeMap<String, AllowlistConflict>,
}

impl MangleAnalysis {
	/// Builds the analysis over `program`.
	///
	/// Walks every non-declaration source file once, recording static property accesses and
	/// declarations as candidates and marking anything declared in a foreign file as exempt.
	#[must_use]
	pub fn build(program: &'static Program, allowlist: &BTreeSet<String>) -> Self {
		let mut analysis = Self::default();
		let context = Context::default();

		/*
		 * The allowlist is recorded before the walk, not applied after it, because the walk is
		 * where a name it also reaches is discovered. See
		 * [`MangleAnalysis::record_exemption`]: applying it afterwards with `insert` would
		 * overwrite the inferred reason and leave nothing to compare against.
		 */
		analysis.allowlist = allowlist.clone();

		for &source_file in program.source_files() {
			let file_name = source_file.file_name().to_owned();
			if source_file.is_declaration_file() || is_foreign_path(&file_name) {
				/*
				 * Not descended into: these members are exactly the ones that must not be renamed.
				 * A declaration file's members are recorded as exempt so a name declared only
				 * there is never a candidate.
				 */
				let mut names = Vec::new();
				collect_declared_property_names(source_file, &mut names);
				for name in names {
					analysis
						.exempt
						.entry(name)
						.or_insert(ExemptionReason::ForeignDeclaration);
				}

				continue;
			}

			let handle = program.get_type_checker_for_file(&context, source_file);
			let mut checker_handle = handle;
			let mut checker = TypeChecker::new(&mut checker_handle);
			walk(&mut analysis, &mut checker, source_file.as_node(), &file_name);
			if let Some(module) = checker.get_symbol_at_location(source_file.as_node()) {
				for export in checker.get_exports_of_module(module) {
					if export.name() == "default" {
						continue;
					}
					let target = if export.flags().intersects(SymbolFlags::Alias) {
						checker.get_aliased_symbol(export)
					} else {
						export
					};
					if !crate::exports::is_symbol_of_value(target) {
						continue;
					}
					let foreign = target.declarations().iter().any(|&declaration| {
						tsast::get_source_file_of_node(declaration)
							.is_none_or(|file| file.is_declaration_file() || is_foreign_path(file.file_name()))
					});
					if foreign || target.declarations().is_empty() {
						analysis.record_exemption(export.name(), ExemptionReason::ForeignDeclaration, Some(&file_name));
					} else {
						analysis.record_site(export.name(), file_name.clone());
					}
				}
			}
		}

		/*
		 * The allowlist is stated last, so its reason is the one the report shows: it is the most
		 * specific fact available ("an author reviewed this name"), and it is the reason a reader
		 * needs in order to find the entry rather than the inference that rediscovered it.
		 *
		 * The overwrite is safe precisely because the conflict was already recorded during the
		 * walk, where the inferred reason was still visible.
		 */
		for name in allowlist {
			analysis.exempt.insert(name.clone(), ExemptionReason::Allowlisted);
		}

		/*
		 * Every string literal in the program exempts the property it spells.
		 *
		 * This is the whole-program half of the invariant, and it is deliberately blunt. The
		 * emitter rewrites a property name only at the sites this pass knows about (`a.b`, `a.b()`,
		 * a destructuring read, an object-literal key). A string that happens to equal the name is
		 * *data*: `isBoolAction("jump")`, `Constant.new():add("LAYER_HUD", 100)`,
		 * `FindFirstChild("Position")`. The runtime turns those into keys the rewrite never
		 * touches, so a rename would silently desynchronise them.
		 *
		 * Modelling which callees turn a string into a key is not necessary: exempting first and
		 * renaming second is sound for any callee, and costs only the names the program also
		 * spells as text. Those are names worth keeping readable anyway, because a name the code
		 * writes as a literal is already visible to anyone reading the output.
		 */
		exempt_string_literals(program, &mut analysis);

		/*
		 * A type argument handed to a foreign callable may be reflected over by a macro, which bakes
		 * the type's member names into the emitted module as data this pass never sees.
		 */
		exempt_foreign_type_arguments(program, &mut analysis);

		/*
		 * A dotted path literal names members through a walk: `"authority.metaless.deepSystem"` is
		 * compared against keys the runtime produced, so each segment has to keep its spelling.
		 */
		exempt_dotted_path_segments(program, &mut analysis);

		/*
		 * Owned runtime exports were recorded from the module symbol above: a named import need not
		 * contain a property-access AST node. Foreign exports stay unchanged because their producer
		 * is compiled separately; sharing a compiler does not establish a shared registry.
		 */
		exempt_exported_names(program, &mut analysis);

		/*
		 * Exemption wins over candidacy. It is the conservative direction, and the only one that
		 * cannot break a call site.
		 */
		analysis.mangled.retain(|name, _| !analysis.exempt.contains_key(name));

		/*
		 * Anchoring is read last, and only over what survived: a name that is exempt never reaches
		 * the registry, so it is not anchored — `@persisted` already stops it moving, and reporting
		 * it in both lists would make the registry script derive a replacement it will not use.
		 */
		collect_anchored_names(program, &mut analysis);
		analysis.anchored.retain(|name| analysis.mangled.contains_key(name));

		analysis
	}

	/// The names this compilation may rewrite, sorted.
	#[must_use]
	pub fn mangled_names(&self) -> impl Iterator<Item = &str> {
		self.mangled.keys().map(String::as_str)
	}

	/// Every mangleable name with its declaration sites.
	#[must_use]
	pub const fn mangled(&self) -> &BTreeMap<String, MangleTarget> {
		&self.mangled
	}

	/// The declaration sites recorded for a mangleable name, for the report.
	#[must_use]
	pub fn declarations(&self, name: &str) -> &[String] {
		self.mangled
			.get(name)
			.map_or(&[], |target| target.declarations.as_slice())
	}

	/// Every exemption, for the report.
	#[must_use]
	pub const fn exemptions(&self) -> &BTreeMap<String, ExemptionReason> {
		&self.exempt
	}

	/// Names that must mangle to a value stable across releases, sorted.
	///
	/// A name crosses a release boundary when one process writes it and a different process — one
	/// that may be running a different release — reads it. On Roblox that is **not** the client:
	/// a client always runs its server's place version, so a replicated payload is rebuilt from the
	/// same registry on both sides. It is the server-to-server transports:
	///
	/// - `MemoryStoreService`, where every server in the cluster reads every other server's records
	///   (the session record's lease fields).
	/// - `TeleportData` / `GetJoinData`, where the reader is a different place, and therefore
	///   unconditionally a different process.
	///
	/// Such a name is still a candidate: the point is to hide it, not to keep it readable. But its
	/// replacement has to be derived from something that does not move, because the registry's own
	/// seed is `hash(releaseVersion)` — rotating names on every release is the feature, and it is
	/// precisely wrong for a value another process is holding. So the registry derives these from a
	/// fixed input instead, and a name marked `@anchored` keeps the same mangled spelling across
	/// releases while remaining opaque.
	///
	/// Exempting them instead would be simpler and wrong in the other direction: `@persisted` is the
	/// answer for a value a *past* release wrote (a DataStore document, where renaming means
	/// migration). This is the answer for a value a *concurrent* release wrote, where there is
	/// nothing to migrate and the name simply must not move.
	#[must_use]
	pub const fn anchored_names(&self) -> &BTreeSet<String> {
		&self.anchored
	}

	/// Allowlisted names the analysis also exempted for an unresolvable access, by name.
	///
	/// Non-empty must fail the build. An allowlist entry whose reason the pass cannot reproduce is
	/// a statement nobody can check: it says the name is safe to leave readable *because* of the
	/// entry, while the inference says it is unsafe to rename *for a reason the entry does not
	/// address*. Exempting either way means the name stays readable and the build is correct, which
	/// is why this is a review gate rather than a correctness one — silence is the problem, not
	/// the exemption.
	#[must_use]
	pub const fn allowlist_conflicts(&self) -> &BTreeMap<String, AllowlistConflict> {
		&self.conflicts
	}

	/// Dynamic-access sites that exempted more than [`WIDE_EXEMPTION_THRESHOLD`] names, widest
	/// first.
	///
	/// Reported, never enforced: one `obj[key]` legitimately holding back a whole type is a fact
	/// about the code, not a bug in the pass. Surfacing it turns "why is this name still readable?"
	/// into a lookup.
	#[must_use]
	pub fn wide_exemptions(&self) -> Vec<&WideExemption> {
		let mut wide: Vec<&WideExemption> = self.wide_exemptions.iter().collect();
		wide.sort_by(|left, right| right.count.cmp(&left.count).then_with(|| left.site.cmp(&right.site)));
		wide
	}

	/// Whether `name` may be rewritten.
	#[must_use]
	pub fn is_mangled(&self, name: &str) -> bool {
		self.mangled.contains_key(name)
	}

	fn record_site(&mut self, name: &str, site: String) {
		/*
		 * Only identifiers are candidates. A string key that is not one — `""`, `"2002"`, a
		 * template-literal key built from an id — is data addressed by key, not a property the
		 * emitter writes as `a.b`. Renaming it would mean rewriting the literal, which this pass
		 * does not do, and the registry would fill with junk names.
		 */
		if !rotor_luau::is_valid_identifier(name) {
			return;
		}

		if self.exempt.contains_key(name) {
			return;
		}

		let target = self.mangled.entry(name.to_owned()).or_default();
		if target.declarations.len() < MAX_DECLARATION_SITES && !target.declarations.contains(&site) {
			target.declarations.push(site);
		}
	}

	/// Records one inferred exemption, and a conflict when the name is also allowlisted.
	///
	/// Every inference goes through here rather than writing `self.exempt` directly, so the
	/// allowlist collision is noticed at the site that caused it. Doing it afterwards is not
	/// possible: [`MangleAnalysis::build`] applies the allowlist with `insert`, which overwrites
	/// whatever the walk found, so the map afterwards cannot say whether the name was also
	/// reached. That is why the original `or_insert` calls reported `templateChildren` as
	/// `allowlisted` and hid the fact that it is reached through prebuilt Luau.
	///
	/// Only the reasons that mean "an access I cannot resolve" are conflicts. Being allowlisted
	/// *and* exported, or allowlisted *and* mentioned in a string literal, is not a contradiction:
	/// the allowlist and the inference agree the name must stay readable, and the allowlist is
	/// simply the more specific statement — that is the dead-weight case the registry test already
	/// rejects, and it costs coverage, not correctness.
	fn record_exemption(&mut self, name: &str, reason: ExemptionReason, site: Option<&str>) {
		if reason.resolves_dynamic_access() && self.allowlist.contains(name) {
			let conflict = self
				.conflicts
				.entry(name.to_owned())
				.or_insert_with(|| AllowlistConflict {
					name: name.to_owned(),
					reason,
					sites: Vec::new(),
				});

			if let Some(site) = site
				&& conflict.sites.len() < MAX_DECLARATION_SITES
				&& !conflict.sites.iter().any(|known| known == site)
			{
				conflict.sites.push(site.to_owned());
			}
		}

		self.exempt.entry(name.to_owned()).or_insert(reason);
	}

	/// Exempts every declared member of the type of `expression`.
	///
	/// Used when a key cannot be rewritten: the access still reads the *original* spelling at
	/// runtime, so any member it could reach has to keep that spelling. Anything not on this type's
	/// surface is unaffected, which is why this is narrower than blocking the compilation.
	///
	/// A type assertion is looked *through*: `(table as Record<string, T>)[key]` describes how the
	/// reader treats the value, not what the value contains. The members that matter are the
	/// asserted-to type's when that has some, and the underlying value's otherwise — a `Record`
	/// assertion would otherwise report no members and silently exempt nothing, which is how
	/// `playerInputActions[action]` would have mangled `jump` out from under `isBoolAction("jump")`.
	fn exempt_members_of(
		&mut self,
		expression: P<Node>,
		checker: &mut TypeChecker<'_>,
		reason: ExemptionReason,
		site: String,
	) {
		let mut members = self.named_members_of(expression, checker);
		if members.is_empty() {
			/*
			 * Look through parentheses and assertions to the value itself. `(table as Record<..>)[k]`
			 * is a parenthesized `as` expression, so both have to be unwrapped; the type of the
			 * assertion is `Record<..>`, which has no named members to read.
			 */
			let mut current = expression;
			while let Some(inner) = unparen(current) {
				current = inner;
			}

			members = self.named_members_of(current, checker);
		}

		/*
		 * Count the names that were still mangleable, not the size of the member list: a type whose
		 * members are all already exempt (engine types, exports) loses nothing here, and reporting
		 * that as a wide exemption would point at the wrong sites.
		 */
		let newly_exempt = members
			.iter()
			.filter(|name| !self.exempt.contains_key(*name) && self.mangled.contains_key(*name))
			.count();

		for name in &members {
			self.record_exemption(name, reason, Some(&site));
		}

		if newly_exempt >= WIDE_EXEMPTION_THRESHOLD {
			self.wide_exemptions.push(WideExemption {
				count: newly_exempt,
				site,
			});
		}
	}

	/// The names of a type's declared members, skipping compiler-synthesized ones.
	///
	/// `get_type_at_location` can hand back a lazily-created object type whose members have not been
	/// resolved, or a type parameter, in which case `get_properties_of_type` reports none — which
	/// would read as "this value has no named members" and exempt nothing. Going through the symbol
	/// and its apparent type first is what makes the difference between a real answer and a
	/// silently empty one.
	fn named_members_of(&self, node: P<Node>, checker: &mut TypeChecker<'_>) -> Vec<String> {
		let mut candidates = Vec::new();
		if let Some(symbol) = checker.get_symbol_at_location(node) {
			if let Some(resolved) = checker.get_type_of_symbol_at_location(symbol, Some(node)) {
				candidates.push(checker.get_apparent_type(resolved));
			}
		}

		candidates.push(checker.get_type_at_location(node));

		for target in candidates {
			let names: Vec<String> = checker
				.get_properties_of_type(target)
				.iter()
				/*
				 * Skip only `Prototype`: it is the synthesized `prototype` member of a function or
				 * class type, not something a caller writes as `a.prototype`.
				 *
				 * `Transient` must *not* be skipped. The checker marks a symbol transient when it was
				 * synthesized rather than declared in source, and that is exactly what every member of
				 * an object literal is: `defineActions({ jump: bool() })` reports
				 * `jump: Property | Transient`. Filtering it out made every dynamic access resolve to
				 * "no members", which is how `jump` stayed a candidate while `isBoolAction("jump")`
				 * still spelled it as a literal.
				 */
				.filter(|symbol| !symbol.flags().intersects(SymbolFlags::Prototype))
				.map(|symbol| symbol.name().to_owned())
				.collect();
			if !names.is_empty() {
				return names;
			}
		}

		Vec::new()
	}

	/// Exempts the members of the object literal that contains a computed member name.
	///
	/// `{ ...draft, profiles: { ...draft.profiles, [activeProfile]: x } }` writes a member whose
	/// name is only known at runtime, so the literal keeps that spelling and every other member it
	/// declares has to as well. The literal's own contextual type is what says which those are.
	fn exempt_containing_members(
		&mut self,
		node: P<Node>,
		checker: &mut TypeChecker<'_>,
		reason: ExemptionReason,
		site: String,
	) {
		let mut current = node.parent();
		while let Some(ancestor) = current {
			if tsast::is_object_literal_expression(ancestor) {
				/*
				 * The contextual type is the literal's expected shape, which is exactly the set of
				 * names the runtime key could land on.
				 */
				let literal_type = checker.get_type_at_location(ancestor);
				for &symbol in checker.get_properties_of_type(literal_type) {
					if symbol
						.flags()
						.intersects(SymbolFlags::Transient | SymbolFlags::Prototype)
					{
						continue;
					}

					self.record_exemption(symbol.name(), reason, Some(&site));
				}

				return;
			}

			current = ancestor.parent();
		}
	}
}

/// Walks one file, recording candidates and exemptions.
fn walk(analysis: &mut MangleAnalysis, checker: &mut TypeChecker<'_>, node: P<Node>, file_name: &str) {
	if node.kind() == Kind::Identifier {
		return;
	}

	record(analysis, checker, node, file_name);

	/*
	 * Collect the children first: `for_each_child`'s callback returns `bool` to stop the walk,
	 * and it cannot recurse while holding the borrow.
	 */
	let mut children = Vec::new();
	node.for_each_child(&mut |child| {
		children.push(child);
		false
	});
	for child in children {
		walk(analysis, checker, child, file_name);
	}
}

fn record(analysis: &mut MangleAnalysis, checker: &mut TypeChecker<'_>, node: P<Node>, file_name: &str) {
	let site = || format!("{file_name}:{}", offset_of(node));

	// `a.b` — a static access this pass must be able to rewrite.
	if tsast::is_property_access_expression(node) {
		let access = node.as_property_access_expression();
		let name = access.name.text();

		/*
		 * A member of a foreign declaration is exempt. This is what keeps `Part.Position`,
		 * `Humanoid.Health` and every prebuilt package's surface intact; the symbol points at the
		 * declaration, and the declaration's file says whether we own it.
		 */
		if checker.get_symbol_at_location(access.name).is_none() {
			/*
			 * No symbol means the checker could not resolve this member's declaration, so there is
			 * no evidence the code owns it. `_capability.configFingerprint` on a prebuilt package
			 * lands here — the package's type is a bare `Object`, so nothing resolves. Treating it
			 * as ours renamed a foreign member, and every other caller of that package read nil.
			 */
			analysis.record_exemption(name, ExemptionReason::Unresolved, Some(&site()));
			return;
		}

		if is_foreign_declaration(access.name, checker) {
			analysis
				.exempt
				.entry(name.to_owned())
				.or_insert(ExemptionReason::ForeignDeclaration);
			return;
		}

		/*
		 * `PartyMessage.AcceptInvite` reads a *value* out of an enum object, not a key out of data.
		 * A `const enum` member folds to a numeric literal at emit, so the emitted code never
		 * contains the name and there is nothing to rename; renaming the declaration would only
		 * put a name in the registry that no site ever rewrites.
		 */
		if is_enum_member(access.name, checker) {
			analysis
				.exempt
				.entry(name.to_owned())
				.or_insert(ExemptionReason::EnumMember);
			return;
		}

		analysis.record_site(name, site());
		return;
	}

	// `a[b]` — a string-literal key is `a.b` to the type checker, but not to the emitter.
	if tsast::is_element_access_expression(node) {
		let element = node.as_element_access_expression();
		let key = element.argument_expression;
		if let Some(literal) = string_literal_text(key) {
			/*
			 * `a["name"]` is the same member as `a.name`, but the emitter writes the index
			 * expression through untouched: only `a.name` goes through the rewrite. Renaming the
			 * name while this site keeps `"name"` would make it look up a key that no longer
			 * exists, so the name is exempt instead of a candidate.
			 *
			 * This is why `record_site` cannot simply take every spelling it sees. The pass is
			 * allowed to rename a property only when every access to it is one it can rewrite.
			 */
			analysis.record_exemption(&literal, ExemptionReason::StringIndexed, Some(&site()));
		} else if is_numeric_key(key, checker) {
			/*
			 * Numbers and strings are different key types in Luau, so `a[0]` and `a[index]` can
			 * never land on a mangled name. Array indexing is everywhere here; treating it as
			 * dynamic would disable mangling outright.
			 */
		} else if let Some(keys) = finite_string_keys(checker, key) {
			/*
			 * The key is a statically known union of strings, but the emitter still writes
			 * `obj[platform]` verbatim: only `obj.name` goes through the rewrite, and the index is
			 * whatever string the variable holds at runtime. Recording these as rewritable would
			 * rename `a` while the loop still looks up `"a"`, which reads nil. Exempt the reachable
			 * names instead, exactly as for a fully dynamic key.
			 */
			for name in keys {
				analysis.record_exemption(&name, ExemptionReason::DynamicAccess, Some(&site()));
			}
		} else {
			/*
			 * The key is not statically known, so this access can land on any member of the value.
			 * Exempt those members rather than the whole compilation: mangling `profiles` while some
			 * `options[key]` still looks up `"profiles"` would read nil, but names outside this
			 * value's surface are unaffected.
			 *
			 * The spec's "fail closed" wording predates knowing the real codebase, where a single
			 * `Record`-shaped assertion would otherwise disable the entire pass. Exempting is the
			 * safe direction: a wrong exemption only leaves a name readable, while a wrong rename
			 * breaks the game.
			 */
			analysis.exempt_members_of(element.expression, checker, ExemptionReason::DynamicAccess, site());
		}
		return;
	}

	/*
	 * `const { assembly } = value` reads a member. The emitter rewrites that read through
	 * `object_accessor`, so the name is a candidate exactly like `value.assembly`; recording it is
	 * what puts it in the registry at all.
	 *
	 * The member is `propertyName ?? name`, which is the emitter's own rule: `let name_or_prop =
	 * prop.unwrap_or(name)` (`expressions/bindingobject.rs:47`). Shorthand `{ assembly }` reads the
	 * member of that name, and `{ assembly: local }` reads `assembly` while binding `local`.
	 *
	 * An **array** element is different: `const [, h] = hash.split(...)` binds a position, so its
	 * `name()` is a fresh local and no member is read. Taking the fallback there put a
	 * one-character local into the registry as a property, where it collided with darklua's
	 * minified locals and made the sentinel report a leak that never happened (`h` → `ow515p`,
	 * #847). So the pattern's kind decides, not the element's shape.
	 */
	if tsast::is_binding_element(node) {
		let element = node.as_binding_element();
		let in_object_pattern = node
			.parent()
			.is_some_and(|parent| tsast::is_object_binding_pattern(parent));
		if in_object_pattern
			&& let Some(name_node) = element.property_name().or_else(|| element.name())
			&& name_node.kind() == Kind::Identifier
		{
			analysis.record_site(name_node.text(), site());
		}

		return;
	}

	// `{ a: 1 }`, `{ a }`, `interface I { a: number }`, `class C { a = 1 }`.
	if tsast::is_property_assignment(node)
		|| tsast::is_shorthand_property_assignment(node)
		|| tsast::is_property_declaration(node)
		|| tsast::is_property_signature_declaration(node)
	{
		let Some(name_node) = node.name() else {
			return;
		};

		if tsast::is_computed_property_name(name_node) {
			/*
			 * `[PlayerOptionsMessage.Load]` declares a member under a key that folds to a constant,
			 * and `[CarMountName.Antenna]` under a string constant. Those are fixed values the
			 * emitter folds in place, so they rename with the object they sit in and need no
			 * exemption.
			 *
			 * A key that does *not* fold (`[activeProfile]`) is an object literal whose member name
			 * is only known at runtime. The write keeps its original spelling, so every member the
			 * enclosing type declares has to keep that spelling too. Blocking the compilation here
			 * would be far too broad: a spread-and-replace of one field in one model would disable
			 * mangling for the whole game.
			 */
			let constant = name_node
				.expression()
				.and_then(|expression| checker.get_constant_value(expression));
			let constant = matches!(
				constant,
				Some(LiteralValue::Number(_) | LiteralValue::String(_) | LiteralValue::Boolean(_))
			);
			if !constant {
				analysis.exempt_containing_members(node, checker, ExemptionReason::DynamicAccess, site());
			}

			return;
		}

		/*
		 * `{ 0: "a" }` is an array element, not a property: a numeric key is a different key type
		 * in Luau, so renaming it would be meaningless and recording it would put junk names like
		 * `0` in the registry.
		 */
		if is_numeric_literal(name_node) {
			return;
		}

		/*
		 * A quoted key (`{ "jump": ... }`) is spellable more than one way, and `transform_property_name`
		 * renames only bare identifiers. Exempt it so the unrenamed quoted form cannot end up read
		 * by renamed member access.
		 */
		if name_node.kind() == Kind::StringLiteral {
			if let Some(literal) = string_literal_text(name_node) {
				analysis.record_exemption(&literal, ExemptionReason::StringIndexed, Some(&site()));
			}

			return;
		}

		/*
		 * An enum member is a *value*, not a key. A `const enum` member folds to a literal at
		 * every use, so no emitted code looks it up by name; a plain `enum` emits a table keyed by
		 * the original spelling in the module that declares it, and the same table is what
		 * consumers index. Renaming it would desynchronise `PartyMessage.AcceptInvite` from the
		 * table that defines it.
		 */
		if is_enum_member(name_node, checker) {
			return;
		}

		/*
		 * A member of a foreign declaration is exempt, whether it is read or *written*. The
		 * `.name` branch above already says why for reads; the write side is the same rule and
		 * was missing it. `fakeContext()` in a spec builds `{ getData: () => "test" }` and asserts
		 * the literal satisfies `CommandContext`, whose `getData` is declared in
		 * `@rbxts/centurion`'s `.d.ts`. Renaming the literal key left the field the prebuilt Luau
		 * calls as `context:getData()` missing, so the guard threw `attempt to call missing method
		 * 'getData' of table` at runtime.
		 *
		 * A declared member keeps the spelling its declaration has, so the declaration's file is
		 * what decides: ours may be renamed, a package's may not.
		 */
		/*
		 * An `@persisted` marker outlives the release boundary, so it is checked first: a name
		 * that is both visible outside the program and already written into storage is the stronger
		 * constraint, and reporting it as `public marker` would hide the migration obligation.
		 */
		if has_persisted_marker(node) || containing_interface_has_tag(node, "persisted") {
			analysis
				.exempt
				.entry(name_node.text().to_owned())
				.or_insert(ExemptionReason::Persisted);

			return;
		}

		/*
		 * An `@public` marker on the declaration keeps the name's spelling.
		 *
		 * Spec §1's one authoring escape hatch: a member whose name is part of a seam that leaves
		 * this program — a key another tool reads, a field a dashboard queries, a shape a support
		 * engineer types into a console. The analysis cannot derive those, so the author says so,
		 * and the marker is greppable, which is the point: it is a decision someone can review.
		 *
		 * Checked before the foreign-declaration branch because a marker on *our* interface is the
		 * only case that can apply — a foreign declaration already wins on its own rule, and it is
		 * the stronger reason.
		 */
		if has_public_marker(node) || containing_interface_is_public(node) {
			analysis
				.exempt
				.entry(name_node.text().to_owned())
				.or_insert(ExemptionReason::PublicMarker);

			return;
		}

		if tsast::is_property_assignment(node) && is_foreign_declaration(name_node, checker) {
			analysis
				.exempt
				.entry(name_node.text().to_owned())
				.or_insert(ExemptionReason::ForeignDeclaration);

			return;
		}

		analysis.record_site(name_node.text(), site());
	}
}

/// Whether `name_node` resolves to a member declared in a file this build does not compile.
///
/// Shared by the read and write paths: a name whose declaration is foreign must keep its spelling
/// no matter which side of the assignment it appears on.
///
/// The key's own symbol is not always the interesting one. In `{ getData: f } as unknown as Context`
/// the object literal's contextual type is `unknown`, so `getData` resolves to the local literal key
/// and its declaration is *ours*. What decides the spelling is the type the literal is asserted to,
/// because that is the interface the rest of the program — and any prebuilt package — reads the
/// value through. So the asserted-to type's property is consulted as well.
fn is_foreign_declaration(name_node: P<Node>, checker: &mut TypeChecker<'_>) -> bool {
	if let Some(symbol) = checker.get_symbol_at_location(name_node)
		&& declares_in_foreign_file(symbol)
	{
		return true;
	}

	let name = name_node.text().to_owned();
	let mut current = name_node.parent();
	while let Some(ancestor) = current {
		/*
		 * Walk out to an expression that carries a type: `x as T` or an assertion. The literal is
		 * the `x`, so the assertion is found by continuing upward from the key.
		 */
		if tsast::is_as_expression(ancestor) || tsast::is_assertion_expression(ancestor) {
			let target = checker.get_type_at_location(ancestor);
			if checker
				.get_property_of_type(target, &name)
				.is_some_and(declares_in_foreign_file)
			{
				return true;
			}
		}

		current = ancestor.parent();
	}

	false
}

/// Whether `symbol` is declared in a file this build does not compile.
fn declares_in_foreign_file(symbol: P<Symbol>) -> bool {
	symbol.declarations().iter().any(|&declaration| {
		tsast::get_source_file_of_node(declaration)
			.is_some_and(|file| file.is_declaration_file() || is_foreign_path(&file.file_name()))
	})
}

/// Whether a property name belongs to an `enum` declaration.
///
/// The checker reports an enum member as a property of the enum *type*, whose declaration carries
/// the `Enum` symbol flag. Walking up from the name node to the enclosing declaration is what
/// distinguishes `enum X { A }` from `interface X { A }`.
fn is_enum_member(name_node: P<Node>, checker: &mut TypeChecker<'_>) -> bool {
	let Some(symbol) = checker.get_symbol_at_location(name_node) else {
		return false;
	};

	symbol
		.declarations()
		.iter()
		.filter_map(|&declaration| {
			/*
			 * The member's declaration is the `X.A` inside the enum body; its parent is the enum
			 * declaration itself.
			 */
			tsast::get_source_file_of_node(declaration).map(|_| declaration)
		})
		.any(|declaration| {
			let mut current = declaration;
			for _ in 0..4 {
				let Some(parent) = current.parent() else {
					return false;
				};
				if tsast::is_enum_declaration(parent) {
					return true;
				}

				current = parent;
			}

			false
		})
}

/// Whether a path belongs to code this build does not compile.
pub(crate) fn is_foreign_path(file_name: &str) -> bool {
	let normalized = file_name.replace('\\', "/");
	if normalized.ends_with(".d.ts") {
		return true;
	}

	const FOREIGN_ROOTS: [&str; 5] = [
		"node_modules/",
		"packages/@lisachandra/",
		"packages/@internal/",
		"@rbxts/types",
		"@rbxts/compiler-types",
	];

	FOREIGN_ROOTS
		.iter()
		.any(|root| normalized.contains(root) || normalized.ends_with(root))
}

/// The node's source offset, for a stable site label.
fn offset_of(node: P<Node>) -> usize {
	node.pos()
		.source_offset()
		.map_or(0, |offset| usize::try_from(offset).unwrap_or(0))
}

/// The inner expression of a parenthesis or a type assertion, else `None`.
///
/// Both are transparent to a *value*: `(x as T)` is still the same object as `x` at runtime, so
/// anything reasoning about what a member access can reach has to look through them.
fn unparen(node: P<Node>) -> Option<P<Node>> {
	if tsast::is_as_expression(node)
		|| tsast::is_assertion_expression(node)
		|| node.kind() == Kind::ParenthesizedExpression
	{
		return node.expression();
	}

	None
}

/// Whether the node is a numeric literal (`0`, `1.5`).
///
/// Numbers and strings are different key types in Luau, so a numeric key can never name a
/// property and never reach a mangled one. This program indexes arrays constantly, and treating
/// those as dynamic would disable mangling entirely.
fn is_numeric_literal(node: P<Node>) -> bool {
	node.kind() == Kind::NumericLiteral
}

/// Whether the key expression's *type* is numeric, so the Luau index is an array slot.
///
/// Covers the `$range` counter and every other `number`-typed key, not just a numeric literal. An
/// index whose type is `number` is an array position; it can never name a property.
pub(crate) fn is_numeric_key(node: P<Node>, checker: &mut TypeChecker<'_>) -> bool {
	if is_numeric_literal(node) {
		return true;
	}

	checker
		.get_type_at_location(node)
		.flags()
		.intersects(TypeFlags::Number | TypeFlags::NumberLiteral)
}

/// The keys an index expression can actually reach, when that set is finite and all strings.
///
/// `obj["a" | "b"]` — a variable annotated as a string-literal union, which is how a `as const`
/// array loop is typed. Anything wider (a `string`, an index signature, an unresolved type) yields
/// `None`, and the caller fails closed.
pub(crate) fn finite_string_keys(checker: &mut TypeChecker<'_>, node: P<Node>) -> Option<Vec<String>> {
	let checked = checker.get_type_at_location(node);
	let types = if checked.is_union() {
		checked.types()
	} else {
		&[checked][..]
	};

	let mut keys = Vec::with_capacity(types.len());
	for &member in types {
		if !member.is_string_literal() {
			return None;
		}

		match member.as_literal_type().value() {
			Some(LiteralValue::String(text)) => keys.push(text.to_owned()),
			_ => return None,
		}
	}

	Some(keys)
}

/// `"text"` as its contents, else `None`.
///
/// The literal's text is returned *with* its delimiters by some node kinds and without them by
/// others, so both conventions are accepted: a leading/trailing pair of `"`, `'` or backticks is
/// stripped when present, and the raw text is used when it is not. A non-string literal yields
/// `None` rather than a bogus name.
pub(crate) fn string_literal_text(node: P<Node>) -> Option<String> {
	if !tsast::is_string_literal(node) && !tsast::is_no_substitution_template_literal(node) {
		return None;
	}

	let text = node.text().to_string();
	for quote in ['"', '\'', '`'] {
		if let Some(inner) = text.strip_prefix(quote).and_then(|inner| inner.strip_suffix(quote)) {
			return Some(inner.to_owned());
		}
	}

	Some(text)
}

/// Collects member names from a declaration file.
///
/// Every member kind, not just properties. `IsFinished: boolean` and
/// `GetCurrentPage(this: Pages): Array<T>` are both members of the engine's `Pages` class, but only
/// the first is a *property* signature; the second is a *method* signature. Collecting only the
/// property forms left every engine method name a candidate, and `pages.GetCurrentPage()` in
/// `src/server/security/banAuthority.ts` was rewritten to `pages.sxg0at()` — a call the engine does
/// not answer. The suite stayed green because the spec's mock is mangled in lockstep with the
/// source, so only production would have failed.
///
/// Descends *through* a member rather than stopping at it. A generated instance tree nests one level
/// per child — `MatchHud: Folder & { BoostGauge: Frame & { BoostInner: ... } }` — so returning at the
/// outermost member collected `MatchHud` and `BoostGauge` while leaving every deeper name a
/// candidate. Those deeper names are Roblox Instance names, and `ReactTemplate.fromInstance`
/// resolves them by `child.Name` at runtime: renaming `BoostInner` in `templateChildren` orphaned
/// the child and broke every template-backed component.
pub(crate) fn collect_declared_property_names(source_file: P<tsast::SourceFile>, out: &mut Vec<String>) {
	fn is_member_declaration(node: P<Node>) -> bool {
		tsast::is_property_declaration(node)
			|| tsast::is_property_signature_declaration(node)
			|| tsast::is_method_declaration(node)
			|| tsast::is_method_signature_declaration(node)
			|| tsast::is_get_accessor_declaration(node)
			|| tsast::is_set_accessor_declaration(node)
	}

	fn descend(node: P<Node>, out: &mut Vec<String>) {
		if node.kind() == Kind::Identifier {
			return;
		}

		if is_member_declaration(node) {
			if let Some(name) = node.name() {
				// A computed name has no fixed spelling, and `Text` panics on it; it declares
				// nothing a rename could keep working, so there is nothing to exempt.
				if !tsast::is_computed_property_name(name) {
					out.push(name.text().to_owned());
				}
			}

			// Fall through: the member's own signature or type literal holds the next level.
		}

		let mut children = Vec::new();
		node.for_each_child(&mut |child| {
			children.push(child);
			false
		});
		for child in children {
			descend(child, out);
		}
	}

	descend(source_file.as_node(), out);
}

/// Exempts every property name the program also spells as a string literal.
///
/// The emitter rewrites a property name only at the syntactic sites the transform owns. Text that
/// merely *equals* a name reaches the runtime as data, and any API may turn it into a key:
/// `Constant.new():add("LAYER_HUD", 100)` builds a table member from its argument,
/// `FindFirstChild("Position")` reaches a child, `isBoolAction("jump")` indexes an actions table.
/// None of those go through a rewrite, so renaming while any of them exists desynchronises the
/// spelling.
///
/// Rather than model which callees make a key — unbounded, and wrong the day a new one is written —
/// this exempts the name whenever the program writes it as text. The cost is only the names that
/// are already visible in the output as string literals, which are the names least worth hiding.
fn exempt_string_literals(program: &'static Program, analysis: &mut MangleAnalysis) {
	fn descend(node: P<Node>, literals: &mut Vec<String>) {
		if tsast::is_string_literal(node) || tsast::is_no_substitution_template_literal(node) {
			if let Some(text) = string_literal_text(node) {
				literals.push(text);
			}

			return;
		}

		let mut children = Vec::new();
		node.for_each_child(&mut |child| {
			children.push(child);
			false
		});
		for child in children {
			descend(child, literals);
		}
	}

	for &source_file in program.source_files() {
		let file_name = source_file.file_name();
		if source_file.is_declaration_file() || is_foreign_path(&file_name) {
			continue;
		}

		let mut literals = Vec::new();
		descend(source_file.as_node(), &mut literals);
		for name in literals {
			analysis.exempt.entry(name).or_insert(ExemptionReason::StringLiteral);
		}
	}
}

/// Exempts the members of every type the program hands to a **Flamework macro**.
///
/// [`exempt_string_literals`] catches the script-supplied names: `isBoolAction("jump")`,
/// `FindFirstChild("Position")`. It cannot catch the *generated* ones. A macro reflects over its
/// type argument and emits the member names as a data table, and that table exists in the emitted
/// output without ever appearing in the program this pass reads:
///
/// - `createDataStoreValidator<PlayerDocument>()` (`@lisachandra/platform`) emits a schema literal
///   at the top of the consuming module, naming every field of `PlayerDocument`.
/// - `registry.register<TComponent, TPayload>()` (`@lisachandra/matter`) emits a `componentGuard`
///   and `serializerMetadata`, naming every field of both types.
/// - `MessageEmitter.create<T>()` (`@rbxts/tether`) emits `serializerMetadata`, naming every field
///   of `T` and its nested shapes, which is what drives wire encoding.
///
/// Rewriting the accesses while the baked table keeps the original spelling desynchronises the two:
/// the serializer looks up a key the payload no longer has, reads nil for a field the schema called
/// required, and throws from inside a package that this build never touches.
///
/// # Why the tag, and not the declaration site
///
/// The rule used to exempt a type argument to *any* foreign callable, on the reasoning that a macro
/// is a function in a prebuilt package. That is true but not the converse: most foreign callables
/// are ordinary functions whose type arguments are erased, and exempting their arguments was pure
/// over-approximation. `component<T>()` (`@rbxts/matter`) is the case that forced the issue — it
/// expands to `component("Name")` and reads no type at all, so everything reached through
/// `component<Components["Car"]>()` stayed readable for nothing (#844). 47 of 1434 registry names
/// were held back that way, 20 of them inside the set #837 audited.
///
/// What actually distinguishes an expander is the `@metadata macro` JSDoc tag, which Flamework
/// itself reads ([`rotor_flamework`]'s `read_macro_metadata`) and which survives into the emitted
/// `.d.ts` of every package in the tree. `component<T>()` has no tag precisely because it bakes
/// nothing. Keying on the tag is not a list of names that goes stale, and it stays on the safe side
/// of the asymmetry the rest of this pass is built around:
///
/// - A macro that forgot the tag loses only its own exemption, and the registry gate (#838) plus
///   the payload-field-key audit in `mangleAllowlist.mjs` catch the desync at build time, not at
///   runtime.
/// - A helper method *on* a class that has a tagged macro elsewhere in its body is still exempted,
///   because the tag is read from the class declaration as well as the function (`MessageEmitter`'s
///   `create` is a static method, and `Serdes.getSchema` an instance one).
///
/// The argument's *type* is read through the checker rather than from the AST, because the shapes
/// that matter are not always bare references. `component<Components["MatchState"]>("MatchState")`
/// passes an indexed access into an ambient module declaration, which no `TypeReferenceNode` walk
/// would resolve; `get_type_at_location` answers for any type node, and the member list is then the
/// same either way.
fn exempt_foreign_type_arguments(program: &'static Program, analysis: &mut MangleAnalysis) {
	for &source_file in program.source_files() {
		let file_name = source_file.file_name();
		if source_file.is_declaration_file() || is_foreign_path(&file_name) {
			continue;
		}

		let context = Context::background();
		let handle = program.get_type_checker_for_file(&context, source_file);
		let mut checker_handle = handle;
		let mut checker = TypeChecker::new(&mut checker_handle);

		let mut nodes = Vec::new();
		collect_nodes(source_file.as_node(), &mut nodes);

		for node in nodes {
			let Some(type_arguments) = call_type_arguments(node) else {
				continue;
			};

			/*
			 * The callee has to be a Flamework macro, and `@metadata macro` is what says so.
			 * Merely being foreign is not enough: an ordinary foreign generic erases its type
			 * arguments, and exempting those was the over-approximation #844 removed.
			 */
			let Some(callee) = node.expression() else {
				continue;
			};

			if !is_macro_callable(callee, &mut checker) {
				continue;
			}
			if macro_supports_mangled_keys(callee, &mut checker) {
				continue;
			}

			for &argument in type_arguments {
				let target = checker.get_type_at_location(argument);

				exempt_members_deeply(analysis, &mut checker, target, &mut Vec::new());
			}
		}
	}
}

/// The type-argument list of a **call** expression, if it carries one.
///
/// `new` is deliberately excluded. A Flamework macro is a decorated *function* that expands to an
/// expression, so it can only ever occupy the callee position of a call; there is no construct in
/// which `new Foo<T>()` is a macro expansion. Admitting `new` cost 877 applications in this repo —
/// `new Array<T>()` (492), `new Map<K, V>()` (236), `new Set<T>()` (131) and a handful of engine
/// constructors — each of which exempted every member of `T` for no reason. `new
/// Array<BallAudioPlaybackEvent>()` alone was holding back `cue`, a plain audio field.
fn call_type_arguments(node: P<Node>) -> Option<&'static [P<Node>]> {
	if tsast::is_call_expression(node) {
		return node.as_call_expression().type_arguments().map(|list| list.nodes());
	}

	None
}

/// Whether a callee resolves to a **Flamework macro**: a foreign declaration carrying `@metadata
/// macro`.
///
/// An imported callee resolves to an *import alias*, whose own declaration is the `import` statement
/// in our file — so following the alias is what makes `createDataStoreValidator<T>()` from a package
/// report foreign at all. Without it the symbol is local and every real macro reads as ours, which
/// is the case that matters most: every macro in this repo is imported.
///
/// The tag has to come from *our* declaration because the macro's own `.d.ts` is prebuilt Luau's
/// too: `MessageEmitter.create` is a static method, so the symbol is a property of the class, and
/// the tag sits on the method declaration the class's `.d.ts` carries.
fn is_macro_callable(callee: P<Node>, checker: &mut TypeChecker<'_>) -> bool {
	let name_node = tsast::skip_downwards(callee);

	let Some(symbol) = checker.get_symbol_at_location(name_node) else {
		return false;
	};

	let symbol = if symbol.flags().intersects(SymbolFlags::Alias) {
		checker.get_aliased_symbol(symbol)
	} else {
		symbol
	};

	/*
	 * A local declaration cannot be a macro, however it is tagged: expansion replaces the call with
	 * generated code, and a function this build compiles is not replaced. Keeping the foreign check
	 * means a stray `@metadata macro` in our own source cannot silently widen the exemption.
	 */
	if !declares_in_foreign_file(symbol) {
		return false;
	}

	symbol
		.declarations()
		.iter()
		.any(|&declaration| has_macro_metadata(declaration))
}

/// Only a macro explicitly declaring the reflected-key contract may release its payload names.
/// Untagged legacy metadata remains exempt even when other macros support renamed keys.
fn macro_supports_mangled_keys(callee: P<Node>, checker: &mut TypeChecker<'_>) -> bool {
	let Some(symbol) = checker.get_symbol_at_location(tsast::skip_downwards(callee)) else {
		return false;
	};
	let symbol = if symbol.flags().intersects(SymbolFlags::Alias) {
		checker.get_aliased_symbol(symbol)
	} else {
		symbol
	};
	symbol
		.declarations()
		.iter()
		.any(|&declaration| jsdoc_flag(declaration, "metadata", "mangle-keys"))
}

/// Whether a declaration carries `@metadata macro`.
///
/// [`rotor_flamework`]'s `read_macro_metadata` parses the tag's comments as whitespace-separated
/// flags; the only flag this pass cares about is `macro`, so the whole tag is read and the flag
/// looked up rather than reproducing that parser. A class declaration is accepted as well as a
/// function, because a static macro method's symbol is declared by the method but its calling
/// convention is the class's.
fn has_macro_metadata(declaration: P<Node>) -> bool {
	jsdoc_flag(declaration, "metadata", "macro")
}

/// Whether `declaration` carries a bare `/** @<name> */` tag.
///
/// The tag has no comment text, so it is matched by name rather than by parsing flags: `@public`
/// and `@persisted` are the whole tag, unlike `@metadata macro` where the flag lives in the
/// comment body.
pub(crate) fn has_bare_tag(declaration: P<Node>, tag_name: &str) -> bool {
	for jsdoc in declaration.jsdoc(None) {
		if jsdoc_tags(*jsdoc).iter().any(|tag| tag.tag_name().text() == tag_name) {
			return true;
		}
	}

	false
}

/// Whether `declaration` carries `/** @public */`.
fn has_public_marker(declaration: P<Node>) -> bool {
	has_bare_tag(declaration, "public")
}

/// Whether `declaration` carries `/** @persisted */`.
///
/// The vocabulary the limits doc's "values that cross a build boundary" section names: a name
/// written into a DataStore document, a saved loadout, a migration ledger — anything a past release
/// already wrote under its own spelling. Renaming it is a migration, not a rename, so the author
/// says so and the marker keeps it greppable (#850).
fn has_persisted_marker(declaration: P<Node>) -> bool {
	has_bare_tag(declaration, "persisted")
}

/// Whether `declaration` carries `/** @anchored */`.
///
/// A name that crosses a *concurrent* release boundary rather than a past one: written to
/// `MemoryStoreService` and read by another server, or carried in `TeleportData` and read in
/// another place. Servers in a rolling deploy run different releases, so a name whose replacement
/// rotates with `hash(releaseVersion)` stops matching between the writer and the reader (#854).
///
/// Unlike `@persisted`, the name is still mangled. The marker is what tells the registry to derive
/// that mangled spelling from a fixed input instead of the release seed, so it stays opaque but
/// stops moving.
fn has_anchored_marker(declaration: P<Node>) -> bool {
	has_bare_tag(declaration, "anchored")
}

/// Whether the nearest enclosing interface declaration carries a bare `@<tag_name>` tag.
///
/// Spec §1 allows the `@public` marker "on the declaration, or an `@public` tag in the containing
/// interface", so that a whole payload shape can be declared as leaving the program without
/// repeating the marker on every member. `@persisted` follows the same shape for the same reason:
/// a document type is one decision, not one per field.
fn containing_interface_has_tag(node: P<Node>, tag_name: &str) -> bool {
	let mut current = node.parent();
	while let Some(ancestor) = current {
		if tsast::is_interface_declaration(ancestor) {
			return has_bare_tag(ancestor, tag_name);
		}

		current = ancestor.parent();
	}

	false
}

/// Whether the nearest enclosing interface declaration carries `/** @public */`.
fn containing_interface_is_public(node: P<Node>) -> bool {
	containing_interface_has_tag(node, "public")
}

/// Whether `declaration` has a `@<tag_name>` JSDoc tag carrying `flag` in its comment body.
pub(crate) fn jsdoc_flag(declaration: P<Node>, tag_name: &str, flag: &str) -> bool {
	for jsdoc in declaration.jsdoc(None) {
		for tag in jsdoc_tags(*jsdoc) {
			if tag.tag_name().text() != tag_name {
				continue;
			}

			for comment in tag.comments() {
				let text = rotor_tsrs::scanner::get_text_of_node(*comment);
				if text
					.split_whitespace()
					.any(|field| field.trim_matches(|c| matches!(c, '{' | '}' | '@' | '*' | '/' | ',')) == flag)
				{
					return true;
				}
			}
		}
	}

	false
}

/// A `JSDoc` node's tags, empty when it has none.
fn jsdoc_tags(jsdoc: P<Node>) -> &'static [P<Node>] {
	jsdoc.as_jsdoc().tags.map_or(&[], |tags| tags.nodes())
}

/// Every node under `node`, `node` included.
fn collect_nodes(node: P<Node>, out: &mut Vec<P<Node>>) {
	out.push(node);

	let mut children = Vec::new();
	node.for_each_child(&mut |child| {
		children.push(child);
		false
	});
	for child in children {
		collect_nodes(child, out);
	}
}

/// Exempts a type's members and, recursively, the members of every type they lead to.
///
/// A macro bakes the *whole* shape, not one level of it. `serializerMetadata` for
/// `PublicProgressionProjection` spells `history`, then `entries` under it, then `arenaId`,
/// `completedAtMs` and the rest under that — so exempting only the top-level fields leaves
/// `xpForNextLevel` inside `PublicLevelProgress` renamed while the metadata still reads it. The
/// walk has to follow the same nesting the emitted table has.
///
/// A member's type carries its own arguments, and those have to be entered as well.
/// `quests: ReadonlyArray<PublicQuestEntry>` bakes every field of `PublicQuestEntry` into the
/// metadata, but the argument lives on `Array`'s type, not on a member of `PublicQuestEntry` — so
/// following only the *members* of a member's type misses it entirely. `cadence`, `granted` and
/// `targetValue` reached the exemption for a while only by accident, through an unrelated
/// `new Array<PublicQuestEntry>()` elsewhere in the program; the moment that constructor stopped
/// being treated as a macro call, they became candidates while the metadata still spelled them.
///
/// `visited` breaks cycles (`TreeNode { children: TreeNode[] }`) and also keeps shared types from
/// being walked once per reference. Only our own declarations are descended into: a foreign type's
/// members are exempt already, from the declaration-file scan.
fn exempt_members_deeply(
	analysis: &mut MangleAnalysis,
	checker: &mut TypeChecker<'_>,
	target: P<Type>,
	visited: &mut Vec<String>,
) {
	let key = format!("{target:?}");
	if visited.contains(&key) {
		return;
	}

	visited.push(key);

	/*
	 * A union carries its members on the union type, not as properties of it. `get_properties_of_type`
	 * on a union answers only the members *common* to every arm, so a field that exists in one arm —
	 * `PartyQueuePartyReturn`'s `party` arm holds `memberUserIds`, `queuedEntryId` and the rest —
	 * is invisible to the loop below and stayed a candidate while `serializerMetadata` spelled it.
	 * Entering each arm is what makes the walk cover the shape the metadata actually bakes.
	 */
	if target.flags().intersects(TypeFlags::UnionOrIntersection) {
		for &member in target.types() {
			let member = checker.get_apparent_type(member);
			exempt_members_deeply(analysis, checker, member, visited);
		}

		return;
	}

	/*
	 * The type's own arguments, before its members: `Array<Entry>` has no `Entry` member to follow.
	 *
	 * Guarded by the object flag because the checker's `get_type_arguments` unwraps a type reference
	 * and panics on anything else — and a member's type is very often not one (`Array<T>` is a
	 * reference, but the `T` reached above is an interface, and a primitive has no arguments at all).
	 */
	if target.flags().intersects(TypeFlags::ObjectFlagsType) && target.object_flags().intersects(ObjectFlags::Reference)
	{
		for &argument in checker.get_type_arguments(target) {
			let argument = checker.get_apparent_type(argument);
			exempt_members_deeply(analysis, checker, argument, visited);
		}
	}

	for &symbol in checker.get_properties_of_type(target) {
		if symbol.flags().intersects(SymbolFlags::Prototype) {
			continue;
		}

		analysis
			.exempt
			.entry(symbol.name().to_owned())
			.or_insert(ExemptionReason::MacroTypeArgument);

		if declares_in_foreign_file(symbol) {
			continue;
		}

		let nested = checker.get_type_of_symbol_at_location(symbol, None);
		if let Some(nested) = nested {
			let nested = checker.get_apparent_type(nested);
			exempt_members_deeply(analysis, checker, nested, visited);
		}
	}
}

/// Exempts every identifier segment of a dotted path the program writes as a string.
///
/// `"authority.metaless.nativeAnnouncer"` names members through a table walk, but a rename makes it
/// read `xj46on` where the code still spells `metaless`: `barrelLeafKeys` in `serverRole.spec`
/// builds that path from the *runtime* keys and compares it to the literal, so the test reports
/// failure for a rename that is otherwise consistent. The same shape appears wherever a dotted path
/// is logged, keyed in a config table, or matched against a produced key.
///
/// Splitting on `.` is the narrow rule that covers it: only identifiers are considered, so a
/// dotted hostname or a version string contributes nothing, and the cost is small — in this
/// codebase it holds back four names that were not already exempt (`testLayout`, `rows`, `fake`,
/// `request`), all of which the output spells literally anyway.
fn exempt_dotted_path_segments(program: &'static Program, analysis: &mut MangleAnalysis) {
	fn descend(node: P<Node>, literals: &mut Vec<String>) {
		if tsast::is_string_literal(node) || tsast::is_no_substitution_template_literal(node) {
			if let Some(text) = string_literal_text(node) {
				literals.push(text);
			}

			return;
		}

		let mut children = Vec::new();
		node.for_each_child(&mut |child| {
			children.push(child);
			false
		});
		for child in children {
			descend(child, literals);
		}
	}

	for &source_file in program.source_files() {
		let file_name = source_file.file_name();
		if source_file.is_declaration_file() || is_foreign_path(&file_name) {
			continue;
		}

		let mut literals = Vec::new();
		descend(source_file.as_node(), &mut literals);
		for literal in literals {
			if !literal.contains('.') {
				continue;
			}

			for segment in literal.split('.') {
				if rotor_luau::is_valid_identifier(segment) {
					analysis
						.exempt
						.entry(segment.to_owned())
						.or_insert(ExemptionReason::StringLiteral);
				}
			}
		}
	}
}

/// Records the declarations that crossed a concurrent release boundary, so the registry can derive
/// their replacement from a fixed input (#854).
///
/// The walk has to be whole-program and declaration-only, for the same reason
/// [`exempt_exported_names`] is: the marker lives on the *declaration*, and the sites that read the
/// value are ordinary property accesses whose spelling says nothing about where the value travels.
/// A field of a record written to `MemoryStoreService` is read as `record.leaseOwner` from a dozen
/// places, none of which knows that another server wrote it.
///
/// A marked interface anchors its members, matching `@public` and `@persisted`: the decision is
/// about a shape — one record, one payload — not one field at a time, and repeating the marker on
/// every member of a stored record is a place to forget it.
fn collect_anchored_names(program: &'static Program, analysis: &mut MangleAnalysis) {
	fn descend(node: P<Node>, out: &mut Vec<String>, node_anchored: bool) {
		/*
		 * An interface's marker applies to its members, so it is carried down rather than compared
		 * at each member. `node_anchored` starts false at the file and is set by the declaration
		 * that introduces the shape; a nested interface with its own (absent) marker does not
		 * clear it, because the enclosing shape is still the one that crosses the boundary.
		 */
		let anchored = node_anchored || has_anchored_marker(node);

		if anchored
			&& (tsast::is_property_signature_declaration(node) || tsast::is_property_declaration(node))
			&& let Some(name_node) = node.name()
			&& name_node.kind() == Kind::Identifier
		{
			out.push(name_node.text().to_owned());
		}

		let mut children = Vec::new();
		node.for_each_child(&mut |child| {
			children.push(child);
			false
		});
		for child in children {
			descend(child, out, anchored);
		}
	}

	for &source_file in program.source_files() {
		if source_file.is_declaration_file() || is_foreign_path(source_file.file_name()) {
			continue;
		}

		let mut names = Vec::new();
		descend(source_file.as_node(), &mut names, false);
		analysis.anchored.extend(names);
	}
}

/// Exempts the names a *foreign* module exports.
///
/// A package's export table is written by that package's own build, from the original spelling,
/// while a consumer's `pkg.member` *is* rewritten. Renaming here would make the table declare one
/// key and the caller ask for another, so the read comes back nil. The name is spelled the same
/// on both sides, which is why it cannot be told apart from a local export by the name alone —
/// the file it comes from is the only thing that decides.
///
/// Our own exports are *not* exempt (#848): `get_export_pair` mangles the key and the named-import
/// read applies the same rename, so both sides move together. `export default` keeps its literal
/// spelling at that site, since `default` is syntax rather than a symbol.
/// Every name a file exports, for the foreign half of the export rule.
pub(crate) fn collect_foreign_export_names(source_file: P<tsast::SourceFile>, out: &mut Vec<String>) {
	collect_export_names(source_file.as_node(), out);
}

fn collect_export_names(node: P<Node>, out: &mut Vec<String>) {
	/*
	 * `export { a as b }` exports under `b`, and `export * from "./m"` exports whatever that
	 * module exports — which its own visit already covers.
	 */
	if tsast::is_export_specifier(node) {
		if let Some(name) = node.name() {
			out.push(name.text().to_owned());
		}

		return;
	}

	if tsast::is_export_assignment(node) {
		if let Some(expression) = node.expression()
			&& expression.kind() == Kind::Identifier
		{
			out.push(expression.text().to_owned());
		}

		return;
	}

	/*
	 * `export const x = ..` puts the modifier on the *statement* and the name on a nested
	 * `VariableDeclaration`, so `node.name()` is empty here. The declarations are read
	 * explicitly for that reason.
	 *
	 * A destructured declaration (`export const { readSecurityStates } = projector`) has no
	 * single name: the export table keys off the *binding*, not the member it reads, so the
	 * binding names are what have to keep their spelling.
	 */
	if tsast::has_syntactic_modifier(node, ModifierFlags::Export) {
		if tsast::is_variable_statement(node) {
			let declaration_list = node.as_variable_statement().declaration_list;
			for &declaration in declaration_list.as_variable_declaration_list().declarations.nodes() {
				match declaration.name() {
					Some(name) if name.kind() == Kind::Identifier => {
						out.push(name.text().to_owned());
					}
					Some(pattern) => collect_binding_names(pattern, out),
					None => (),
				}
			}
		} else if let Some(name) = node.name()
			&& !tsast::is_computed_property_name(name)
		{
			out.push(name.text().to_owned());
		}
	}

	let mut children = Vec::new();
	node.for_each_child(&mut |child| {
		children.push(child);
		false
	});
	for child in children {
		collect_export_names(child, out);
	}
}

fn exempt_exported_names(program: &'static Program, analysis: &mut MangleAnalysis) {
	for &source_file in program.source_files() {
		/*
		 * Only foreign exports are exempt. One of ours is renamed at both ends — the table key by
		 * `get_export_pair`, the consumer read by the named-import transform — so exempting it
		 * would be the one thing keeping the name readable (#848).
		 */
		if !is_foreign_path(source_file.file_name()) {
			continue;
		}

		let mut names = Vec::new();
		collect_export_names(source_file.as_node(), &mut names);
		for name in names {
			analysis
				.exempt
				.entry(name)
				.or_insert(ExemptionReason::ForeignDeclaration);
		}
	}
}

/// Collects the binding names inside a destructuring pattern.
///
/// `export const { readSecurityStates } = projector` exports the *binding*, so the binding's
/// spelling is the export's; the member it reads is renamed separately.
fn collect_binding_names(node: P<Node>, out: &mut Vec<String>) {
	if node.kind() == Kind::Identifier {
		out.push(node.text().to_owned());
		return;
	}

	if tsast::is_binding_element(node) {
		let element = node.as_binding_element();
		if let Some(name) = element.name() {
			collect_binding_names(name, out);
		}

		return;
	}

	/* Computed keys are not fixed spellings, so they name nothing here. */
	if tsast::is_computed_property_name(node) {
		return;
	}

	let mut children = Vec::new();
	node.for_each_child(&mut |child| {
		children.push(child);
		false
	});
	for child in children {
		collect_binding_names(child, out);
	}
}

/// How many declaration sites are recorded per name.
const MAX_DECLARATION_SITES: usize = 4;

/// How many names a single dynamic-access site must exempt before the report calls it out.
///
/// Set well above a normal key/value loop, which often touches one or two members of a type. A hit
/// on this means one `obj[key]` is holding back a substantial share of a type's surface, which is
/// worth surfacing: it reads as a design question ("is this access meant to be dynamic?") rather
/// than as a mangling failure.
const WIDE_EXEMPTION_THRESHOLD: usize = 8;

/// Compiles `program`'s analysis with the given allowlist. Convenience for callers that only hold
/// a [`Program`].
#[must_use]
pub fn analyze(program: &'static Program, allowlist: &BTreeSet<String>) -> MangleAnalysis {
	MangleAnalysis::build(program, allowlist)
}

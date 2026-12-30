//! Property renaming by boundary flow: which property names may be rewritten.
//!
//! The rule is one sentence. A name is renamed only when every value carrying it moves between
//! types this build owns; a value that crosses into or out of anything else keeps the names it
//! carries. "Anything else" is the engine, a library, `any`, `unknown`, or a key the program only
//! knows at runtime.
//!
//! [`crate::propertymangle`] answers the same question with a list of escape rules — string
//! literals, dotted paths, the engine's names, macro arguments — so a way out nobody wrote a rule
//! for renames by default and reads `nil` in the shipped build. This pass inverts the burden: it
//! lists the ways a value can stay inside and treats everything it does not recognise as a
//! boundary, so a gap costs a readable name rather than a broken read.
//!
//! The analysis is a graph over types:
//!
//! - Every place a value moves — an argument, an assignment, an annotated initializer, a return,
//!   a cast — is an edge from the value's type to the slot's type, decomposed through members,
//!   type arguments, union arms and call signatures.
//! - The places where a key's spelling matters are seeds: a key known only at runtime, `pairs`, a
//!   slot typed `unknown` or declared by the engine or a library, a value arriving from one.
//! - Seeds spread backwards along the edges, so a subtype passed through a narrower interface and
//!   then serialised still keeps the members the interface does not name. Every owned member of a
//!   reached type keeps its spelling.
//!
//! Spellings stay the unit of renaming: one token per spelling. A spelling kept anywhere is kept
//! everywhere, which is what keeps structural typing safe without tracking which declaration a
//! value came from.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use rotor_tsrs::ast::{self as tsast, ModifierFlags, SymbolFlags};
use rotor_tsrs::checker::{ContextFlags, LiteralValue, ObjectFlags, Signature, TypeChecker, TypeFlags, TypeId};
use rotor_tsrs::compiler::Program;
use rotor_tsrs::{Context, P};

use crate::prelude::*;
use crate::propertymangle::{
	collect_declared_property_names, collect_foreign_export_names, finite_string_keys, has_bare_tag, is_foreign_path,
	is_numeric_key, jsdoc_flag, string_literal_text,
};

/// Why one spelling keeps its name.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum KeepReason {
	/// Declared by a file this build does not own: the engine, a library, a `.d.ts`.
	ForeignDeclaration,
	/// Named in the caller's keep list (the engine-name backstop).
	KeepList,
	/// A member of an `enum`, whose table is keyed by its original spelling.
	EnumMember,
	/// A member access whose declaration did not resolve, so nothing says the build owns it.
	Unresolved,
	/// Written as a string where the program uses it as a key.
	StringKey,
	/// Reached through a key the program only knows at runtime.
	DynamicKey,
	/// Carried by a value that crosses into or out of code this build does not own.
	Boundary,
	/// Marked `@public`: an author stating that the name leaves the program.
	PublicMarker,
	/// Baked into a schema by a macro that does not cooperate with renaming.
	MacroTypeArgument,
	/// A field the emitter writes on its own: a class's `new`, the iterator protocol, the runtime
	/// library's members.
	CompilerName,
}

impl KeepReason {
	/// The reason's spelling in the report.
	#[must_use]
	pub const fn as_str(self) -> &'static str {
		match self {
			Self::ForeignDeclaration => "foreign declaration",
			Self::KeepList => "keep list",
			Self::EnumMember => "enum member",
			Self::Unresolved => "unresolved",
			Self::StringKey => "string key",
			Self::DynamicKey => "dynamic key",
			Self::Boundary => "boundary",
			Self::PublicMarker => "public marker",
			Self::MacroTypeArgument => "macro type argument",
			Self::CompilerName => "compiler name",
		}
	}
}

/// The first reason a spelling was kept, and where.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Kept {
	/// Why the spelling keeps its name.
	pub reason: KeepReason,
	/// `path:line:column` of the code that kept it, or the declaring file for a foreign name.
	pub site: String,
	/// For a spelling kept because its value flowed toward `site`: the move that started that
	/// path, which is usually the line to change.
	pub via: Option<String>,
}

/// What the caller tells the analysis about the build.
#[derive(Clone, Debug, Default)]
pub struct FlowOptions {
	/// Directories whose non-declaration files this build owns. Empty means every non-declaration
	/// file outside `node_modules` and the workspace package roots, which is the game-only build.
	pub owned_roots: Vec<String>,
	/// Files whose import closure decides what is renamed. Empty means every owned file that is not
	/// a spec.
	pub entries: Vec<String>,
	/// Spellings that keep their names whatever the analysis concludes.
	pub keep_names: BTreeSet<String>,
	/// Library functions that never read the keys of what they are given, as `package#name`, or
	/// `package#Interface.method` for a method. Their `unknown` slots compare by identity and their
	/// generic slots hand values back unchanged, so a value passed to one stays this build's.
	/// Listing `@rbxts/react#createElement` makes JSX on an owned component hand its attributes to
	/// that component's props.
	pub pass_through: BTreeSet<String>,
}

/// The analysis result.
#[derive(Debug, Default)]
pub struct FlowAnalysis {
	renamed: BTreeMap<String, Vec<String>>,
	kept: BTreeMap<String, Kept>,
	anchored: BTreeSet<String>,
	persisted_conflicts: BTreeMap<String, String>,
	deciding_files: Vec<String>,
	following_files: usize,
	missing_entries: Vec<String>,
	owned_files: Vec<String>,
	reserved: BTreeSet<String>,
}

impl FlowAnalysis {
	/// Spellings that may be renamed, with up to four sites that declare or read them.
	#[must_use]
	pub const fn renamed(&self) -> &BTreeMap<String, Vec<String>> {
		&self.renamed
	}

	/// Owned spellings that keep their names, with the first reason and site.
	#[must_use]
	pub const fn kept(&self) -> &BTreeMap<String, Kept> {
		&self.kept
	}

	/// Renamed spellings whose token must not rotate between releases.
	#[must_use]
	pub const fn anchored(&self) -> &BTreeSet<String> {
		&self.anchored
	}

	/// `@persisted` spellings the rule would rename, with the marker's site. Non-empty must fail the
	/// build: a saved document written under the old spelling would stop matching.
	#[must_use]
	pub const fn persisted_conflicts(&self) -> &BTreeMap<String, String> {
		&self.persisted_conflicts
	}

	/// The files whose code decided the result.
	#[must_use]
	pub fn deciding_files(&self) -> &[String] {
		&self.deciding_files
	}

	/// How many owned files followed the decision without contributing to it (specs, test helpers).
	#[must_use]
	pub const fn following_files(&self) -> usize {
		self.following_files
	}

	/// Configured entries that matched no file in the program. Non-empty must fail the build: a
	/// mistyped entry silently drops its whole import closure from the decision.
	#[must_use]
	pub fn missing_entries(&self) -> &[String] {
		&self.missing_entries
	}

	/// The program's own files, deciding and following, as the program names them.
	#[must_use]
	pub fn owned_files(&self) -> &[String] {
		&self.owned_files
	}

	/// Every spelling that keeps its name, foreign ones included: a renamed spelling's token must
	/// never equal one of these.
	#[must_use]
	pub const fn reserved(&self) -> &BTreeSet<String> {
		&self.reserved
	}
}

/// Runs the analysis over `program`.
#[must_use]
pub fn analyze_flows(program: &'static Program, options: &FlowOptions) -> FlowAnalysis {
	let context = Context::default();
	let mut handle = program.get_type_checker(&context);
	/*
	 * One checker for the whole program. Types from different checkers cannot be compared, and
	 * the graph below keys every node by its type's identity.
	 */
	let checker = TypeChecker::new(&mut handle);
	let mut flow = Flow::new(program, checker, options);
	flow.run(program, options);
	let analysis = flow.finish(options);
	drop(handle);
	analysis
}

/// How much of a type's shape a seed reaches.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Depth {
	/// Only the type's own member names: a key read at runtime, `pairs`.
	Shallow,
	/// The members, and every type they lead to: a serializer, a value the engine produced.
	Deep,
}

/// Where a declaration lives.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Location {
	/// Code this build compiles.
	Owned,
	/// The language's own library: containers, `pairs`, `print`. Values pass through unread.
	Builtin,
	/// Anything else: the engine, a package, a `.d.ts`.
	Foreign,
}

struct Flow<'c> {
	checker: TypeChecker<'c>,
	owned_roots: Vec<String>,
	root_dir: String,
	file: Option<P<SourceFile>>,
	candidates: BTreeMap<String, Vec<String>>,
	kept: BTreeMap<String, Kept>,
	anchored: BTreeSet<String>,
	persisted: BTreeMap<String, String>,
	types: HashMap<TypeId, P<Type>>,
	/// Edges keyed by target: each type that flows into it, with the index of the move's site.
	into: HashMap<TypeId, Vec<(TypeId, usize)>>,
	edge_sites: Vec<String>,
	edge_site_index: HashMap<String, usize>,
	edge_pairs: HashSet<(TypeId, TypeId, Option<Holder>)>,
	registered: HashSet<TypeId>,
	pass_through: BTreeSet<String>,
	/// Set while linking a value with a listed library function's slots, to the side it holds.
	passing: Option<Holder>,
	seeds: Vec<(P<Type>, Depth, usize)>,
	seed_info: Vec<(KeepReason, String)>,
	deciding_files: Vec<String>,
	following_files: usize,
	missing_entries: Vec<String>,
	owned_files: Vec<String>,
}

impl<'c> Flow<'c> {
	fn new(program: &'static Program, checker: TypeChecker<'c>, options: &FlowOptions) -> Self {
		let config = program.options().config_file_path.replace('\\', "/");
		let root_dir = config
			.rsplit_once('/')
			.map_or_else(String::new, |(dir, _)| format!("{dir}/"));
		Self {
			checker,
			owned_roots: options.owned_roots.iter().map(|root| normalize_root(root)).collect(),
			root_dir,
			file: None,
			candidates: BTreeMap::new(),
			kept: BTreeMap::new(),
			anchored: BTreeSet::new(),
			persisted: BTreeMap::new(),
			types: HashMap::new(),
			into: HashMap::new(),
			edge_sites: Vec::new(),
			edge_site_index: HashMap::new(),
			edge_pairs: HashSet::new(),
			registered: HashSet::new(),
			pass_through: options.pass_through.clone(),
			passing: None,
			seeds: Vec::new(),
			seed_info: Vec::new(),
			deciding_files: Vec::new(),
			following_files: 0,
			missing_entries: Vec::new(),
			owned_files: Vec::new(),
		}
	}

	fn run(&mut self, program: &'static Program, options: &FlowOptions) {
		let mut files: Vec<P<SourceFile>> = program.source_files().to_vec();
		files.sort_by(|left, right| left.file_name().cmp(right.file_name()));

		let (deciding, reached_foreign) = self.deciding_files(&files, options);

		/*
		 * Foreign names first, so a spelling a library or the engine declares reports that reason
		 * rather than whatever owned site happened to reach it.
		 */
		for &file in &files {
			let path = normalize(file.file_name());
			let global_declarations = file.is_declaration_file() && !tsast::is_external_module(file);
			if self.is_owned_file(file) || !(reached_foreign.contains(&path) || global_declarations) {
				continue;
			}

			let site = self.relative(&path);
			let mut names = Vec::new();
			collect_declared_property_names(file, &mut names);
			collect_foreign_export_names(file, &mut names);
			for name in names {
				self.keep(&name, KeepReason::ForeignDeclaration, &site);
			}
		}

		for name in &options.keep_names {
			self.keep(name, KeepReason::KeepList, "keep list");
		}

		for name in COMPILER_NAMES {
			self.keep(name, KeepReason::CompilerName, "compiler");
		}

		for &file in &files {
			if !self.is_owned_file(file) {
				continue;
			}

			let path = normalize(file.file_name());
			self.owned_files.push(file.file_name().to_owned());
			if !deciding.contains(&path) {
				self.following_files += 1;
				continue;
			}

			self.deciding_files.push(self.relative(&path));
			self.walk_file(file);
		}

		self.propagate();
	}

	fn finish(mut self, options: &FlowOptions) -> FlowAnalysis {
		let _ = options;
		let mut renamed = BTreeMap::new();
		let mut kept = BTreeMap::new();
		for (name, sites) in std::mem::take(&mut self.candidates) {
			match self.kept.get(&name) {
				Some(entry) => {
					kept.insert(name, entry.clone());
				}
				None => {
					renamed.insert(name, sites);
				}
			}
		}

		let anchored = self
			.anchored
			.iter()
			.filter(|name| renamed.contains_key(*name))
			.cloned()
			.collect();
		let persisted_conflicts = self
			.persisted
			.iter()
			.filter(|(name, _)| renamed.contains_key(*name))
			.map(|(name, site)| (name.clone(), site.clone()))
			.collect();
		let reserved = self
			.kept
			.keys()
			.filter(|name| !renamed.contains_key(*name))
			.cloned()
			.collect();

		FlowAnalysis {
			renamed,
			kept,
			anchored,
			persisted_conflicts,
			deciding_files: self.deciding_files,
			following_files: self.following_files,
			missing_entries: self.missing_entries,
			owned_files: self.owned_files,
			reserved,
		}
	}

	// --- Files -------------------------------------------------------------------------------

	/// The owned files that decide, and the foreign files they reach.
	///
	/// Reachability follows every import, type-only ones included: a type declared in a file that
	/// is only type-imported still shapes the values shipped code moves. Specs and test helpers are
	/// imported by nothing that ships, which is what makes them follow rather than decide.
	fn deciding_files(&mut self, files: &[P<SourceFile>], options: &FlowOptions) -> (HashSet<String>, HashSet<String>) {
		let mut deciding = HashSet::new();
		let mut reached_foreign = HashSet::new();
		let mut queue: VecDeque<P<SourceFile>> = VecDeque::new();
		if options.entries.is_empty() {
			queue.extend(
				files
					.iter()
					.copied()
					.filter(|&file| self.is_owned_file(file) && !is_spec_path(&normalize(file.file_name()))),
			);
		} else {
			let by_path: HashMap<String, P<SourceFile>> = files
				.iter()
				.map(|&file| (normalize(file.file_name()).to_ascii_lowercase(), file))
				.collect();
			for entry in &options.entries {
				match by_path.get(&normalize(entry).to_ascii_lowercase()) {
					Some(&file) => queue.push_back(file),
					None => self.missing_entries.push(entry.clone()),
				}
			}
		}

		/*
		 * Foreign files are followed too, never as deciders: a library's types can come from a file
		 * its entry imports, and every name such a file declares must keep its spelling.
		 */
		while let Some(file) = queue.pop_front() {
			let path = normalize(file.file_name());
			let first_visit = if self.is_owned_file(file) {
				deciding.insert(path)
			} else {
				reached_foreign.insert(path)
			};
			if first_visit {
				queue.extend(self.imported_files(file));
			}
		}

		(deciding, reached_foreign)
	}

	/// The files `file` imports, re-exports from, or loads with `import()`.
	fn imported_files(&mut self, file: P<SourceFile>) -> Vec<P<SourceFile>> {
		let mut specifiers = Vec::new();
		collect_module_specifiers(file.as_node(), &mut specifiers);
		let mut targets = Vec::new();
		for specifier in specifiers {
			let Some(module) = self.checker.resolve_external_module_name(specifier) else {
				continue;
			};
			for &declaration in module.declarations() {
				if let Some(target) = tsast::get_source_file_of_node(declaration) {
					targets.push(target);
				}
			}
		}

		targets
	}

	fn is_owned_file(&self, file: P<SourceFile>) -> bool {
		!file.is_declaration_file() && self.is_owned_path(file.file_name())
	}

	fn is_owned_path(&self, file_name: &str) -> bool {
		let path = normalize(file_name);
		if path.ends_with(".d.ts") || path.ends_with(".d.tsx") {
			return false;
		}

		if self.owned_roots.is_empty() {
			return !is_foreign_path(&path);
		}

		let lower = path.to_ascii_lowercase();
		self.owned_roots.iter().any(|root| lower.starts_with(root))
	}

	fn location_of_node(&self, node: P<Node>) -> Location {
		let Some(file) = tsast::get_source_file_of_node(node) else {
			return Location::Foreign;
		};

		if self.is_owned_file(file) {
			return Location::Owned;
		}

		if is_builtin_path(file.file_name()) {
			return Location::Builtin;
		}

		Location::Foreign
	}

	/// Where a symbol is declared: foreign if any declaration is, so a merged or implemented member
	/// keeps the spelling the foreign side reads.
	fn location_of_symbol(&self, symbol: P<Symbol>) -> Option<Location> {
		let mut location = None;
		for &declaration in symbol.declarations() {
			match self.location_of_node(declaration) {
				Location::Owned => location = location.or(Some(Location::Owned)),
				other => return Some(other),
			}
		}

		location
	}

	fn symbol_is_owned(&self, symbol: P<Symbol>) -> bool {
		self.location_of_symbol(symbol) == Some(Location::Owned)
	}

	/// Whether a foreign signature's declaration is on the pass-through list. A nameless one, such
	/// as the function type behind `type Dispatch<A> = (value: A) => void`, goes by its alias.
	fn is_pass_through(&self, declaration: P<Node>) -> bool {
		if self.pass_through.is_empty() {
			return false;
		}

		let Some(file) = tsast::get_source_file_of_node(declaration) else {
			return false;
		};
		let path = normalize(file.file_name());
		let Some(package) = package_of_path(&path) else {
			return false;
		};

		let named = |node: P<Node>| {
			node.name()
				.filter(|name| name.kind() == Kind::Identifier)
				.map(|name| name.text().to_owned())
		};
		let parent = declaration.parent();
		let owner =
			parent.filter(|parent| matches!(parent.kind(), Kind::InterfaceDeclaration | Kind::ClassDeclaration));
		let name = match (named(declaration), owner) {
			(Some(name), Some(owner)) => named(owner).map(|owner| format!("{owner}.{name}")),
			(Some(name), None) => Some(name),
			(None, _) => parent
				.filter(|parent| parent.kind() == Kind::TypeAliasDeclaration)
				.and_then(named),
		};

		name.is_some_and(|name| self.pass_through.contains(&format!("{package}#{name}")))
	}

	fn relative(&self, path: &str) -> String {
		if !self.root_dir.is_empty()
			&& path.len() > self.root_dir.len()
			&& path[..self.root_dir.len()].eq_ignore_ascii_case(&self.root_dir)
		{
			return path[self.root_dir.len()..].to_owned();
		}

		path.to_owned()
	}

	fn site(&self, node: P<Node>) -> String {
		let Some(file) = self.file.or_else(|| tsast::get_source_file_of_node(node)) else {
			return String::from("?");
		};

		let offset = node.pos().source_offset().unwrap_or(0);
		let start = rotor_tsrs::scanner::skip_trivia(file.text(), offset);
		let (line, column) = rotor_tsrs::scanner::get_ecma_line_and_byte_offset_of_position(&*file, start);
		format!(
			"{}:{}:{}",
			self.relative(&normalize(file.file_name())),
			line + 1,
			column + 1
		)
	}

	// --- Recording ---------------------------------------------------------------------------

	fn candidate(&mut self, name: &str, site: &str) {
		if !rotor_luau::is_valid_identifier(name) {
			return;
		}

		let sites = self.candidates.entry(name.to_owned()).or_default();
		if sites.len() < MAX_SITES && !sites.iter().any(|known| known == site) {
			sites.push(site.to_owned());
		}
	}

	fn keep(&mut self, name: &str, reason: KeepReason, site: &str) {
		self.keep_via(name, reason, site, None);
	}

	fn keep_via(&mut self, name: &str, reason: KeepReason, site: &str, via: Option<&str>) {
		self.kept.entry(name.to_owned()).or_insert_with(|| Kept {
			reason,
			site: site.to_owned(),
			via: via.filter(|via| *via != site).map(str::to_owned),
		});
	}

	fn edge_site(&mut self, site: &str) -> usize {
		if let Some(&index) = self.edge_site_index.get(site) {
			return index;
		}

		let index = self.edge_sites.len();
		self.edge_sites.push(site.to_owned());
		self.edge_site_index.insert(site.to_owned(), index);
		index
	}

	fn seed(&mut self, target: P<Type>, depth: Depth, reason: KeepReason, site: &str) {
		if is_inert(target) {
			return;
		}

		let index = self.seed_info.len();
		self.seed_info.push((reason, site.to_owned()));
		self.seeds.push((target, depth, index));
	}

	// --- The walk ----------------------------------------------------------------------------

	fn walk_file(&mut self, file: P<SourceFile>) {
		self.file = Some(file);
		self.visit(file.as_node());

		/*
		 * Owned exports are renamed at the export table and at every named import, so both sides
		 * move together; the module symbol lists them even when no access node spells them.
		 */
		if let Some(module) = self.checker.get_symbol_at_location(file.as_node()) {
			let path = self.relative(&normalize(file.file_name()));
			for export in self.checker.get_exports_of_module(module) {
				if export.name() == "default" {
					continue;
				}

				let target = if export.flags().intersects(SymbolFlags::Alias) {
					self.checker.get_aliased_symbol(export)
				} else {
					export
				};
				if !crate::exports::is_symbol_of_value(target) {
					continue;
				}

				if target.declarations().is_empty() || !self.symbol_is_owned(target) {
					self.keep(export.name(), KeepReason::ForeignDeclaration, &path);
				} else {
					self.candidate(export.name(), &path);
				}
			}
		}

		self.file = None;
	}

	fn visit(&mut self, node: P<Node>) {
		self.inspect(node);

		let mut children = Vec::new();
		node.for_each_child(&mut |child| {
			children.push(child);
			false
		});
		for child in children {
			self.visit(child);
		}
	}

	fn inspect(&mut self, node: P<Node>) {
		match node.kind() {
			Kind::PropertyAccessExpression => self.property_access(node),
			Kind::ElementAccessExpression => self.element_access(node),
			Kind::BinaryExpression => self.binary(node),
			Kind::VariableDeclaration | Kind::Parameter => self.annotated_initializer(node),
			Kind::PropertyDeclaration => {
				self.annotated_initializer(node);
				self.member_declaration(node);
			}
			Kind::ReturnStatement => self.return_statement(node),
			Kind::ArrowFunction => self.concise_body(node),
			Kind::CallExpression | Kind::NewExpression => self.call(node),
			Kind::JsxSelfClosingElement | Kind::JsxOpeningElement => self.jsx_element(node),
			Kind::JsxExpression => self.jsx_child(node),
			Kind::AsExpression | Kind::TypeAssertionExpression => self.assertion(node),
			Kind::ObjectLiteralExpression => self.object_literal(node),
			Kind::PropertySignature
			| Kind::MethodSignature
			| Kind::MethodDeclaration
			| Kind::GetAccessor
			| Kind::SetAccessor
			| Kind::PropertyAssignment
			| Kind::ShorthandPropertyAssignment => self.member_declaration(node),
			Kind::EnumMember => self.enum_member(node),
			Kind::BindingElement => self.binding_element(node),
			Kind::JsxAttribute => self.jsx_attribute(node),
			Kind::Decorator => self.decorator(node),
			Kind::StringLiteral | Kind::NoSubstitutionTemplateLiteral => self.string_literal(node),
			_ => {}
		}
	}

	fn property_access(&mut self, node: P<Node>) {
		let name_node = node.as_property_access_expression().name;
		let name = name_node.text();
		let site = self.site(name_node);
		let Some(symbol) = self.checker.get_symbol_at_location(name_node) else {
			/*
			 * Nothing resolved, so nothing says the build owns the member. A prebuilt package typed
			 * as a bare object lands here, and renaming its member broke every other caller.
			 */
			self.keep(name, KeepReason::Unresolved, &site);
			return;
		};

		match self.location_of_symbol(symbol) {
			None => self.keep(name, KeepReason::Unresolved, &site),
			Some(Location::Owned) => {
				if is_enum_member_symbol(symbol) {
					self.keep(name, KeepReason::EnumMember, &site);
				} else {
					self.candidate(name, &site);
				}
			}
			Some(_) => self.keep(name, KeepReason::ForeignDeclaration, &site),
		}
	}

	fn element_access(&mut self, node: P<Node>) {
		let element = node.as_element_access_expression();
		let key = element.argument_expression;
		let site = self.site(node);
		if let Some(text) = string_literal_text(key) {
			self.keep(&text, KeepReason::StringKey, &site);
			return;
		}

		if is_numeric_key(key, &mut self.checker) {
			return;
		}

		if let Some(keys) = finite_string_keys(&mut self.checker, key) {
			for key in keys {
				self.keep(&key, KeepReason::DynamicKey, &site);
			}

			return;
		}

		let receiver = self.checker.get_type_at_location(element.expression);
		self.seed(receiver, Depth::Shallow, KeepReason::DynamicKey, &site);
	}

	fn binary(&mut self, node: P<Node>) {
		let binary = node.as_binary_expression();
		let left = binary.left;
		let right = binary.right.get();
		let operator = binary.operator_token.kind();
		let site = self.site(node);

		if operator == Kind::InKeyword {
			if let Some(text) = string_literal_text(left) {
				self.keep(&text, KeepReason::StringKey, &site);
			} else {
				let receiver = self.checker.get_type_at_location(right);
				self.seed(receiver, Depth::Shallow, KeepReason::DynamicKey, &site);
			}

			return;
		}

		let assigns = matches!(
			operator,
			Kind::EqualsToken
				| Kind::QuestionQuestionEqualsToken
				| Kind::BarBarEqualsToken
				| Kind::AmpersandAmpersandEqualsToken
		);
		/* A destructuring assignment reads members; it moves no value into a new slot. */
		if !assigns
			|| matches!(
				left.kind(),
				Kind::ObjectLiteralExpression | Kind::ArrayLiteralExpression
			) {
			return;
		}

		let source = self.checker.get_type_at_location(right);
		let target = self.checker.get_type_at_location(left);
		self.add_edge(source, target, &site);
	}

	/// `const x: T = value`, `x: T = value` on a class, `(x: T = value)`.
	fn annotated_initializer(&mut self, node: P<Node>) {
		let (Some(type_node), Some(initializer)) = (node.type_node(), node.initializer()) else {
			return;
		};

		let site = self.site(node);
		let target = self.checker.get_type_from_type_node(type_node);
		let source = self.checker.get_type_at_location(initializer);
		self.add_edge(source, target, &site);
	}

	fn return_statement(&mut self, node: P<Node>) {
		let Some(expression) = node.expression() else {
			return;
		};

		let mut current = node.parent();
		while let Some(ancestor) = current {
			if tsast::is_function_like(ancestor) {
				self.return_edge(expression, ancestor);
				return;
			}

			current = ancestor.parent();
		}
	}

	fn concise_body(&mut self, node: P<Node>) {
		if let Some(body) = node.body()
			&& body.kind() != Kind::Block
		{
			self.return_edge(body, node);
		}
	}

	fn return_edge(&mut self, expression: P<Node>, function: P<Node>) {
		let site = self.site(expression);
		let signature = self.checker.get_signature_from_declaration(function);
		let mut target = self.checker.get_return_type_of_signature(signature);
		if tsast::has_syntactic_modifier(function, ModifierFlags::Async)
			&& let Some(promised) = self.checker.get_promised_type_of_promise(target)
		{
			target = promised;
		}

		let source = self.checker.get_type_at_location(expression);
		self.add_edge(source, target, &site);
	}

	fn call(&mut self, node: P<Node>) {
		let callee = node.expression();
		if node.kind() == Kind::CallExpression
			&& callee.is_some_and(|callee| matches!(callee.kind(), Kind::ImportKeyword))
		{
			return;
		}

		let site = self.site(node);
		let arguments = node.arguments();
		let signature = self.checker.get_resolved_signature(node);
		let declaration = signature.declaration();

		if let Some(callee) = callee
			&& let Some(macro_declarations) = self.macro_declarations(callee)
		{
			/*
			 * A macro bakes its type argument's member names into a runtime schema. One that declares
			 * `mangle-keys` renames those keys with the same map; any other keeps them all.
			 */
			let cooperates = macro_declarations
				.iter()
				.any(|&declaration| jsdoc_flag(declaration, "metadata", "mangle-keys"));
			if !cooperates {
				for &argument in node.type_arguments() {
					let target = self.checker.get_type_from_type_node(argument);
					self.seed(target, Depth::Deep, KeepReason::MacroTypeArgument, &site);
				}
			}
		}

		/*
		 * A signature without a declaration is a class's implicit constructor: the class decides.
		 * Anything else without one has no declaration to own it, so it is foreign.
		 */
		let location = match declaration {
			Some(declaration) => self.location_of_node(declaration),
			None => callee
				.filter(|_| node.kind() == Kind::NewExpression)
				.and_then(|callee| self.checker.get_symbol_at_location(tsast::skip_downwards(callee)))
				.map(|symbol| {
					if symbol.flags().intersects(SymbolFlags::Alias) {
						self.checker.get_aliased_symbol(symbol)
					} else {
						symbol
					}
				})
				.filter(|symbol| symbol.flags().intersects(SymbolFlags::Class))
				.and_then(|symbol| self.location_of_symbol(symbol))
				.unwrap_or(Location::Foreign),
		};

		match location {
			Location::Builtin => {
				let name = declaration
					.and_then(|declaration| declaration.name())
					.filter(|name| name.kind() == Kind::Identifier)
					.map(|name| name.text());
				if matches!(name, Some("pairs" | "next" | "rawget" | "rawset")) {
					if let Some(&table) = arguments.first() {
						let receiver = self.checker.get_type_at_location(table);
						self.seed(receiver, Depth::Shallow, KeepReason::DynamicKey, &site);
					}

					return;
				}

				/*
				 * The language's own functions move values without reading their keys, so only the
				 * instantiated slot matters: pushing a `Car` into an `Array<Vehicle>` is an edge.
				 * A parameter typed `unknown` here is `print` or `tostring`, which reads nothing.
				 */
				for (index, &argument) in arguments.iter().enumerate() {
					let Some(source) = self.argument_type(argument) else {
						continue;
					};
					let target = self.checker.get_type_at_position(signature, index);
					if !self.is_opaque(target) {
						self.add_edge(source, target, &site);
					}
				}
			}
			Location::Owned => {
				let Some(declaration) = declaration else {
					/* An owned class's implicit constructor: arguments go to the inherited one. */
					for (index, &argument) in arguments.iter().enumerate() {
						if let Some(source) = self.argument_type(argument) {
							let target = self.checker.get_type_at_position(signature, index);
							self.add_edge(source, target, &site);
						}
					}

					return;
				};
				let declared = self.checker.get_signature_from_declaration(declaration);
				for (index, &argument) in arguments.iter().enumerate() {
					let Some(source) = self.argument_type(argument) else {
						continue;
					};
					let target = self.checker.get_type_at_position(declared, index);
					self.add_edge(source, target, &site);
				}

				let declared_return = self.checker.get_return_type_of_signature(declared);
				let result = self.checker.get_type_at_location(node);
				self.add_edge(declared_return, result, &site);
			}
			Location::Foreign if declaration.is_some_and(|declaration| self.is_pass_through(declaration)) => {
				self.pass_through_call(node, signature, &site);
			}
			Location::Foreign => {
				/*
				 * Code this build does not compile may read every key of what it is given, and what
				 * it returns carries whatever spelling it was written with.
				 */
				for &argument in arguments {
					if let Some(source) = self.argument_type(argument) {
						self.seed(source, Depth::Deep, KeepReason::Boundary, &site);
					}
				}

				let result = self.checker.get_type_at_location(node);
				self.seed(result, Depth::Deep, KeepReason::Boundary, &site);
			}
		}
	}

	/// A listed function promises not to read what it holds, so its arguments and result link with
	/// its instantiated slots instead of leaving the build.
	fn pass_through_call(&mut self, node: P<Node>, signature: P<Signature>, site: &str) {
		let passing = self.passing.replace(Holder::Target);
		for (index, &argument) in node.arguments().iter().enumerate() {
			if let Some(source) = self.argument_type(argument) {
				let target = self.checker.get_type_at_position(signature, index);
				self.add_edge(source, target, site);
			}
		}

		self.passing = Some(Holder::Source);
		let returned = self.checker.get_return_type_of_signature(signature);
		let result = self.checker.get_type_at_location(node);
		self.add_edge(returned, result, site);
		self.passing = passing;
	}

	fn argument_type(&mut self, argument: P<Node>) -> Option<P<Type>> {
		if argument.kind() == Kind::SpreadElement {
			let expression = argument.expression()?;
			let spread = self.checker.get_type_at_location(expression);
			return self.checker.get_element_type_of_array_type(spread);
		}

		Some(self.checker.get_type_at_location(argument))
	}

	/// A JSX element hands its attributes to the renderer, which is a library. A listed renderer
	/// copies them into an owned component's props untouched, so there each attribute is an
	/// ordinary move into the prop of its name.
	fn jsx_element(&mut self, node: P<Node>) {
		let Some(attributes) = node.attributes() else {
			return;
		};

		let site = self.site(node);
		let props = self.owned_component_props(node);
		for &attribute in attributes.properties() {
			let (value, prop) = match attribute.kind() {
				Kind::JsxAttribute => {
					let Some(initializer) = attribute.initializer() else {
						continue;
					};
					let expression = if initializer.kind() == Kind::JsxExpression {
						initializer.expression()
					} else {
						Some(initializer)
					};
					let Some(expression) = expression else {
						continue;
					};
					let prop = attribute
						.name()
						.filter(|name| name.kind() == Kind::Identifier)
						.zip(props)
						.and_then(|(name, props)| self.checker.get_property_of_type(props, name.text()))
						.map(|prop| self.checker.get_type_of_symbol(prop));
					(self.checker.get_type_at_location(expression), prop)
				}
				Kind::JsxSpreadAttribute => {
					let Some(expression) = attribute.expression() else {
						continue;
					};
					(self.checker.get_type_at_location(expression), props)
				}
				_ => continue,
			};

			match prop {
				Some(prop) => self.add_edge(value, prop, &site),
				None => self.seed(value, Depth::Deep, KeepReason::Boundary, &site),
			}
		}

		if props.is_none()
			&& let Some(expected) = self.checker.get_contextual_type(attributes, ContextFlags::None)
		{
			self.seed(expected, Depth::Deep, KeepReason::Boundary, &site);
		}
	}

	/// The props an element on an owned component receives, when the renderer is listed.
	fn owned_component_props(&mut self, node: P<Node>) -> Option<P<Type>> {
		if !self.pass_through.contains(JSX_RENDERER) {
			return None;
		}

		let signature = self.checker.get_resolved_signature(node);
		let declaration = signature.declaration()?;
		(self.location_of_node(declaration) == Location::Owned).then(|| self.checker.get_type_at_position(signature, 0))
	}

	fn jsx_child(&mut self, node: P<Node>) {
		let is_child = node
			.parent()
			.is_some_and(|parent| matches!(parent.kind(), Kind::JsxElement | Kind::JsxFragment));
		if !is_child {
			return;
		}

		if let Some(expression) = node.expression() {
			let site = self.site(node);
			let child = self.checker.get_type_at_location(expression);
			self.seed(child, Depth::Deep, KeepReason::Boundary, &site);
		}
	}

	fn jsx_attribute(&mut self, node: P<Node>) {
		let Some(name_node) = node.name() else {
			return;
		};
		if name_node.kind() != Kind::Identifier {
			return;
		}

		let name = name_node.text();
		let site = self.site(name_node);
		match self
			.checker
			.get_symbol_at_location(name_node)
			.and_then(|symbol| self.location_of_symbol(symbol))
		{
			Some(Location::Owned) => self.candidate(name, &site),
			Some(_) => self.keep(name, KeepReason::ForeignDeclaration, &site),
			None => self.keep(name, KeepReason::Unresolved, &site),
		}
	}

	/// A decorator is called at runtime with the class and the decorated member's key as a string,
	/// so the member keeps its spelling and the class is handed to whoever wrote the decorator.
	fn decorator(&mut self, node: P<Node>) {
		let Some(decorated) = node.parent() else {
			return;
		};

		let site = self.site(node);
		let class = match decorated.kind() {
			Kind::ClassDeclaration | Kind::ClassExpression => Some(decorated),
			Kind::Parameter => decorated.parent().and_then(|function| function.parent()),
			_ => {
				if let Some(name) = decorated.name()
					&& name.kind() == Kind::Identifier
				{
					self.candidate(name.text(), &site);
					self.keep(name.text(), KeepReason::Boundary, &site);
				}

				decorated.parent()
			}
		};

		let Some(class) = class.filter(|class| matches!(class.kind(), Kind::ClassDeclaration | Kind::ClassExpression))
		else {
			return;
		};
		let Some(symbol) = class.symbol() else {
			return;
		};

		let instance = self.checker.get_declared_type_of_symbol(symbol);
		let constructor = self.checker.get_type_of_symbol(symbol);
		self.seed(instance, Depth::Deep, KeepReason::Boundary, &site);
		self.seed(constructor, Depth::Deep, KeepReason::Boundary, &site);
	}

	/// `value as T` moves the same value into a new type, in both directions at once.
	fn assertion(&mut self, node: P<Node>) {
		let Some(expression) = node.expression() else {
			return;
		};
		if tsast::is_const_assertion(node) {
			return;
		}

		let site = self.site(node);
		let source = self.checker.get_type_at_location(expression);
		let target = self.checker.get_type_at_location(node);
		self.add_edge(source, target, &site);
		self.add_edge(target, source, &site);
	}

	fn object_literal(&mut self, node: P<Node>) {
		let site = self.site(node);
		for &property in node.properties() {
			if property.kind() == Kind::SpreadAssignment {
				/*
				 * A spread copies whatever keys the value has at runtime, including members its type
				 * does not name, so the literal's reach has to extend to the spread value.
				 */
				if let Some(expression) = property.expression() {
					let source = self.checker.get_type_at_location(expression);
					let target = self.checker.get_type_at_location(node);
					self.add_edge(source, target, &site);
				}

				continue;
			}

			let Some(name) = property.name() else {
				continue;
			};
			if !tsast::is_computed_property_name(name) {
				continue;
			}

			let constant = name
				.expression()
				.and_then(|expression| self.checker.get_constant_value(expression));
			match constant {
				/* A folded string key is written as that string, so the spelling must not move. */
				Some(LiteralValue::String(text)) => self.keep(text, KeepReason::StringKey, &site),
				Some(LiteralValue::Number(_) | LiteralValue::Boolean(_)) => {}
				_ => {
					let literal = self.checker.get_type_at_location(node);
					self.seed(literal, Depth::Shallow, KeepReason::DynamicKey, &site);
				}
			}
		}
	}

	fn member_declaration(&mut self, node: P<Node>) {
		let Some(name_node) = node.name() else {
			return;
		};

		let site = self.site(name_node);
		match name_node.kind() {
			Kind::Identifier => {}
			Kind::StringLiteral | Kind::NoSubstitutionTemplateLiteral => {
				/* A quoted key is written verbatim by the emitter, so its spelling stays. */
				if let Some(text) = string_literal_text(name_node) {
					self.keep(&text, KeepReason::StringKey, &site);
				}

				return;
			}
			_ => return,
		}

		let name = name_node.text();
		if has_bare_tag(node, "public") || declaration_has_tag(node, "public") {
			self.keep(name, KeepReason::PublicMarker, &site);
			return;
		}

		if has_bare_tag(node, "persisted") || declaration_has_tag(node, "persisted") {
			self.persisted.entry(name.to_owned()).or_insert_with(|| site.clone());
		}

		if has_bare_tag(node, "anchored") || declaration_has_tag(node, "anchored") {
			self.anchored.insert(name.to_owned());
		}

		/*
		 * A member this build adds to a library's interface (`declare module "pkg" { interface … }`)
		 * is part of that library's contract: the library reads it, often by a key it is handed at
		 * runtime, so the member and everything its value carries keep their spelling.
		 */
		if self.augments_foreign_interface(node) {
			self.candidate(name, &site);
			self.keep(name, KeepReason::ForeignDeclaration, &site);
			if let Some(symbol) = self.checker.get_symbol_at_location(name_node) {
				let member = self.checker.get_type_of_symbol(symbol);
				self.seed(member, Depth::Deep, KeepReason::Boundary, &site);
			}

			return;
		}

		/*
		 * An object literal member that satisfies a foreign type keeps that type's spelling: the
		 * package's own code calls it by name.
		 */
		if matches!(
			node.kind(),
			Kind::PropertyAssignment | Kind::ShorthandPropertyAssignment | Kind::MethodDeclaration
		) && node
			.parent()
			.is_some_and(|parent| parent.kind() == Kind::ObjectLiteralExpression)
			&& self.literal_member_is_foreign(node, name)
		{
			self.keep(name, KeepReason::ForeignDeclaration, &site);
			return;
		}

		self.candidate(name, &site);
	}

	/// Whether `member` is declared in an interface that merges into one a library or the engine
	/// declares.
	fn augments_foreign_interface(&mut self, member: P<Node>) -> bool {
		let Some(interface) = member
			.parent()
			.filter(|&parent| tsast::is_interface_declaration(parent))
		else {
			return false;
		};
		let Some(name) = interface.name() else {
			return false;
		};

		self.checker.get_symbol_at_location(name).is_some_and(|symbol| {
			symbol
				.declarations()
				.iter()
				.any(|&declaration| self.location_of_node(declaration) == Location::Foreign)
		})
	}

	fn literal_member_is_foreign(&mut self, member: P<Node>, name: &str) -> bool {
		let Some(literal) = member.parent() else {
			return false;
		};

		let mut types = Vec::new();
		if let Some(contextual) = self.checker.get_contextual_type(literal, ContextFlags::None) {
			types.push(contextual);
		}

		let mut current = literal.parent();
		while let Some(ancestor) = current {
			if matches!(ancestor.kind(), Kind::AsExpression | Kind::TypeAssertionExpression) {
				types.push(self.checker.get_type_at_location(ancestor));
			}
			if !matches!(
				ancestor.kind(),
				Kind::AsExpression | Kind::TypeAssertionExpression | Kind::ParenthesizedExpression
			) {
				break;
			}

			current = ancestor.parent();
		}

		for target in types {
			let target = self.checker.get_apparent_type(target);
			if let Some(property) = self.checker.get_property_of_type(target, name)
				&& matches!(
					self.location_of_symbol(property),
					Some(Location::Foreign | Location::Builtin)
				) {
				return true;
			}
		}

		false
	}

	fn enum_member(&mut self, node: P<Node>) {
		if let Some(name_node) = node.name()
			&& name_node.kind() == Kind::Identifier
		{
			/* Recorded as an owned spelling too, so the report says why it stayed readable. */
			let site = self.site(name_node);
			self.candidate(name_node.text(), &site);
			self.keep(name_node.text(), KeepReason::EnumMember, &site);
		}
	}

	fn binding_element(&mut self, node: P<Node>) {
		let Some(pattern) = node.parent() else {
			return;
		};
		if pattern.kind() != Kind::ObjectBindingPattern {
			return;
		}

		let element = node.as_binding_element();
		let Some(name_node) = element.property_name().or_else(|| element.name()) else {
			return;
		};
		if name_node.kind() != Kind::Identifier {
			return;
		}

		let name = name_node.text();
		let site = self.site(name_node);
		let destructured = self.checker.get_type_at_location(pattern);
		let destructured = self.checker.get_apparent_type(destructured);
		match self
			.checker
			.get_property_of_type(destructured, name)
			.and_then(|symbol| self.location_of_symbol(symbol))
		{
			Some(Location::Owned) => self.candidate(name, &site),
			Some(_) => self.keep(name, KeepReason::ForeignDeclaration, &site),
			None => self.keep(name, KeepReason::Unresolved, &site),
		}
	}

	/// A string the program uses where a key is expected: `pick(car, "speed")`, `isAction("jump")`.
	fn string_literal(&mut self, node: P<Node>) {
		let Some(parent) = node.parent() else {
			return;
		};

		if matches!(
			parent.kind(),
			Kind::LiteralType
				| Kind::ImportDeclaration
				| Kind::ExportDeclaration
				| Kind::ExternalModuleReference
				| Kind::ModuleDeclaration
				| Kind::ImportType
				| Kind::ElementAccessExpression
				| Kind::ComputedPropertyName
		) || parent.name() == Some(node)
		{
			return;
		}

		let Some(text) = string_literal_text(node) else {
			return;
		};
		if !rotor_luau::is_valid_identifier(&text) {
			return;
		}

		let Some(contextual) = self.checker.get_contextual_type(node, ContextFlags::None) else {
			return;
		};
		if is_key_like(contextual) {
			let site = self.site(node);
			self.keep(&text, KeepReason::StringKey, &site);
		}
	}

	/// The declarations of a callee that carry `@metadata macro`, wherever they live.
	fn macro_declarations(&mut self, callee: P<Node>) -> Option<Vec<P<Node>>> {
		let name_node = tsast::skip_downwards(callee);
		let symbol = self.checker.get_symbol_at_location(name_node)?;
		let symbol = if symbol.flags().intersects(SymbolFlags::Alias) {
			self.checker.get_aliased_symbol(symbol)
		} else {
			symbol
		};

		let declarations: Vec<P<Node>> = symbol
			.declarations()
			.iter()
			.copied()
			.filter(|&declaration| jsdoc_flag(declaration, "metadata", "macro"))
			.collect();
		(!declarations.is_empty()).then_some(declarations)
	}

	// --- The graph ---------------------------------------------------------------------------

	/// Whether a slot of this type hides what it holds from the analysis.
	fn is_opaque(&self, target: P<Type>) -> bool {
		let flags = target.flags();
		if flags.intersects(TypeFlags::Any | TypeFlags::Unknown | TypeFlags::NonPrimitive) {
			return true;
		}

		if flags.intersects(TypeFlags::TypeParameter) {
			return !target.symbol().is_some_and(|symbol| self.symbol_is_owned(symbol));
		}

		if flags
			.intersects(TypeFlags::Index | TypeFlags::IndexedAccess | TypeFlags::Conditional | TypeFlags::Substitution)
		{
			return true;
		}

		if flags.intersects(TypeFlags::Object) {
			return target
				.symbol()
				.is_some_and(|symbol| self.location_of_symbol(symbol) == Some(Location::Foreign));
		}

		false
	}

	/// Whether every declaration of a member sits in an `@anchored` declaration, or is an object
	/// literal member spelled like one.
	fn property_is_anchored(&self, property: P<Symbol>) -> bool {
		let declarations = property.declarations();
		!declarations.is_empty()
			&& declarations.iter().all(|&declaration| {
				has_bare_tag(declaration, "anchored")
					|| declaration_has_tag(declaration, "anchored")
					|| (declaration
						.parent()
						.is_some_and(|parent| parent.kind() == Kind::ObjectLiteralExpression)
						&& self.anchored.contains(property.name()))
			})
	}

	fn is_owned_type_parameter(&self, target: P<Type>) -> bool {
		target.flags().intersects(TypeFlags::TypeParameter)
			&& target.symbol().is_some_and(|symbol| self.symbol_is_owned(symbol))
	}

	/// Whether the analysis reads a type's members: owned shapes and anonymous ones, never an
	/// engine or library class, whose members are foreign and whose graph is the whole engine.
	///
	/// A library interface this build augments (`declare module "pkg" { interface Doc { … } }`) is
	/// read too: its added members are this build's, and a value of it that reaches a store carries
	/// them there.
	fn descends_into_members(&self, target: P<Type>) -> bool {
		if !target.flags().intersects(TypeFlags::Object) {
			return false;
		}

		target.symbol().is_none_or(|symbol| {
			self.location_of_symbol(symbol) != Some(Location::Foreign)
				|| symbol
					.declarations()
					.iter()
					.any(|&declaration| self.location_of_node(declaration) == Location::Owned)
		})
	}

	fn register(&mut self, target: P<Type>) {
		let id = target.id();
		self.types.entry(id).or_insert(target);
		if !self.registered.insert(id) {
			return;
		}

		/*
		 * `Store<Doc>` ties `Store`'s own `T` to `Doc`: a value of type `T` that leaves the build
		 * inside `Store`'s methods is a `Doc` at this use.
		 */
		if is_reference(target)
			&& let Some(generic) = target.target()
			&& let Some(symbol) = generic.symbol()
			&& self.symbol_is_owned(symbol)
		{
			let parameters = self
				.checker
				.get_local_type_parameters_of_class_or_interface_or_type_alias(symbol);
			let arguments = self.checker.get_type_arguments(target).to_vec();
			for (parameter, argument) in parameters.into_iter().zip(arguments) {
				self.add_edge(argument, parameter, "type argument");
				self.add_edge(parameter, argument, "type argument");
			}
		}
	}

	fn add_edge(&mut self, source: P<Type>, target: P<Type>, site: &str) {
		self.add_edge_at(source, target, site, 0);
	}

	fn add_edge_at(&mut self, source: P<Type>, target: P<Type>, site: &str, depth: u32) {
		if depth > MAX_EDGE_DEPTH || source.id() == target.id() || is_inert(source) || is_inert(target) {
			return;
		}

		if !self.edge_pairs.insert((source.id(), target.id(), self.passing)) {
			return;
		}

		let mut source_opaque = self.is_opaque(source);
		let mut target_opaque = self.is_opaque(target);
		if let Some(holder) = self.passing {
			/*
			 * A listed function's own slots: one that hides its contents holds the value without
			 * reading it, and its own shapes are looked through. The other side keeps its rules.
			 */
			let (library, library_opaque) = match holder {
				Holder::Target => (target, &mut target_opaque),
				Holder::Source => (source, &mut source_opaque),
			};
			if *library_opaque && !self.is_foreign_object(library) {
				return;
			}

			*library_opaque = false;
		}

		if source_opaque && target_opaque {
			return;
		}

		/* Into something that hides its contents: every key the value carries leaves the build. */
		if target_opaque {
			self.seed(source, Depth::Deep, KeepReason::Boundary, site);
			return;
		}

		/* Out of something that hides its contents: the keys were spelled by whoever made it. */
		if source_opaque {
			self.seed(target, Depth::Deep, KeepReason::Boundary, site);
			return;
		}

		self.register(source);
		self.register(target);
		let edge_site = self.edge_site(site);
		self.into.entry(target.id()).or_default().push((source.id(), edge_site));
		/*
		 * A type parameter is linked both ways: a value produced inside the generic is the
		 * caller's type, and a value the caller passes in is the generic's.
		 */
		if self.is_owned_type_parameter(source) || self.is_owned_type_parameter(target) {
			self.into.entry(source.id()).or_default().push((target.id(), edge_site));
		}

		let source_flags = source.flags();
		let target_flags = target.flags();
		if source_flags.intersects(TypeFlags::UnionOrIntersection) {
			for &arm in source.types() {
				self.add_edge_at(arm, target, site, depth + 1);
			}
		}
		if target_flags.intersects(TypeFlags::UnionOrIntersection) {
			for &arm in target.types() {
				self.add_edge_at(source, arm, site, depth + 1);
			}
		}
		if (source_flags | target_flags).intersects(TypeFlags::UnionOrIntersection)
			|| !source_flags.intersects(TypeFlags::Object)
			|| !target_flags.intersects(TypeFlags::Object)
		{
			return;
		}

		self.add_shape_edges(source, target, site, depth);
		self.add_signature_edges(source, target, site, depth);
	}

	/// Links two object shapes: a generic's arguments pairwise, else members of the same name.
	///
	/// A listed function's promise covers the shapes it declares and the built-in containers they
	/// hold, not this build's own shapes: inside those, the ordinary rules apply again.
	fn add_shape_edges(&mut self, source: P<Type>, target: P<Type>, site: &str, depth: u32) {
		let passing = self.passing;
		if is_reference(source) && is_reference(target) && source.target() == target.target() {
			let owned = source
				.target()
				.and_then(|generic| generic.symbol())
				.is_some_and(|symbol| self.symbol_is_owned(symbol));
			let inner = if owned { None } else { passing };
			let source_arguments = self.checker.get_type_arguments(source).to_vec();
			let target_arguments = self.checker.get_type_arguments(target).to_vec();
			for (left, right) in source_arguments.into_iter().zip(target_arguments) {
				self.add_edge_pair(left, right, inner, site, depth + 1);
			}
		} else if self.descends_into_members(source) && self.descends_into_members(target) {
			let properties = self.checker.get_properties_of_type(source).to_vec();
			for property in properties {
				match self.checker.get_property_of_type(target, property.name()) {
					Some(other) => {
						let owned = self.symbol_is_owned(property) || self.symbol_is_owned(other);
						let left = self.checker.get_type_of_symbol(property);
						let right = self.checker.get_type_of_symbol(other);
						self.add_edge_pair(left, right, if owned { None } else { passing }, site, depth + 1);
					}
					None => self.keyed_member(property, target, site, depth),
				}
			}

			let properties = self.checker.get_properties_of_type(target).to_vec();
			for property in properties {
				if self.checker.get_property_of_type(source, property.name()).is_none() {
					self.keyed_member(property, source, site, depth);
				}
			}
		}
	}

	/// Links two callables: parameters from the target's caller to the source, returns back.
	fn add_signature_edges(&mut self, source: P<Type>, target: P<Type>, site: &str, depth: u32) {
		let source_signature = self.checker.get_call_signatures(source).first().copied();
		let target_signature = self.checker.get_call_signatures(target).first().copied();
		let (Some(source_signature), Some(target_signature)) = (source_signature, target_signature) else {
			return;
		};

		let count = source_signature
			.parameters()
			.len()
			.min(target_signature.parameters().len());
		/* Parameters move the other way: whoever holds the target calls the source. */
		let passing = self.passing;
		self.passing = passing.map(Holder::other);
		for index in 0..count {
			let passed = self.checker.get_type_at_position(target_signature, index);
			let accepted = self.checker.get_type_at_position(source_signature, index);
			self.add_edge_at(passed, accepted, site, depth + 1);
		}

		self.passing = passing;
		let produced = self.checker.get_return_type_of_signature(source_signature);
		let expected = self.checker.get_return_type_of_signature(target_signature);
		self.add_edge_at(produced, expected, site, depth + 1);
	}

	/// Links two slots both ways under `passing`; the reverse edge has the library on the other side.
	fn add_edge_pair(&mut self, left: P<Type>, right: P<Type>, passing: Option<Holder>, site: &str, depth: u32) {
		let outer = self.passing;
		self.passing = passing;
		self.add_edge_at(left, right, site, depth);
		self.passing = passing.map(Holder::other);
		self.add_edge_at(right, left, site, depth);
		self.passing = outer;
	}

	/// Whether a foreign library declared this shape, which a listed function's promise covers.
	fn is_foreign_object(&self, target: P<Type>) -> bool {
		target.flags().intersects(TypeFlags::Object)
			&& target
				.symbol()
				.is_some_and(|symbol| self.location_of_symbol(symbol) == Some(Location::Foreign))
	}

	/// A member meeting a shape that names it only through a string index signature: whoever holds
	/// the other side reads or wrote it by key, so the member's spelling is that key.
	fn keyed_member(&mut self, property: P<Symbol>, other: P<Type>, site: &str, depth: u32) {
		let string = self.checker.get_string_type();
		let Some(value) = self.checker.get_index_type_of_type(other, string) else {
			return;
		};

		let owned = self.symbol_is_owned(property);
		if owned {
			self.keep(property.name(), KeepReason::DynamicKey, site);
		}

		let member = self.checker.get_type_of_symbol(property);
		let passing = if owned { None } else { self.passing };
		self.add_edge_pair(member, value, passing, site, depth + 1);
	}

	/// Spreads every seed backwards along the edges and down through the shapes it reaches.
	fn propagate(&mut self) {
		let mut queue: VecDeque<(P<Type>, Depth, usize, Option<usize>)> = std::mem::take(&mut self.seeds)
			.into_iter()
			.map(|(target, depth, seed)| (target, depth, seed, None))
			.collect();
		let mut reached: HashMap<TypeId, Depth> = HashMap::new();
		while let Some((target, depth, seed, via)) = queue.pop_front() {
			let id = target.id();
			if reached.get(&id).is_some_and(|&known| known >= depth) {
				continue;
			}

			reached.insert(id, depth);
			if let Some(sources) = self.into.get(&id) {
				for &(source, edge_site) in sources {
					if let Some(&source) = self.types.get(&source) {
						queue.push_back((source, depth, seed, Some(edge_site)));
					}
				}
			}

			let flags = target.flags();
			if flags.intersects(TypeFlags::UnionOrIntersection) {
				for &arm in target.types() {
					queue.push_back((arm, depth, seed, via));
				}

				continue;
			}

			if !flags.intersects(TypeFlags::Object) {
				continue;
			}

			let (reason, site) = self.seed_info[seed].clone();
			if self.descends_into_members(target) {
				let properties = self.checker.get_properties_of_type(target).to_vec();
				for property in properties {
					if property.flags().intersects(SymbolFlags::Prototype) {
						continue;
					}

					/*
					 * `@anchored` is an explicit claim that both sides of the boundary are this game's
					 * own servers, so a boundary does not keep its members — it fixes their tokens.
					 * Only the anchored declaration's own members, and literals of its spellings: the
					 * same spelling reaching a boundary through any other declaration still keeps it.
					 */
					let anchored = reason == KeepReason::Boundary && self.property_is_anchored(property);
					if self.symbol_is_owned(property) && !anchored {
						let via = via.map(|index| self.edge_sites[index].clone());
						self.keep_via(property.name(), reason, &site, via.as_deref());
					}

					if depth == Depth::Deep {
						let member = self.checker.get_type_of_symbol(property);
						queue.push_back((member, Depth::Deep, seed, via));
					}
				}
			}

			if depth != Depth::Deep {
				continue;
			}

			if is_reference(target) {
				for &argument in self.checker.get_type_arguments(target) {
					queue.push_back((argument, Depth::Deep, seed, via));
				}
			}

			for &info in self.checker.get_index_infos_of_type(target) {
				queue.push_back((info.value_type(), Depth::Deep, seed, via));
			}

			let signatures: Vec<P<Signature>> = self
				.checker
				.get_call_signatures(target)
				.iter()
				.chain(self.checker.get_construct_signatures(target).iter())
				.copied()
				.collect();
			for signature in signatures {
				for index in 0..signature.parameters().len() {
					let parameter = self.checker.get_type_at_position(signature, index);
					queue.push_back((parameter, Depth::Deep, seed, via));
				}

				queue.push_back((
					self.checker.get_return_type_of_signature(signature),
					Depth::Deep,
					seed,
					via,
				));
			}
		}
	}
}

/// Fields the emitter writes without a source spelling to rename: class construction and
/// metatables, the iterator protocol, `export default`, and the runtime library's members.
const COMPILER_NAMES: [&str; 37] = [
	"new",
	"constructor",
	"__index",
	"__newindex",
	"__tostring",
	"__mode",
	"__call",
	"__len",
	"__eq",
	"__lt",
	"__le",
	"__concat",
	"__unm",
	"__add",
	"__sub",
	"__mul",
	"__div",
	"__mod",
	"__pow",
	"__iter",
	"next",
	"done",
	"value",
	"default",
	"Promise",
	"TRY_BREAK",
	"TRY_CONTINUE",
	"TRY_RETURN",
	"async",
	"await",
	"generator",
	"getModule",
	"import",
	"instanceof",
	"try",
	"ClassName",
	"rbxts_include",
];

/// How many sites the report keeps per spelling.
const MAX_SITES: usize = 4;

/// How deep one edge decomposes before it stops. Recursive shapes are cut by the pair set; this
/// bounds a pathological chain of distinct instantiations.
const MAX_EDGE_DEPTH: u32 = 32;

/// The pass-through entry that covers JSX: roblox-ts compiles every element to this call.
const JSX_RENDERER: &str = "@rbxts/react#createElement";

/// Which side of an edge a listed library function holds while its slots are being linked.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Holder {
	Source,
	Target,
}

impl Holder {
	/// The side the library holds on the reverse edge.
	const fn other(self) -> Self {
		match self {
			Self::Source => Self::Target,
			Self::Target => Self::Source,
		}
	}
}

/// The package a `node_modules` file belongs to: the one or two segments after the last
/// `node_modules/`, which is the package itself under pnpm's nested store too.
fn package_of_path(path: &str) -> Option<&str> {
	let (_, inside) = path.rsplit_once("node_modules/")?;
	let mut segments = inside.splitn(3, '/');
	let first = segments.next()?;
	let length = if first.starts_with('@') {
		first.len() + 1 + segments.next()?.len()
	} else {
		first.len()
	};
	Some(&inside[..length])
}

fn normalize(path: &str) -> String {
	path.replace('\\', "/")
}

fn normalize_root(root: &str) -> String {
	let mut root = normalize(root).to_ascii_lowercase();
	if !root.ends_with('/') {
		root.push('/');
	}

	root
}

fn is_spec_path(path: &str) -> bool {
	let lower = path.to_ascii_lowercase();
	lower.contains(".spec.") || lower.contains(".test.") || lower.contains("/tests/") || lower.contains("/__tests__/")
}

/// The language's own library: compiler-types and the Luau globals.
fn is_builtin_path(file_name: &str) -> bool {
	let path = normalize(file_name);
	path.contains("@rbxts/compiler-types/") || path.ends_with("@rbxts/types/include/lua.d.ts")
}

fn is_reference(target: P<Type>) -> bool {
	target.flags().intersects(TypeFlags::Object) && target.object_flags().intersects(ObjectFlags::Reference)
}

/// Whether a type carries no keys at all: primitives, literals, `void`, `never`.
fn is_inert(target: P<Type>) -> bool {
	let flags = target.flags();
	if flags.intersects(TypeFlags::UnionOrIntersection) {
		return target.types().iter().all(|&arm| is_inert(arm));
	}

	!flags.intersects(
		TypeFlags::Object
			| TypeFlags::TypeParameter
			| TypeFlags::Any
			| TypeFlags::Unknown
			| TypeFlags::NonPrimitive
			| TypeFlags::Index
			| TypeFlags::IndexedAccess
			| TypeFlags::Conditional
			| TypeFlags::Substitution,
	)
}

/// Whether a contextual type is a key: a literal, a union of them, `keyof`, or a type parameter.
fn is_key_like(contextual: P<Type>) -> bool {
	let flags = contextual.flags();
	if flags.intersects(TypeFlags::Union) {
		return contextual.types().iter().any(|&arm| {
			arm.flags()
				.intersects(TypeFlags::StringLiteral | TypeFlags::TypeParameter | TypeFlags::Index)
		});
	}

	flags
		.intersects(TypeFlags::StringLiteral | TypeFlags::TypeParameter | TypeFlags::Index | TypeFlags::TemplateLiteral)
}

fn is_enum_member_symbol(symbol: P<Symbol>) -> bool {
	symbol.flags().intersects(SymbolFlags::EnumMember)
}

/// Whether the declaration that contains `node` (interface, class, type alias) carries `@tag`.
fn declaration_has_tag(node: P<Node>, tag: &str) -> bool {
	let mut current = node.parent();
	while let Some(ancestor) = current {
		if tsast::is_interface_declaration(ancestor)
			|| tsast::is_class_declaration(ancestor)
			|| tsast::is_type_alias_declaration(ancestor)
		{
			return has_bare_tag(ancestor, tag);
		}

		current = ancestor.parent();
	}

	false
}

/// Every module specifier in a file: imports, re-exports, `import x = require(..)`, `import(..)`.
fn collect_module_specifiers(node: P<Node>, out: &mut Vec<P<Node>>) {
	match node.kind() {
		Kind::ImportDeclaration | Kind::ExportDeclaration => {
			if let Some(specifier) = node.module_specifier() {
				out.push(specifier);
			}

			return;
		}
		Kind::ExternalModuleReference => {
			if let Some(expression) = node.expression() {
				out.push(expression);
			}

			return;
		}
		Kind::CallExpression => {
			if node
				.expression()
				.is_some_and(|callee| callee.kind() == Kind::ImportKeyword)
				&& let Some(&specifier) = node.arguments().first()
			{
				out.push(specifier);
			}
		}
		_ => {}
	}

	let mut children = Vec::new();
	node.for_each_child(&mut |child| {
		children.push(child);
		false
	});
	for child in children {
		collect_module_specifiers(child, out);
	}
}

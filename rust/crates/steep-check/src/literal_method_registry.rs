//! `Project::LiteralMethodRegistry`: the project's Ruby that can replace one
//! of the core methods the fork's intrinsic tables answer for, read from
//! source so a reopen of `String` stops the fold of the method it writes.

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;
use steep_types::collections::{HashMap, HashSet};

use steep_syntax::{Child, Tree};

use crate::constructor_bindings::uses::ElementNames;

/// `CORE_CLASSES`.
const CORE_CLASSES: &[&str] = &[
    "String",
    "Integer",
    "Symbol",
    "Array",
    "Hash",
    "Enumerable",
    "Set",
    "Kernel",
    "Object",
    "Module",
    "Class",
    "Method",
    "UnboundMethod",
    "Regexp",
    "Comparable",
    "BasicObject",
    "NilClass",
];
const LOOKUP_MUTATORS: &[&str] = &["prepend"];
const HOOK_MUTATORS: &[&str] = &["include", "extend"];
const MIXIN_HOOKS: &[&str] = &[
    "append_features",
    "included",
    "extend_object",
    "extended",
    "prepend_features",
    "prepended",
];
const EVAL_METHODS: &[&str] = &["class_eval", "class_exec", "module_eval", "module_exec"];
const METHOD_MUTATORS: &[&str] = &[
    "define_method",
    "alias_method",
    "remove_method",
    "undef_method",
];
const SEND_METHODS: &[&str] = &["send", "public_send", "__send__"];

fn core(name: &str) -> bool {
    CORE_CLASSES.contains(&name)
}

/// `CORE_CLASSES.include?(name)`, for a name spelled without `::`.
pub(crate) fn core_class(name: &str) -> bool {
    core(name)
}

/// One of `TABLES`: the keys it watches and the ones it has entries for.
#[derive(Clone, Debug, Default)]
pub struct Table {
    pub name: String,
    pub watched: BTreeSet<String>,
    pub entries: BTreeSet<String>,
    /// `method_keys_for` each of `CORE_CLASSES`.
    pub method_keys: HashMap<String, Vec<String>>,
    /// Each entry's `depends_on`.
    pub depends_on: HashMap<String, Vec<String>>,
}

/// `LiteralMethodRegistry::TABLES` and the names a reflection is dispatched
/// under (`ReflectionIntrinsics.dispatched_names`), as the fork's Ruby
/// declares them.
#[derive(Clone, Debug, Default)]
pub struct Tables {
    pub tables: Vec<Table>,
    pub dispatched_names: HashSet<String>,
    /// Each of `LiteralIntrinsics::ENTRIES`.
    pub literal_entries: HashMap<String, LiteralEntry>,
    /// `ElementReads::NAMES` and `RECEIVER_NAMES`.
    pub element_names: ElementNames,
}

/// How many arguments a `LiteralIntrinsics` entry takes, and whether it
/// answers from them alone, whatever `self` is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LiteralEntry {
    pub min: usize,
    pub max: Option<usize>,
    pub module_function: bool,
}

impl LiteralEntry {
    /// `<arity> [module_function]`, the arity as Ruby writes `1`, `1..2` or
    /// `1..`.
    fn read(text: &str) -> Option<LiteralEntry> {
        let (arity, module_function) = match text.split_once(' ') {
            Some((arity, flag)) => (arity, flag == "module_function"),
            None => (text, false),
        };
        let (min, max) = match arity.split_once("..") {
            Some((min, "")) => (min.parse().ok()?, None),
            Some((min, max)) => (min.parse().ok()?, Some(max.parse().ok()?)),
            None => (arity.parse().ok()?, Some(arity.parse().ok()?)),
        };
        Some(LiteralEntry {
            min,
            max,
            module_function,
        })
    }

    pub fn takes(&self, arguments: usize) -> bool {
        self.min <= arguments && self.max.is_none_or(|max| arguments <= max)
    }
}

impl Tables {
    /// The tables the fork's Ruby declares, as `scripts/intrinsic_tables.rb`
    /// writes them.
    pub fn embedded() -> Tables {
        Tables::read(include_str!("intrinsic_tables.txt"))
    }

    /// Reads a line `scripts/intrinsic_tables.rb` or
    /// `scripts/steep_registry.rb` writes about a table; `false` for any
    /// other.
    pub fn read_line(&mut self, line: &str) -> bool {
        let (tag, rest) = line.split_once(' ').unwrap_or((line, ""));
        let table = self.tables.last_mut();
        match (tag, table) {
            ("T", _) => self.tables.push(Table {
                name: rest.to_string(),
                ..Table::default()
            }),
            ("W", Some(table)) => {
                table.watched.insert(rest.to_string());
            }
            ("O", Some(table)) => {
                table.entries.insert(rest.to_string());
            }
            ("M", Some(table)) => {
                let (owner, key) = rest.split_once(' ').unwrap_or((rest, ""));
                table
                    .method_keys
                    .entry(owner.to_string())
                    .or_default()
                    .push(key.to_string());
            }
            ("X", Some(table)) => {
                let (key, dependency) = rest.split_once(' ').unwrap_or((rest, ""));
                table
                    .depends_on
                    .entry(key.to_string())
                    .or_default()
                    .push(dependency.to_string());
            }
            ("A", _) => {
                let entry = rest
                    .split_once(' ')
                    .and_then(|(key, text)| Some((key, LiteralEntry::read(text)?)));
                let Some((key, entry)) = entry else {
                    return false;
                };
                self.literal_entries.insert(key.to_string(), entry);
            }
            ("D", _) => {
                self.dispatched_names.insert(rest.to_string());
            }
            ("E", _) => {
                self.element_names.names.insert(rest.to_string());
            }
            ("R", _) => {
                self.element_names.receiver_names.insert(rest.to_string());
            }
            _ => return false,
        }
        true
    }

    fn read(text: &str) -> Tables {
        let mut tables = Tables::default();
        for line in text.lines() {
            assert!(tables.read_line(line), "an intrinsic table's line: {line}");
        }
        tables
    }

    pub fn table(&self, name: &str) -> Option<&Table> {
        self.tables.iter().find(|table| table.name == name)
    }

    fn watched(&self, key: &str) -> bool {
        self.tables.iter().any(|table| table.watched.contains(key))
    }

    /// `own_entry?`.
    fn own_entry(&self, owner: &str, method_name: &str) -> bool {
        let key = format!("::{owner}#{method_name}");
        self.tables.iter().any(|table| table.entries.contains(&key))
    }
}

/// `LiteralIntrinsics`.
pub const LITERAL: &str = "Steep::LiteralIntrinsics";
/// `ReflectionIntrinsics`.
pub const REFLECTION: &str = "Steep::ReflectionIntrinsics";
/// `IterationIntrinsics`.
pub const ITERATION: &str = "Steep::IterationIntrinsics";

/// A constant reference as `const_name` reads it: its name and whether it
/// is absolute.
type Reference = (Option<String>, bool);

#[derive(Clone, Debug)]
struct Mixin {
    target: String,
    include: bool,
    references: Vec<Reference>,
    nesting: Vec<String>,
}

/// `Scan`: what one source adds, fixed by its text.
#[derive(Clone, Debug, Default)]
struct Scan {
    blocked: BTreeSet<String>,
    blocked_names: BTreeSet<String>,
    modules: HashSet<String>,
    opaque_modules: HashSet<String>,
    mixins: Vec<Mixin>,
    module_methods: HashMap<String, BTreeSet<String>>,
}

#[derive(Clone, Debug)]
pub struct LiteralMethodRegistry {
    tables: Rc<Tables>,
    state: RefCell<Scan>,
    /// What scanning a source adds, by its text. Shared with every copy.
    scans: Rc<RefCell<HashMap<Vec<u8>, Rc<Scan>>>>,
}

impl LiteralMethodRegistry {
    pub fn new(tables: Rc<Tables>) -> LiteralMethodRegistry {
        LiteralMethodRegistry {
            tables,
            state: RefCell::default(),
            scans: Rc::default(),
        }
    }

    /// A registry that has read no source, sharing this one's tables and what
    /// it already scanned.
    pub fn emptied(&self) -> LiteralMethodRegistry {
        LiteralMethodRegistry {
            tables: self.tables.clone(),
            state: RefCell::default(),
            scans: self.scans.clone(),
        }
    }

    pub fn tables(&self) -> &Tables {
        &self.tables
    }

    /// `dup` (`initialize_copy`): the blocked keys and names, mixins
    /// resolved, and nothing else but the scans.
    pub fn fork(&self) -> LiteralMethodRegistry {
        let blocked = self.to_set();
        let blocked_names = self.state.borrow().blocked_names.clone();
        LiteralMethodRegistry {
            tables: self.tables.clone(),
            state: RefCell::new(Scan {
                blocked,
                blocked_names,
                ..Scan::default()
            }),
            scans: self.scans.clone(),
        }
    }

    pub fn blocked(&self, method_name: &str) -> bool {
        self.resolve_mixins();
        let key = if method_name.starts_with("::") {
            method_name.to_string()
        } else {
            format!("::{method_name}")
        };
        self.state.borrow().blocked.contains(&key)
    }

    /// Whether `table`'s entry `key` still answers: neither it nor a method
    /// it depends on is blocked (`IterationIntrinsics.entry`,
    /// `LiteralIntrinsics.fold_values`, `self_independent?`).
    pub fn entry_open(&self, table: &str, key: &str) -> bool {
        if self.blocked(key) {
            return false;
        }
        let dependencies = self
            .tables
            .table(table)
            .and_then(|table| table.depends_on.get(key));
        dependencies.is_none_or(|keys| keys.iter().all(|dependency| !self.blocked(dependency)))
    }

    /// The `LiteralIntrinsics` entry for `key`, where neither it nor what it
    /// leans on is blocked.
    pub fn literal_entry(&self, key: &str) -> Option<LiteralEntry> {
        let entry = *self.tables.literal_entries.get(key)?;
        self.entry_open(LITERAL, key).then_some(entry)
    }

    /// The intrinsic table named `name`.
    pub fn table(&self, name: &str) -> Option<&Table> {
        self.tables.table(name)
    }

    /// `name_blocked?`.
    pub fn name_blocked(&self, method_name: &str) -> bool {
        self.state.borrow().blocked_names.contains(method_name)
    }

    pub fn blocked_names(&self) -> BTreeSet<String> {
        self.state.borrow().blocked_names.clone()
    }

    pub fn is_empty(&self) -> bool {
        self.resolve_mixins();
        let state = self.state.borrow();
        state.blocked.is_empty() && state.blocked_names.is_empty()
    }

    pub fn to_set(&self) -> BTreeSet<String> {
        self.resolve_mixins();
        self.state.borrow().blocked.clone()
    }

    /// `ingest_source`.
    pub fn ingest_source(&mut self, content: &[u8], path_name: &str) {
        let cached = self.scans.borrow().get(content).cloned();
        let scan = match cached {
            Some(scan) => scan,
            None => {
                let scan = Rc::new(Scanner::new(&self.tables).scan_source(content, path_name));
                self.scans
                    .borrow_mut()
                    .insert(content.to_vec(), scan.clone());
                scan
            }
        };
        let state = self.state.get_mut();
        state.blocked.extend(scan.blocked.iter().cloned());
        state
            .blocked_names
            .extend(scan.blocked_names.iter().cloned());
        state.modules.extend(scan.modules.iter().cloned());
        state
            .opaque_modules
            .extend(scan.opaque_modules.iter().cloned());
        state.mixins.extend(scan.mixins.iter().cloned());
        for (owner, names) in &scan.module_methods {
            state
                .module_methods
                .entry(owner.clone())
                .or_default()
                .extend(names.iter().cloned());
        }
    }

    /// `ingest`: a source that cannot be read taints everything.
    pub fn ingest(&mut self, path: &std::path::Path) {
        match std::fs::read(path) {
            Ok(content) => self.ingest_source(&content, &path.to_string_lossy()),
            Err(_) => {
                let mut scanner = Scanner::new(&self.tables);
                scanner.taint_all();
                let state = self.state.get_mut();
                state.blocked.extend(scanner.state.blocked);
            }
        }
    }

    /// `resolve_mixins`: an `include` or `extend` taints unless every module
    /// it names is one this index read and found inert; an inert `include`
    /// still blocks what the module writes over what the class inherits.
    fn resolve_mixins(&self) {
        let mut state = self.state.borrow_mut();
        if state.mixins.is_empty() {
            return;
        }
        let pending = std::mem::take(&mut state.mixins);
        let mut scanner = Scanner {
            tables: &self.tables,
            state: std::mem::take(&mut *state),
            singleton_side: false,
            instance_method: false,
        };
        for mixin in pending {
            let modules: Vec<Option<String>> = mixin
                .references
                .iter()
                .map(|reference| scanner.inert_mixin(reference, &mixin.nesting))
                .collect();
            if modules.is_empty() || modules.iter().any(Option::is_none) {
                scanner.taint(Some(&mixin.target));
                continue;
            }
            if !mixin.include {
                continue;
            }
            for module in modules.into_iter().flatten() {
                let names: Vec<String> = scanner
                    .state
                    .module_methods
                    .get(&module)
                    .map(|names| names.iter().cloned().collect())
                    .unwrap_or_default();
                for name in names {
                    if !self.tables.own_entry(&mixin.target, &name) {
                        scanner.block_method(&mixin.target, Some(&name), false);
                    }
                }
            }
        }
        *state = scanner.state;
    }
}

struct Scanner<'t> {
    tables: &'t Tables,
    state: Scan,
    /// Whether the body being walked is a `class << self`, where instance
    /// syntax writes singleton methods.
    singleton_side: bool,
    /// Whether it is an instance method's body, where `self` is an instance
    /// of the class written around it rather than that class.
    instance_method: bool,
}

/// The children of `node` that are nodes.
fn nodes(node: &Tree) -> impl Iterator<Item = &Tree> {
    node.children.iter().filter_map(|child| match child {
        Child::Node(tree) => Some(tree),
        _ => None,
    })
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

fn sym_at(node: &Tree, index: usize) -> Option<String> {
    match node.children.get(index) {
        Some(Child::Sym(name)) => Some(text(name)),
        _ => None,
    }
}

/// `const_name`.
fn const_name(node: Option<&Tree>) -> Reference {
    let Some(node) = node.filter(|node| node.kind == "const") else {
        return (None, false);
    };
    let name = sym_at(node, 1).unwrap_or_default();
    let Some(parent) = node.node(0) else {
        return (Some(name), false);
    };
    if parent.kind == "cbase" {
        return (Some(name), true);
    }
    match const_name(Some(parent)) {
        (Some(prefix), absolute) => (Some(format!("{prefix}::{name}")), absolute),
        (None, absolute) => (Some(name), absolute),
    }
}

/// `literal_method_name`: a `:sym` or `:str` node's text.
fn literal_method_name(node: Option<&Tree>) -> Option<String> {
    let node = node?;
    if node.kind != "sym" && node.kind != "str" {
        return None;
    }
    match node.children.first() {
        Some(Child::Sym(name) | Child::Str(name)) => Some(text(name)),
        _ => None,
    }
}

/// `literal_alias_name`.
fn literal_alias_name(node: Option<&Tree>) -> Option<String> {
    node.filter(|node| node.kind == "sym")
        .and_then(|node| sym_at(node, 0))
}

/// `core_receiver`.
fn core_receiver(node: Option<&Tree>, nesting: &[String]) -> Option<String> {
    let (name, absolute) = const_name(node);
    let name = name?;
    if !absolute && !name.contains("::") && core(&name) {
        return Some(name);
    }
    let resolved = if absolute {
        name
    } else {
        joined(nesting, &name)
    };
    core(&resolved).then_some(resolved)
}

/// `named_receiver`.
fn named_receiver(node: Option<&Tree>, nesting: &[String]) -> Option<String> {
    if let Some(core) = core_receiver(node, nesting) {
        return Some(core);
    }
    let (name, absolute) = const_name(node);
    let name = name?;
    Some(if absolute {
        name
    } else {
        joined(nesting, &name)
    })
}

fn joined(nesting: &[String], name: &str) -> String {
    let mut parts: Vec<&str> = nesting.iter().map(String::as_str).collect();
    parts.push(name);
    parts.join("::")
}

/// `call_parts`: a `send` with a literal method name read as the call it
/// dispatches.
fn call_parts(node: &Tree) -> (Option<&Tree>, String, Vec<&Tree>) {
    let receiver = node.node(0);
    let method_name = sym_at(node, 1).unwrap_or_default();
    let arguments: Vec<&Tree> = node.children.iter().skip(2).filter_map(as_node).collect();
    if !SEND_METHODS.contains(&method_name.as_str()) {
        return (receiver, method_name, arguments);
    }
    match literal_method_name(arguments.first().copied()) {
        Some(dispatched) => (receiver, dispatched, arguments[1..].to_vec()),
        None => (receiver, method_name, arguments),
    }
}

fn as_node(child: &Child) -> Option<&Tree> {
    match child {
        Child::Node(tree) => Some(tree),
        _ => None,
    }
}

/// `eval_owner`.
fn eval_owner(node: Option<&Tree>, nesting: &[String]) -> Option<String> {
    let node = node.filter(|node| node.kind == "send")?;
    let (receiver, method_name, _) = call_parts(node);
    if !EVAL_METHODS.contains(&method_name.as_str()) {
        return None;
    }
    receiver.and_then(|receiver| named_receiver(Some(receiver), nesting))
}

/// `refinement_owner`.
fn refinement_owner(node: Option<&Tree>, nesting: &[String]) -> Option<String> {
    let node = node.filter(|node| node.kind == "send")?;
    let (_, method_name, arguments) = call_parts(node);
    if method_name != "refine" {
        return None;
    }
    core_receiver(arguments.first().copied(), nesting)
}

fn split_owner(owner: &str) -> Vec<String> {
    owner.split("::").map(str::to_string).collect()
}

impl<'t> Scanner<'t> {
    fn new(tables: &'t Tables) -> Scanner<'t> {
        Scanner {
            tables,
            state: Scan::default(),
            singleton_side: false,
            instance_method: false,
        }
    }

    /// `scan_source`: a source that does not parse taints everything.
    fn scan_source(mut self, content: &[u8], path_name: &str) -> Scan {
        if std::str::from_utf8(content).is_err() {
            self.taint_all();
            return self.state;
        }
        match steep_syntax::parse(content, path_name) {
            Ok(Some(node)) => self.scan(&node, &[], None),
            Ok(None) => {}
            Err(_) => self.taint_all(),
        }
        self.state
    }

    fn block_method(&mut self, owner: &str, method_name: Option<&str>, singleton: bool) {
        let Some(method_name) = method_name else {
            return;
        };
        let key = format!(
            "::{owner}{}{method_name}",
            if singleton { "." } else { "#" }
        );
        if !singleton && !owner.is_empty() {
            self.state
                .module_methods
                .entry(owner.to_string())
                .or_default()
                .insert(method_name.to_string());
        }
        if self.tables.dispatched_names.contains(method_name) {
            if !owner.is_empty() {
                self.state.blocked.insert(key);
            }
            return;
        }
        if core(owner) && self.tables.watched(&key) {
            self.state.blocked.insert(key);
        }
    }

    /// `defs_owner`.
    fn defs_owner(
        &self,
        receiver: Option<&Tree>,
        nesting: &[String],
        forced_owner: Option<&str>,
    ) -> Option<String> {
        match receiver.map(|r| r.kind) {
            Some("self") => {
                let owner = forced_owner
                    .map(str::to_string)
                    .unwrap_or_else(|| nesting.join("::"));
                (!owner.is_empty()).then_some(owner)
            }
            Some("const") => {
                let (name, absolute) = const_name(receiver);
                let name = name?;
                Some(if absolute {
                    name
                } else {
                    joined(nesting, &name)
                })
            }
            _ => None,
        }
    }

    /// `block_method_everywhere`.
    fn block_method_everywhere(&mut self, method_name: Option<&str>) {
        let Some(method_name) = method_name else {
            return;
        };
        if self.tables.dispatched_names.contains(method_name) {
            self.state.blocked_names.insert(method_name.to_string());
        }
    }

    fn reflection_keys(&self, owner: &str) -> Vec<String> {
        if owner.is_empty() {
            return Vec::new();
        }
        let mut names: Vec<&String> = self.tables.dispatched_names.iter().collect();
        names.sort();
        names
            .into_iter()
            .flat_map(|name| [format!("::{owner}#{name}"), format!("::{owner}.{name}")])
            .collect()
    }

    fn note_hook(&mut self, owner: &str, method_name: Option<&str>) {
        if method_name.is_some_and(|name| MIXIN_HOOKS.contains(&name)) {
            self.state.opaque_modules.insert(owner.to_string());
        }
    }

    /// `note_opaque_module`.
    fn note_opaque_module(
        &mut self,
        owner: &str,
        method_name: &str,
        arguments: &[&Tree],
        target: Option<&str>,
    ) {
        let mixes_in =
            LOOKUP_MUTATORS.contains(&method_name) || HOOK_MUTATORS.contains(&method_name);
        if mixes_in && target.is_none() {
            self.state.opaque_modules.insert(owner.to_string());
            return;
        }
        let builds = METHOD_MUTATORS.contains(&method_name) || EVAL_METHODS.contains(&method_name);
        if !builds {
            return;
        }
        let name = literal_method_name(arguments.first().copied());
        if name.is_none_or(|name| MIXIN_HOOKS.contains(&name.as_str())) {
            self.state.opaque_modules.insert(owner.to_string());
        }
    }

    /// `inert_mixin`.
    fn inert_mixin(&self, reference: &Reference, nesting: &[String]) -> Option<String> {
        let (name, absolute) = reference;
        let name = name.as_ref()?;
        let candidates: Vec<String> = if *absolute {
            vec![name.clone()]
        } else {
            (0..=nesting.len())
                .rev()
                .map(|depth| joined(&nesting[..depth], name))
                .collect()
        };
        let mut found: Vec<&String> = Vec::new();
        for candidate in &candidates {
            if self.state.modules.contains(candidate) && !found.contains(&candidate) {
                found.push(candidate);
            }
        }
        match found.as_slice() {
            [only] if !self.state.opaque_modules.contains(*only) => Some((*only).clone()),
            _ => None,
        }
    }

    fn taint(&mut self, owner: Option<&str>) {
        let Some(owner) = owner else {
            return;
        };
        let keys = self.reflection_keys(owner);
        self.state.blocked.extend(keys);
        if !core(owner) {
            return;
        }
        for table in &self.tables.tables {
            if let Some(keys) = table.method_keys.get(owner) {
                self.state.blocked.extend(keys.iter().cloned());
            }
        }
    }

    fn taint_all(&mut self) {
        for owner in CORE_CLASSES {
            self.taint(Some(owner));
        }
    }

    fn scan_side(&mut self, singleton: bool, f: impl FnOnce(&mut Self)) {
        let previous = std::mem::replace(&mut self.singleton_side, singleton);
        f(self);
        self.singleton_side = previous;
    }

    fn scan_self(&mut self, instance_method: bool, f: impl FnOnce(&mut Self)) {
        let previous = std::mem::replace(&mut self.instance_method, instance_method);
        f(self);
        self.instance_method = previous;
    }

    fn owner(nesting: &[String], forced_owner: Option<&str>) -> String {
        forced_owner
            .map(str::to_string)
            .unwrap_or_else(|| nesting.join("::"))
    }

    fn scan_opt(&mut self, node: Option<&Tree>, nesting: &[String], forced_owner: Option<&str>) {
        if let Some(node) = node {
            self.scan(node, nesting, forced_owner);
        }
    }

    fn scan(&mut self, node: &Tree, nesting: &[String], forced_owner: Option<&str>) {
        match node.kind {
            "class" | "module" => {
                let (name, absolute) = const_name(node.node(0));
                let owner = match (name, absolute) {
                    (Some(name), true) => name,
                    (Some(name), false) => joined(nesting, &name),
                    (None, _) => nesting.join("::"),
                };
                let body = node.node(if node.kind == "class" { 2 } else { 1 });
                self.state.modules.insert(owner.clone());
                let nesting = split_owner(&owner);
                self.scan_side(false, |s| {
                    s.scan_self(false, |s| s.scan_opt(body, &nesting, None))
                });
            }
            "def" => {
                let owner = Self::owner(nesting, forced_owner);
                let name = sym_at(node, 0);
                self.block_method(&owner, name.as_deref(), self.singleton_side);
                self.note_hook(&owner, name.as_deref());
                let instance = !self.singleton_side;
                self.scan_self(instance, |s| {
                    s.scan_opt(node.node(2), nesting, forced_owner)
                });
            }
            "defs" => {
                let name = sym_at(node, 1);
                match self.defs_owner(node.node(0), nesting, forced_owner) {
                    Some(owner) => {
                        self.block_method(&owner, name.as_deref(), true);
                        self.note_hook(&owner, name.as_deref());
                    }
                    None => self.block_method_everywhere(name.as_deref()),
                }
                self.scan_self(false, |s| s.scan_opt(node.node(3), nesting, forced_owner));
            }
            "sclass" => {
                let singleton = node.node(0).is_some_and(|n| n.kind == "self");
                self.scan_side(singleton, |s| {
                    s.scan_opt(node.node(1), nesting, forced_owner)
                });
            }
            "block" => {
                let send = node.node(0);
                let body = node.node(2);
                if let Some(owner) = eval_owner(send, nesting) {
                    let nesting = split_owner(&owner);
                    self.scan_self(false, |s| s.scan_opt(body, &nesting, Some(&owner)));
                } else if let Some(owner) = refinement_owner(send, nesting) {
                    self.scan_opt(body, &split_owner(&owner), Some(&owner));
                } else {
                    self.scan_opt(send, nesting, forced_owner);
                    self.scan_opt(body, nesting, forced_owner);
                }
            }
            "send" => self.scan_send(node, nesting, forced_owner),
            "alias" => {
                let owner = Self::owner(nesting, forced_owner);
                if let Some(aliased) = literal_alias_name(node.node(0)) {
                    self.block_method(&owner, Some(&aliased), self.singleton_side);
                    self.note_hook(&owner, Some(&aliased));
                }
            }
            "undef" => {
                let owner = Self::owner(nesting, forced_owner);
                for name in nodes(node) {
                    let name = literal_method_name(Some(name));
                    self.block_method(&owner, name.as_deref(), self.singleton_side);
                }
            }
            _ => {
                for child in nodes(node) {
                    self.scan(child, nesting, forced_owner);
                }
            }
        }
    }

    fn scan_send(&mut self, node: &Tree, nesting: &[String], forced_owner: Option<&str>) {
        let owner = Self::owner(nesting, forced_owner);
        let (receiver, method_name, arguments) = call_parts(node);
        let target = match receiver {
            Some(receiver) => core_receiver(Some(receiver), nesting),
            None => core(&owner).then(|| owner.clone()),
        };
        let method = method_name.as_str();
        if let Some(target) = target.as_deref() {
            if LOOKUP_MUTATORS.contains(&method) {
                self.taint(Some(target));
            } else if HOOK_MUTATORS.contains(&method) {
                self.state.mixins.push(Mixin {
                    target: target.to_string(),
                    include: method == "include",
                    references: arguments.iter().map(|a| const_name(Some(a))).collect(),
                    nesting: nesting.to_vec(),
                });
            } else if EVAL_METHODS.contains(&method) {
                if !arguments.is_empty() && !(receiver.is_none() && self.instance_method) {
                    self.taint(Some(target));
                }
            } else if METHOD_MUTATORS.contains(&method) {
                if method == "define_method" || method == "alias_method" {
                    let name = literal_method_name(arguments.first().copied());
                    self.note_hook(&owner, name.as_deref());
                    match name {
                        Some(name) => self.block_method(target, Some(&name), false),
                        None => self.taint(Some(target)),
                    }
                } else if arguments.is_empty() {
                    self.taint(Some(target));
                } else {
                    for argument in &arguments {
                        match literal_method_name(Some(argument)) {
                            Some(name) => self.block_method(target, Some(&name), false),
                            None => self.taint(Some(target)),
                        }
                    }
                }
            }
        }
        self.note_opaque_module(&owner, method, &arguments, target.as_deref());
        for child in nodes(node) {
            self.scan(child, nesting, forced_owner);
        }
    }
}

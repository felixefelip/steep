//! `Project::ConstructorBindingRegistry`: the scans of every source of the
//! project merged, and the index of where the project names its memos,
//! readers and the methods that reach them (`index_uses`), with the queries
//! the checker asks of it. Built with the postconditions store empty: no
//! definition is unreached, none conditional.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use steep_types::collections::{HashMap, HashSet};

use steep_syntax::{Child, Tree};

use super::helpers::{kids, literal_text, sym_at};
use super::uses::{Analyzer, ElementNames, Mode};
use super::Sym;
use super::{analyzer, Body, Methods, NodeAt, Scan, SourceText, Use};

/// `INITIALIZERS`: what runs only on an object being built.
pub const INITIALIZERS: &[&str] = &[
    "initialize",
    "initialize_copy",
    "initialize_dup",
    "initialize_clone",
];
const MIXIN_HOOKS: &[&str] = &[
    "included",
    "extended",
    "prepended",
    "append_features",
    "extend_object",
    "prepend_features",
];
/// `HASH_STORES`: `HashMutation::STORES` by method name.
const HASH_STORES: &[&str] = &["[]=", "store"];

/// A source the registry read, kept for the walks `index_uses` makes.
struct Parsed {
    path: String,
    bytes: Vec<u8>,
    tree: Box<Tree>,
}

/// `StoringClosure`: the methods whose calls may run a store (or a method),
/// whether `initialize` is one of them, and the classes that define each.
#[derive(Clone, Debug, PartialEq)]
pub struct StoringClosure {
    pub methods: BTreeSet<Sym>,
    pub constructs: bool,
    pub owners: BTreeMap<Sym, BTreeSet<(String, bool)>>,
}

impl StoringClosure {
    fn new(owners: BTreeMap<Sym, BTreeSet<(String, bool)>>) -> StoringClosure {
        let methods = owners
            .keys()
            .filter(|name| name.as_str() != "initialize")
            .cloned()
            .collect();
        StoringClosure {
            methods,
            constructs: owners.contains_key(&Sym::new("initialize")),
            owners,
        }
    }

    /// `owners_of`: `new` runs `initialize`, on the class object.
    pub fn owners_of(&self, name: &Sym) -> BTreeSet<(String, bool)> {
        if name.as_str() == "new" {
            let initialize = self.owners.get(&Sym::new("initialize"));
            return initialize
                .map(|owners| {
                    owners
                        .iter()
                        .map(|(owner, _)| (owner.clone(), true))
                        .collect()
                })
                .unwrap_or_default();
        }
        self.owners.get(name).cloned().unwrap_or_default()
    }

    /// `reached`.
    pub fn reached<'u>(&self, calls: &'u [Use], reaching: Reaching<'_>) -> Vec<&'u Use> {
        calls
            .iter()
            .filter(|call| {
                reaching(
                    call,
                    &self.owners_of(call.called.as_ref().unwrap_or(&Sym::new(""))),
                )
            })
            .collect()
    }

    /// `made_in`: the method a call is made in, and the class it is
    /// written in.
    fn made_in(call: &Use, in_place: &dyn Fn(&Use) -> bool) -> Option<(Sym, (String, bool))> {
        if let Some((alias, singleton)) = &call.aliased {
            return Some((
                alias.clone(),
                (call.owner.clone().unwrap_or_default(), *singleton),
            ));
        }
        let (name, singleton) = match &call.enclosing {
            Some(enclosing) => (enclosing.clone(), call.singleton.unwrap_or(false)),
            None => {
                let blocks = call.blocks.as_ref().filter(|_| in_place(call))?;
                blocks.0.clone()
            }
        };
        Some((name, (call.owner.clone().unwrap_or_default(), singleton)))
    }
}

/// `EVERY_CALL`.
pub fn every_call(_call: &Use, _owners: &BTreeSet<(String, bool)>) -> bool {
    true
}

/// `EVERY_BLOCK`.
pub fn every_block(_call: &Use) -> bool {
    true
}

/// The classes a closure knows define a method, each with whether it is
/// defined on the class object.
pub type Owners = BTreeSet<(String, bool)>;

/// `reaching`: whether a call of a method of the closure may run that
/// method, given the classes that define it.
pub type Reaching<'r> = &'r dyn Fn(&Use, &Owners) -> bool;

/// A key `handed_uses` keeps per parameter: a method name and a position.
type ParameterKey = (Sym, usize);

/// `[owner, method name, body]` of a body on a class object's side.
pub type ClassSideBody = (String, Sym, Option<Body>);

#[derive(Default)]
pub struct ConstructorBindingRegistry {
    folded_evals: crate::evals_folds::Assumed,
    elements: ElementNames,
    files: Vec<Parsed>,
    pub entries: BTreeMap<String, BTreeMap<Sym, usize>>,
    pub initializers: BTreeMap<String, Vec<Option<Body>>>,
    pub methods: BTreeMap<String, Methods>,
    pub singleton_methods: BTreeMap<String, Methods>,
    pub conditional_methods: BTreeMap<String, Methods>,
    pub aliases: BTreeMap<String, BTreeMap<Sym, Sym>>,
    pub class_bodies: BTreeMap<String, usize>,
    pub mixin_bodies: BTreeMap<String, Vec<Vec<String>>>,
    pub declared: BTreeSet<String>,
    pub born_hashes: BTreeMap<String, BTreeMap<Sym, Sym>>,
    pub born_objects: BTreeMap<String, BTreeMap<Sym, Sym>>,
    pub class_body_cvars: BTreeMap<String, BTreeSet<Sym>>,
    pub class_body_ivars: BTreeMap<String, BTreeMap<Sym, bool>>,
    /// `[value node, qualified name]` by bare name, with the value itself.
    pub constant_literals: BTreeMap<Sym, (NodeAt, String)>,
    constant_values: BTreeMap<Sym, Tree>,
    pub constant_writes: BTreeMap<Sym, usize>,
    pub taken_answers: BTreeSet<Sym>,
    pub uses: Option<BTreeMap<Sym, Vec<Use>>>,
    pub reader_uses: BTreeMap<Sym, Vec<Use>>,
    pub instance_uses: BTreeMap<Sym, Vec<Use>>,
    pub hooked_instance_uses: BTreeMap<Sym, Vec<Use>>,
    pub calls: BTreeMap<Sym, Vec<Use>>,
    pub hash_memos: BTreeSet<(Sym, Sym)>,
    pub forwarded_stores: BTreeSet<Sym>,
    pub initializing: BTreeSet<Sym>,
    pub block_calls: BTreeMap<Sym, Vec<Sym>>,
    handed_by_parameter: HashMap<ParameterKey, Option<Rc<Vec<Use>>>>,
    /// `ObjectStates::CLASS_SIDE_BODIES`: `class_side_bodies` by singleton,
    /// fixed by the environment and these bindings.
    pub class_side_bodies: std::cell::RefCell<HashMap<String, Rc<[ClassSideBody]>>>,
    /// `ClassStates::NAMED_CLASSES`: `named_classes` by owner, method name
    /// and side, fixed by the environment and these bindings.
    pub named_classes: std::cell::RefCell<HashMap<(String, String, bool), BTreeSet<String>>>,
    /// `defs_named`: each `def` and `defs` of the sources, by name, with
    /// the file it is in; built once, while the files are kept.
    defs_by_name: Option<HashMap<Sym, Vec<(usize, *const Tree)>>>,
    cuts: Option<HashSet<ParameterKey>>,
    /// The postconditions' `unreached_definitions` and
    /// `conditional_definitions`, as `Owner#method` / `Owner.method`.
    unreached_definitions: BTreeSet<String>,
    conditional_definitions: BTreeSet<String>,
    /// `ReachedMethods`: the method tables of the classes that define an
    /// unreached method, without it.
    reached_methods: BTreeMap<String, Methods>,
    reached_singleton_methods: BTreeMap<String, Methods>,
}

/// `ReachedMethods#of` for each class `unreached` names a method of.
fn reached(
    table: &BTreeMap<String, Methods>,
    unreached: &BTreeSet<String>,
    separator: char,
) -> BTreeMap<String, Methods> {
    let mut result = BTreeMap::new();
    for key in unreached {
        let Some((class, _)) = key.rsplit_once(separator) else {
            continue;
        };
        if result.contains_key(class) {
            continue;
        }
        let Some(methods) = table.get(class) else {
            continue;
        };
        let kept: Methods = methods
            .iter()
            .filter(|(name, _)| {
                !unreached.contains(&format!("{class}{separator}{}", name.as_str()))
            })
            .map(|(name, bodies)| (name.clone(), bodies.clone()))
            .collect();
        if kept.len() != methods.len() {
            result.insert(class.to_string(), kept);
        }
    }
    result
}

fn sym(text: &str) -> Sym {
    Sym::new(text)
}

/// `frozen_strings?`: a `frozen_string_literal: true` among the comments
/// the file starts with.
pub(crate) fn frozen_strings(content: &[u8]) -> bool {
    let text = String::from_utf8_lossy(content);
    text.split_inclusive('\n')
        .take_while(|line| line.starts_with('#') || line.trim().is_empty())
        .any(|line| {
            let lower = line.to_ascii_lowercase();
            lower.find("frozen_string_literal:").is_some_and(|at| {
                lower[at + "frozen_string_literal:".len()..]
                    .trim_start()
                    .starts_with("true")
            })
        })
}

impl ConstructorBindingRegistry {
    pub fn new(
        folded_evals: impl Into<crate::evals_folds::Assumed>,
        elements: ElementNames,
    ) -> ConstructorBindingRegistry {
        ConstructorBindingRegistry {
            folded_evals: folded_evals.into(),
            elements,
            ..ConstructorBindingRegistry::default()
        }
    }

    /// The string evals the registry takes as folded.
    pub fn folded_evals(&self) -> &crate::evals_folds::Assumed {
        &self.folded_evals
    }

    /// `build` over the sources, in the order the project lists them.
    pub fn build(&mut self, paths: &[String]) {
        for path in paths {
            self.ingest(path);
        }
        self.index_uses();
        self.files.clear();
        self.defs_by_name = None;
    }

    /// `ingest`: a `.rb` or `.rake` file that exists.
    pub fn ingest(&mut self, path: &str) {
        let ruby = path.ends_with(".rb") || path.ends_with(".rake");
        if !ruby {
            return;
        }
        if let Ok(content) = std::fs::read(path) {
            self.ingest_source(content, path);
        }
    }

    /// `ConstructorBindingAnalyzer.scan` of a source, with the evals the
    /// registry folded; nothing for a source that does not parse.
    pub fn scan_source(&self, content: &[u8], path: &str) -> Option<super::Scan> {
        let Ok(Some(tree)) = steep_syntax::parse(content, path) else {
            return None;
        };
        let tree = steep_syntax::legacy::legacy(&tree);
        let source = SourceText::new(path, content);
        Some(analyzer::scan(
            Some(&tree),
            &self.folded_evals,
            &source,
            &self.elements,
        ))
    }

    /// `instance_uses_of`: `uses_of` for what the instance methods name.
    pub fn instance_uses_of(&self, name: &str) -> &[Use] {
        self.instance_uses
            .get(&sym(name))
            .map_or(&[], Vec::as_slice)
    }

    /// `ingest_source`: a source that does not parse is skipped.
    pub fn ingest_source(&mut self, content: Vec<u8>, path: &str) {
        let Ok(Some(tree)) = steep_syntax::parse(&content, path) else {
            return;
        };
        let tree = Box::new(steep_syntax::legacy::legacy(&tree));
        let source = SourceText::new(path, &content);
        let scan = analyzer::scan(Some(&tree), &self.folded_evals, &source, &self.elements);
        self.merge(scan);
        let (scalars, written) = crate::constants::scalars(&tree, frozen_strings(&content));
        for (name, (value, qualified)) in scalars {
            self.constant_literals
                .insert(sym(&name), (source.node_at(value), qualified));
            self.constant_values.insert(sym(&name), value.clone());
        }
        for name in written {
            *self.constant_writes.entry(sym(&name)).or_default() += 1;
        }
        taken_answers(&tree, false, &mut self.taken_answers);
        self.files.push(Parsed {
            path: path.to_string(),
            bytes: content,
            tree,
        });
        self.uses = None;
        self.handed_by_parameter.clear();
    }

    fn merge(&mut self, scan: Scan) {
        for (class, readers) in scan.readers {
            self.entries.entry(class).or_default().extend(readers);
        }
        for (class, initializers) in scan.initializers {
            self.initializers
                .entry(class)
                .or_default()
                .extend(initializers);
        }
        for (class, count) in scan.class_bodies {
            *self.class_bodies.entry(class).or_default() += count;
        }
        for (class, bodies) in scan.mixin_bodies {
            self.mixin_bodies.entry(class).or_default().extend(bodies);
        }
        self.declared.extend(scan.declared);
        for (index, scanned) in [
            (&mut self.born_hashes, scan.born_hashes),
            (&mut self.born_objects, scan.born_objects),
        ] {
            for (class, ivars) in scanned {
                let entry = index.entry(class).or_default();
                for (ivar, how) in ivars {
                    let joined = match entry.get(&ivar) {
                        Some(kept) if kept.as_str() == "ivasgn" || how.as_str() == "ivasgn" => {
                            sym("ivasgn")
                        }
                        Some(_) => sym("or_asgn"),
                        None => how,
                    };
                    entry.insert(ivar, joined);
                }
            }
        }
        merge_bodies(&mut self.methods, scan.methods);
        merge_bodies(&mut self.singleton_methods, scan.singleton_methods);
        merge_bodies(&mut self.conditional_methods, scan.conditional_methods);
        for (class, aliases) in scan.aliases {
            self.aliases.entry(class).or_default().extend(aliases);
        }
        for (class, cvars) in scan.class_body_cvars {
            self.class_body_cvars
                .entry(class)
                .or_default()
                .extend(cvars);
        }
        for (class, ivars) in scan.class_body_ivars {
            let entry = self.class_body_ivars.entry(class).or_default();
            for (ivar, literal) in ivars {
                let kept = entry.get(&ivar).copied();
                entry.insert(ivar, kept.map_or(literal, |kept| kept && literal));
            }
        }
    }

    // -------------------------------------------------------- the index ----

    fn index_uses(&mut self) {
        let mut names: BTreeSet<Sym> = BTreeSet::new();
        for methods in self.singleton_methods.values() {
            for (name, bodies) in methods {
                for body in bodies.iter().flatten() {
                    if let Some(memo) = &body.memo {
                        names.insert(name.clone());
                        names.insert(memo.ivar.clone());
                    }
                    if name.as_str() == "inherited" {
                        names.extend(
                            body.param_births
                                .iter()
                                .flat_map(|births| births.keys().cloned()),
                        );
                    }
                }
            }
        }
        let hashes = self.hash_memo_pairs();
        for (name, ivar) in &hashes {
            names.insert(name.clone());
            names.insert(ivar.clone());
        }
        for ivars in self.born_objects.values() {
            names.extend(ivars.keys().cloned());
        }
        for (class, methods) in &self.methods {
            names.extend(accumulated_names(methods));
            let initializers = self
                .initializers
                .get(class)
                .map(Vec::as_slice)
                .unwrap_or_default();
            names.extend(bound_names(initializers, methods));
        }
        names.extend(self.keyed_memo_names());
        names.extend(
            self.cvar_writes_of(None)
                .into_iter()
                .filter_map(|(_, name, _)| name),
        );
        let uses = self.uses_by_name(names.clone(), Mode::Uses);
        self.uses = Some(uses);
        let readers: BTreeSet<Sym> = self.reader_names().difference(&names).cloned().collect();
        self.reader_uses = self.uses_by_name(readers, Mode::Uses);
        let instance_names = instance_names(&self.methods);
        self.instance_uses = self.uses_by_name(instance_names, Mode::InstanceUses);
        let hooked: BTreeSet<Sym> = self.hooked_births("hash").into_iter().collect();
        self.hooked_instance_uses = self.uses_by_name(hooked, Mode::InstanceUses);
        let called: BTreeSet<Sym> = self
            .keyed_memo_names()
            .union(&self.ivar_using_names())
            .cloned()
            .collect();
        self.index_calls(called, true);
        self.hash_memos = hashes.iter().cloned().collect();
        self.forwarded_stores = self.compute_forwarded_stores();
        self.scan_closures(&hashes);
        self.initializing = self.initializing_methods();
        self.index_block_calls();
    }

    fn walk_files<T>(&self, mut f: impl FnMut(&SourceText<'_>, &Tree) -> T) -> Vec<T> {
        self.files
            .iter()
            .map(|file| {
                let source = SourceText::new(&file.path, &file.bytes);
                f(&source, &file.tree)
            })
            .collect()
    }

    /// `uses_by_name`: a method a use forwards is used where it is called.
    fn uses_by_name(&mut self, mut names: BTreeSet<Sym>, mode: Mode) -> BTreeMap<Sym, Vec<Use>> {
        let mut found: BTreeMap<Sym, Vec<Use>> = BTreeMap::new();
        let mut indexed: BTreeSet<Sym> = BTreeSet::new();
        while !names.is_empty() {
            indexed.extend(names.iter().cloned());
            let wanted: HashSet<Sym> = names.iter().cloned().collect();
            let per_file = self.walk_files(|source, tree| {
                Analyzer::new(
                    wanted.clone(),
                    &self.folded_evals,
                    mode,
                    source,
                    &self.elements,
                )
                .uses(Some(tree))
            });
            for uses in per_file {
                for (name, list) in uses {
                    found.entry(name).or_default().extend(list);
                }
            }
            for list in found.values_mut() {
                let mut taken = std::mem::take(list);
                self.hand_on(&mut taken, &HashSet::default());
                *list = taken;
            }
            let mut forwarders = BTreeSet::new();
            for list in found.values() {
                for each in list {
                    each_forwarder(each, &mut forwarders);
                }
            }
            names = forwarders.difference(&indexed).cloned().collect();
        }
        found
    }

    /// `hand_on`: fills each `handed_to` with what every body of a method of
    /// that name does with that parameter.
    fn hand_on(&mut self, uses: &mut [Use], handing: &HashSet<ParameterKey>) {
        for each in uses.iter_mut() {
            if let Some(value) = each.value.as_mut() {
                self.hand_on(value, handing);
            }
            let Some((method, index)) = each.handed_to.clone() else {
                continue;
            };
            if each.handed.is_some() {
                continue;
            }
            each.handed = self.handed_uses(method, index, handing);
        }
    }

    fn handed_uses(
        &mut self,
        method: Sym,
        index: usize,
        handing: &HashSet<ParameterKey>,
    ) -> Option<Rc<Vec<Use>>> {
        let key = (method.clone(), index);
        if let Some(kept) = self.handed_by_parameter.get(&key) {
            return kept.clone();
        }
        if handing.contains(&key) {
            if let Some(cuts) = self.cuts.as_mut() {
                cuts.insert(key);
            }
            return Some(Rc::new(Vec::new()));
        }
        let outer = self.cuts.replace(HashSet::default());
        let mut inner_handing = handing.clone();
        inner_handing.insert(key.clone());
        let uses = self
            .parameter_handed_uses(&method, index, &inner_handing)
            .map(Rc::new);
        let mut cuts = self.cuts.take().unwrap_or_default();
        cuts.remove(&key);
        self.cuts = outer.map(|mut outer| {
            outer.extend(cuts.iter().cloned());
            outer
        });
        if cuts.is_empty() {
            self.handed_by_parameter.insert(key, uses.clone());
        }
        uses
    }

    fn parameter_handed_uses(
        &mut self,
        method: &Sym,
        index: usize,
        handing: &HashSet<ParameterKey>,
    ) -> Option<Vec<Use>> {
        let per_def: Vec<Option<Vec<Use>>> = {
            if self.defs_by_name.is_none() {
                let mut by_name: HashMap<Sym, Vec<(usize, *const Tree)>> = HashMap::default();
                for (index, file) in self.files.iter().enumerate() {
                    collect_all_defs(&file.tree, index, &mut by_name);
                }
                self.defs_by_name = Some(by_name);
            }
            let defs = self
                .defs_by_name
                .as_ref()
                .and_then(|by_name| by_name.get(method))
                .cloned()
                .unwrap_or_default();
            let empty = crate::evals_folds::Assumed::default();
            let elements = &self.elements;
            let mut found = Vec::new();
            for (file_index, def) in defs {
                let file = &self.files[file_index];
                let source = SourceText::new(&file.path, &file.bytes);
                // SAFETY: `def` is a node of `file.tree`, a box the registry
                // keeps, unmoved, until `build` clears the files and this
                // index with them.
                let def = unsafe { &*def };
                found.push(
                    Analyzer::new(HashSet::default(), &empty, Mode::Uses, &source, elements)
                        .parameter_uses(def, index),
                );
            }
            found
        };
        if per_def.is_empty() {
            return None;
        }
        let mut all = Vec::new();
        for uses in per_def {
            let mut uses = uses?;
            self.hand_on(&mut uses, handing);
            all.extend(uses);
        }
        Some(all)
    }

    /// `ClassMemoAnalyzer.index_calls`: the calls of each of `names` not yet
    /// indexed; with `callers`, of each method that makes one, and so on.
    fn index_calls(&mut self, names: BTreeSet<Sym>, callers: bool) {
        let mut names = names;
        loop {
            let unscanned: BTreeSet<Sym> = names
                .iter()
                .filter(|name| !self.calls.contains_key(*name))
                .cloned()
                .collect();
            if unscanned.is_empty() {
                return;
            }
            for name in &unscanned {
                self.calls.insert(name.clone(), Vec::new());
            }
            let wanted: HashSet<Sym> = unscanned.iter().cloned().collect();
            let per_file = self.walk_files(|source, tree| {
                Analyzer::new(
                    wanted.clone(),
                    &self.folded_evals,
                    Mode::Calls,
                    source,
                    &self.elements,
                )
                .uses(Some(tree))
            });
            for found in per_file {
                for (name, list) in found {
                    self.calls.entry(name).or_default().extend(list);
                }
            }
            names = if callers {
                unscanned
                    .iter()
                    .flat_map(|name| self.calls[name].iter())
                    .filter_map(|call| {
                        call.enclosing
                            .clone()
                            .or_else(|| call.blocks.as_ref().map(|b| b.0 .0.clone()))
                    })
                    .collect()
            } else {
                BTreeSet::new()
            };
        }
    }

    /// `calls_named`: every call of one of `names`, each looked for once.
    fn calls_named(&mut self, names: &[Sym]) -> Vec<Use> {
        self.index_calls(names.iter().cloned().collect(), false);
        names
            .iter()
            .flat_map(|name| self.calls.get(name).cloned().unwrap_or_default())
            .collect()
    }

    fn index_block_calls(&mut self) {
        let yielders: BTreeSet<Sym> = self.yielding_methods().into_iter().collect();
        let mut found: BTreeMap<Sym, Vec<Sym>> = BTreeMap::new();
        for file in &self.files {
            block_calls(Some(&file.tree), &yielders, &file.bytes, &mut found);
        }
        self.block_calls = found;
    }

    fn reader_names(&self) -> BTreeSet<Sym> {
        self.methods
            .values()
            .flat_map(|methods| {
                methods
                    .iter()
                    .filter(|(_, bodies)| {
                        bodies
                            .iter()
                            .any(|b| b.as_ref().is_some_and(|b| b.returns.is_some()))
                    })
                    .map(|(name, _)| name.clone())
            })
            .collect()
    }

    fn scan_closures(&mut self, hashes: &[(Sym, Sym)]) {
        for (memo, ivar) in hashes {
            self.closure_of_stores(memo, ivar, None, &every_call, &every_block);
        }
        let mut names: Vec<Sym> = Vec::new();
        for name in self
            .memoizing_methods()
            .into_iter()
            .chain(self.yielding_methods())
            .chain(self.rewriting_methods(hashes))
        {
            if !names.contains(&name) {
                names.push(name);
            }
        }
        for name in names {
            let owners =
                BTreeMap::from([(name.clone(), self.owners_of(&name).into_iter().collect())]);
            self.closure_of_calls(owners, &every_call, &every_block);
        }
        let forwarded = self.forwarded_stores.clone();
        for ivar in self.born_object_ivars() {
            self.closure_of_stores(&ivar, &ivar, Some(&forwarded), &every_call, &every_block);
        }
    }

    pub fn born_object_ivars(&self) -> Vec<Sym> {
        let mut found: Vec<Sym> = Vec::new();
        for ivar in self
            .born_objects
            .values()
            .flat_map(|ivars| ivars.keys().cloned())
            .chain(self.hooked_births("object"))
        {
            if !found.contains(&ivar) {
                found.push(ivar);
            }
        }
        found
    }

    fn rewriting_methods(&self, hashes: &[(Sym, Sym)]) -> Vec<Sym> {
        let mut found: Vec<Sym> = Vec::new();
        for methods in self.singleton_methods.values() {
            for (name, bodies) in methods {
                let rewrites = bodies.iter().flatten().any(|body| {
                    body.writes
                        .iter()
                        .any(|ivar| hashes.iter().any(|(_, held)| held == ivar))
                });
                if rewrites && !found.contains(name) {
                    found.push(name.clone());
                }
            }
        }
        found
    }

    fn yielding_methods(&self) -> Vec<Sym> {
        let mut found: Vec<Sym> = Vec::new();
        for list in self.uses.iter().flat_map(|uses| uses.values()) {
            for each in list {
                if each.is("yielded") {
                    if let Some(called) = &each.called {
                        if !found.contains(called) {
                            found.push(called.clone());
                        }
                    }
                }
            }
        }
        found
    }

    fn memoizing_methods(&self) -> Vec<Sym> {
        let mut found: Vec<Sym> = Vec::new();
        for table in [&self.methods, &self.singleton_methods] {
            for methods in table.values() {
                for (name, bodies) in methods {
                    if bodies.iter().flatten().any(|body| body.memoizes.is_some())
                        && !found.contains(name)
                    {
                        found.push(name.clone());
                    }
                }
            }
        }
        found
    }

    fn compute_forwarded_stores(&self) -> BTreeSet<Sym> {
        let mut stores: BTreeSet<Sym> = HASH_STORES.iter().map(|name| sym(name)).collect();
        for methods in self.methods.values() {
            for (name, bodies) in methods {
                if bodies
                    .iter()
                    .flatten()
                    .any(|body| body.stores_element.is_some() || body.block_super.is_some())
                {
                    stores.insert(name.clone());
                }
            }
        }
        stores
    }

    /// `initializing_methods`: the methods every call of which is made on
    /// `self` by one of `INITIALIZERS`, or by another such method.
    fn initializing_methods(&mut self) -> BTreeSet<Sym> {
        let mut reached: BTreeSet<Sym> = BTreeSet::new();
        let copies = self.methods.values().flat_map(|methods| {
            INITIALIZERS
                .iter()
                .flat_map(move |name| methods.get(&sym(name)).into_iter().flatten())
        });
        let mut sends: Vec<Sym> = self
            .initializers
            .values()
            .flatten()
            .chain(copies)
            .flat_map(|body| body.iter().flat_map(|b| b.self_sends.iter().cloned()))
            .collect();
        while !sends.is_empty() {
            let names: BTreeSet<Sym> = sends
                .iter()
                .filter(|name| !reached.contains(*name) && !INITIALIZERS.contains(&name.as_str()))
                .cloned()
                .collect();
            reached.extend(names.iter().cloned());
            sends = self
                .methods
                .values()
                .flat_map(|methods| {
                    names
                        .iter()
                        .flat_map(move |name| methods.get(name).into_iter().flatten())
                })
                .flat_map(|body| body.iter().flat_map(|b| b.self_sends.iter().cloned()))
                .collect();
        }
        let calls: BTreeMap<Sym, Vec<Use>> = reached
            .iter()
            .map(|name| (name.clone(), self.calls_named(std::slice::from_ref(name))))
            .collect();
        loop {
            let kept: BTreeSet<Sym> = reached
                .iter()
                .filter(|name| {
                    calls[*name].iter().all(|call| {
                        self.literal_receiver(call)
                            || (call.on_self == Some(true)
                                && call.singleton != Some(true)
                                && call.enclosing.as_ref().is_some_and(|enclosing| {
                                    INITIALIZERS.contains(&enclosing.as_str())
                                        || reached.contains(enclosing)
                                }))
                    })
                })
                .cloned()
                .collect();
            if kept == reached {
                return kept;
            }
            reached = kept;
        }
    }

    /// `literal_receiver?`: a call on a plain `Hash` or `Array`.
    fn literal_receiver(&self, call: &Use) -> bool {
        if !(call.singleton == Some(true) || call.enclosing.is_none()) {
            return literal_writes_receiver(call, &self.methods, None);
        }
        class_object_receiver(call, &self.singleton_methods, &self.class_body_ivars, None)
    }

    fn ivar_using_names(&self) -> BTreeSet<Sym> {
        self.methods
            .values()
            .flat_map(|methods| {
                methods
                    .iter()
                    .filter(|(_, bodies)| {
                        bodies
                            .iter()
                            .flatten()
                            .any(|body| !(body.writes.is_empty() && body.ivar_uses.is_empty()))
                    })
                    .map(|(name, _)| name.clone())
            })
            .filter(|name| !INITIALIZERS.contains(&name.as_str()))
            .collect()
    }

    /// `hash_memos`, in the order the tables give them.
    fn hash_memo_pairs(&self) -> Vec<(Sym, Sym)> {
        let mut pairs: Vec<(Sym, Sym)> = Vec::new();
        for methods in self.singleton_methods.values() {
            for (name, bodies) in methods {
                for body in bodies.iter().flatten() {
                    if let Some(hash) = &body.memoized_hash {
                        pairs.push((name.clone(), hash.clone()));
                    }
                }
            }
        }
        for ivar in self
            .born_hashes
            .values()
            .flat_map(|ivars| ivars.keys().cloned())
            .chain(self.hooked_births("hash"))
        {
            pairs.push((ivar.clone(), ivar));
        }
        let mut unique: Vec<(Sym, Sym)> = Vec::new();
        for pair in pairs {
            if !unique.contains(&pair) {
                unique.push(pair);
            }
        }
        unique
    }

    /// `HookedBirths.of`: the ivars an `inherited` hook sets on the subclass,
    /// to `kind` (`hash` or `object`).
    fn hooked_births(&self, kind: &str) -> Vec<Sym> {
        let tables = [&self.methods, &self.singleton_methods];
        let bodies_named = |name: &Sym| -> Vec<&Body> {
            tables
                .iter()
                .flat_map(|table| {
                    table
                        .values()
                        .flat_map(|methods| methods.get(name).into_iter().flatten().flatten())
                })
                .collect()
        };
        let hooks = bodies_named(&sym("inherited"));
        let mut born: Vec<Sym> = hooks
            .iter()
            .flat_map(|body| {
                body.param_births
                    .iter()
                    .flatten()
                    .filter(|(_, how)| how.as_str() == kind)
                    .map(|(ivar, _)| ivar.clone())
            })
            .collect();
        if kind != "hash" {
            return born;
        }
        let mut called: Vec<Sym> = Vec::new();
        let mut pending: std::collections::VecDeque<Sym> = hooks
            .iter()
            .flat_map(|body| body.param_sends.iter().flatten().cloned())
            .collect();
        while let Some(name) = pending.pop_front() {
            if !called.contains(&name) {
                called.push(name.clone());
                pending.extend(
                    bodies_named(&name)
                        .iter()
                        .flat_map(|body| body.self_sends.iter().cloned()),
                );
            }
        }
        for name in &called {
            born.extend(
                bodies_named(name)
                    .iter()
                    .flat_map(|body| body.hash_births.iter().flatten().cloned()),
            );
        }
        born
    }

    fn stores_into(&self, memo: &Sym, ivar: &Sym, names: Option<&BTreeSet<Sym>>) -> Vec<Use> {
        let uses = self.uses.as_ref();
        let wanted = |called: &Option<Sym>| match (names, called) {
            (Some(names), Some(called)) => names.contains(called),
            (None, Some(called)) => HASH_STORES.contains(&called.as_str()),
            _ => false,
        };
        [memo, ivar]
            .into_iter()
            .flat_map(|name| {
                uses.and_then(|uses| uses.get(name))
                    .cloned()
                    .unwrap_or_default()
            })
            .chain(
                self.hooked_instance_uses
                    .get(ivar)
                    .cloned()
                    .unwrap_or_default(),
            )
            .filter(|each| wanted(&each.called))
            .collect()
    }

    /// `closure_of_stores`: `None` where a store may run from code no method
    /// name stands for.
    fn closure_of_stores(
        &mut self,
        memo: &Sym,
        ivar: &Sym,
        names: Option<&BTreeSet<Sym>>,
        reaching: Reaching<'_>,
        in_place: &dyn Fn(&Use) -> bool,
    ) -> Option<StoringClosure> {
        let stores: Vec<Use> = self
            .stores_into(memo, ivar, names)
            .into_iter()
            .filter(|each| !each.is("statement"))
            .collect();
        let mut owners: BTreeMap<Sym, BTreeSet<(String, bool)>> = BTreeMap::new();
        for store in &stores {
            let made_in = match &store.within {
                Some(within) => Some((
                    within.clone(),
                    (store.owner.clone().unwrap_or_default(), true),
                )),
                None => StoringClosure::made_in(store, in_place),
            };
            let (name, owner) = made_in?;
            owners.entry(name).or_default().insert(owner);
        }
        self.closure_of_calls(owners, reaching, in_place)
    }

    /// `StoringClosure.grow`.
    fn closure_of_calls(
        &mut self,
        mut owners: BTreeMap<Sym, BTreeSet<(String, bool)>>,
        reaching: Reaching<'_>,
        in_place: &dyn Fn(&Use) -> bool,
    ) -> Option<StoringClosure> {
        let mut escaped = false;
        loop {
            let closure = StoringClosure::new(owners.clone());
            let mut wanted: Vec<Sym> = owners.keys().cloned().collect();
            if closure.constructs && !wanted.contains(&sym("new")) {
                wanted.push(sym("new"));
            }
            let named = self.calls_named(&wanted);
            let (escapes, others): (Vec<Use>, Vec<Use>) = named
                .into_iter()
                .partition(|call| call.is("escape") && call.aliased.is_none());
            let calls = closure.reached(&others, reaching);
            let made_in: Vec<Option<(Sym, (String, bool))>> = calls
                .iter()
                .map(|call| StoringClosure::made_in(call, in_place))
                .collect();
            escaped = escaped
                || !closure.reached(&escapes, reaching).is_empty()
                || calls
                    .iter()
                    .zip(&made_in)
                    .any(|(call, made)| !(call.in_class_body == Some(true) || made.is_some()));
            let grown: Vec<(Sym, (String, bool))> = made_in
                .into_iter()
                .flatten()
                .filter(|(name, method)| {
                    !owners.get(name).is_some_and(|known| known.contains(method))
                })
                .collect();
            if grown.is_empty() {
                return (!escaped).then_some(closure);
            }
            for (name, owner) in grown {
                owners.entry(name).or_default().insert(owner);
            }
        }
    }

    // -------------------------------------------------------- the queries ----

    /// `keyed_memo_names`.
    pub fn keyed_memo_names(&self) -> BTreeSet<Sym> {
        let keyed: Vec<&Methods> = self
            .methods
            .values()
            .filter(|methods| {
                methods.values().any(|bodies| {
                    bodies
                        .iter()
                        .flatten()
                        .any(|body| body.keyed_memo.is_some())
                })
            })
            .collect();
        if keyed.is_empty() {
            return BTreeSet::new();
        }
        let mut names: BTreeSet<Sym> = keyed
            .iter()
            .flat_map(|methods| methods.keys().cloned())
            .collect();
        names.insert(sym("new"));
        names.insert(sym("allocate"));
        names
    }

    /// `owners_of`: the classes that define `method_name`, on their instances
    /// or on the class object.
    pub fn owners_of(&self, method_name: &Sym) -> Vec<(String, bool)> {
        [(&self.methods, false), (&self.singleton_methods, true)]
            .into_iter()
            .flat_map(|(table, singleton)| {
                table
                    .iter()
                    .filter(|(_, methods)| methods.contains_key(method_name))
                    .map(move |(class, _)| (class.clone(), singleton))
            })
            .collect()
    }

    /// `ClassVariableWrites.of`.
    pub fn cvar_writes_of(
        &self,
        cvars: Option<&BTreeSet<Sym>>,
    ) -> Vec<(String, Option<Sym>, bool)> {
        let names = |written: &BTreeSet<Sym>| match cvars {
            Some(cvars) => !written.is_disjoint(cvars),
            None => !written.is_empty(),
        };
        let mut found = Vec::new();
        for table in [&self.methods, &self.singleton_methods] {
            for (class, methods) in table {
                for (name, bodies) in methods {
                    for body in bodies.iter().flatten() {
                        if names(&body.cvar_writes) {
                            found.push((class.clone(), Some(name.clone()), false));
                        }
                        if names(&body.cvar_memos) {
                            found.push((class.clone(), Some(name.clone()), true));
                        }
                    }
                }
            }
        }
        for (class, written) in &self.class_body_cvars {
            if names(written) {
                found.push((class.clone(), None, false));
            }
        }
        found
    }

    /// `methods_of`, with no definition unreached.
    /// `initializers_for`: every `initialize` the project defines for the
    /// class, `None` for one it cannot read. No definition is unreached
    /// with no postconditions recorded.
    pub fn initializers_for(&self, class_name: &str) -> &[Option<Body>] {
        let name = class_name.trim_start_matches("::");
        if self.unreached(&format!("{name}#initialize")) {
            return &[];
        }
        self.initializers.get(name).map_or(&[], Vec::as_slice)
    }

    /// `unreached?`.
    pub fn unreached(&self, key: &str) -> bool {
        self.unreached_definitions.contains(key)
    }

    /// `conditional?`.
    pub fn conditional(&self, owner: &str, method_name: &str, singleton: bool) -> bool {
        let separator = if singleton { "." } else { "#" };
        self.conditional_definitions.contains(&format!(
            "{}{separator}{method_name}",
            owner.trim_start_matches("::")
        ))
    }

    pub fn methods_of(&self, class_name: &str) -> Option<&Methods> {
        let name = class_name.trim_start_matches("::");
        self.reached_methods
            .get(name)
            .or_else(|| self.methods.get(name))
    }

    pub fn singleton_method_bodies(&self, class_name: &str) -> Option<&Methods> {
        let name = class_name.trim_start_matches("::");
        self.reached_singleton_methods
            .get(name)
            .or_else(|| self.singleton_methods.get(name))
    }

    /// The postconditions' definitions no class body reaches, or reaches
    /// only on some branch.
    pub fn set_definitions(&mut self, unreached: BTreeSet<String>, conditional: BTreeSet<String>) {
        self.reached_methods = reached(&self.methods, &unreached, '#');
        self.reached_singleton_methods = reached(&self.singleton_methods, &unreached, '.');
        self.unreached_definitions = unreached;
        self.conditional_definitions = conditional;
    }

    /// `defines_any?([name])`: some class of the project defines `name`.
    pub fn defines_any(&self, name: &str) -> bool {
        let name = sym(name);
        self.methods
            .values()
            .any(|methods| methods.contains_key(&name))
    }

    /// `defines?`.
    pub fn defines(&self, class_name: &str, method_name: &str, singleton: bool) -> bool {
        let methods = if singleton {
            self.singleton_method_bodies(class_name)
        } else {
            self.methods_of(class_name)
        };
        methods.is_some_and(|methods| methods.contains_key(&sym(method_name)))
    }

    /// `inert?`: a module the project writes whose bodies run nothing, and
    /// which defines no hook.
    pub fn inert(&self, name: &str) -> bool {
        self.declared.contains(name)
            && self.class_bodies.get(name).copied().unwrap_or(0) == 0
            && !self.mixin_bodies.contains_key(name)
            && !MIXIN_HOOKS
                .iter()
                .any(|hook| self.defines(name, hook, true))
    }

    /// `storing_closure`.
    pub fn storing_closure(
        &mut self,
        memo: &Sym,
        ivar: &Sym,
        reaching: Reaching<'_>,
        in_place: &dyn Fn(&Use) -> bool,
    ) -> Option<StoringClosure> {
        if !self.hash_memos.contains(&(memo.clone(), ivar.clone())) {
            return None;
        }
        self.closure_of_stores(memo, ivar, None, reaching, in_place)
    }

    /// `forwarded_storing_closure`.
    pub fn forwarded_storing_closure(
        &mut self,
        ivar: &Sym,
        reaching: Reaching<'_>,
        in_place: &dyn Fn(&Use) -> bool,
    ) -> Option<StoringClosure> {
        if !self.born_object_ivars().contains(ivar) {
            return None;
        }
        let forwarded = self.forwarded_stores.clone();
        self.closure_of_stores(ivar, ivar, Some(&forwarded), reaching, in_place)
    }

    /// `running_closure`.
    pub fn running_closure(
        &mut self,
        method_name: &Sym,
        reaching: Reaching<'_>,
        in_place: &dyn Fn(&Use) -> bool,
    ) -> Option<StoringClosure> {
        let owners = BTreeMap::from([(
            method_name.clone(),
            self.owners_of(method_name).into_iter().collect(),
        )]);
        self.closure_of_calls(owners, reaching, in_place)
    }

    /// `class_body_storing`: the class methods that store into the hash,
    /// where every store is made by a class body on its own class.
    pub fn class_body_storing(
        &mut self,
        memo: &Sym,
        ivar: &Sym,
        reaching: Reaching<'_>,
        in_place: &dyn Fn(&Use) -> bool,
    ) -> Option<BTreeSet<Sym>> {
        let closure = self.storing_closure(memo, ivar, reaching, in_place)?;
        if closure.constructs {
            return None;
        }
        let methods: Vec<Sym> = closure.methods.iter().cloned().collect();
        let calls = self.calls_named(&methods);
        let all = closure.reached(&calls, reaching).iter().all(|call| {
            call.is("statement")
                || call
                    .within
                    .as_ref()
                    .is_some_and(|within| closure.methods.contains(within))
        });
        all.then_some(closure.methods)
    }

    /// `initializing?`.
    pub fn initializing(&self, name: &Sym) -> bool {
        self.initializing.contains(name)
    }

    /// `class_bodies`: how many `class`/`module` bodies the project writes
    /// for the class that run code, a mixin counted where it runs any.
    pub fn class_body_count(&self, class_name: &str) -> usize {
        let name = class_name.trim_start_matches("::");
        self.class_bodies.get(name).copied().unwrap_or(0)
            + self.mixin_bodies.get(name).map_or(0, |mixins| {
                mixins
                    .iter()
                    .filter(|names| names.iter().all(|mixed| !self.inert(mixed)))
                    .count()
            })
    }

    /// `answer_taken?`: a call of `name` anywhere in the project may take
    /// what it answers.
    pub fn answer_taken(&self, name: &str) -> bool {
        self.taken_answers.contains(&sym(name))
    }

    /// `uses_of`: every place the project names `name`, as `index_uses`
    /// found them. Nothing before the registry is built.
    pub fn uses_of(&self, name: &str) -> &[Use] {
        self.uses
            .as_ref()
            .and_then(|uses| uses.get(&sym(name)))
            .map_or(&[], Vec::as_slice)
    }

    /// `every_use_of`: `uses_of`, or the uses of a reader it does not index.
    pub fn every_use_of(&self, name: &str) -> &[Use] {
        if let Some(uses) = self.uses.as_ref().and_then(|uses| uses.get(&sym(name))) {
            return uses;
        }
        self.reader_uses.get(&sym(name)).map_or(&[], Vec::as_slice)
    }

    /// `calls_of`: every call the project makes of `name`.
    pub fn calls_of(&self, name: &str) -> &[Use] {
        self.calls.get(&sym(name)).map_or(&[], Vec::as_slice)
    }

    /// `used_name?`.
    pub fn used_name(&self, name: &str) -> bool {
        let name = sym(name);
        self.uses
            .as_ref()
            .is_some_and(|uses| uses.contains_key(&name))
            || self.calls.contains_key(&name)
    }

    /// `possible_bodies`: each body `methods_of` lists, with those defined
    /// in a branch of the class body read as written, where every body it
    /// could not read is one of those.
    pub fn possible_bodies(&self, class_name: &str) -> Vec<(Sym, Vec<Option<Body>>)> {
        let empty = Methods::new();
        let conditional = self
            .conditional_methods
            .get(class_name.trim_start_matches("::"))
            .unwrap_or(&empty);
        let Some(methods) = self.methods_of(class_name) else {
            return Vec::new();
        };
        methods
            .iter()
            .map(|(name, bodies)| {
                let read = conditional.get(name).map_or(&[][..], Vec::as_slice);
                let unread = bodies.iter().filter(|body| body.is_none()).count();
                let bodies = if unread == read.len() {
                    bodies
                        .iter()
                        .flatten()
                        .cloned()
                        .map(Some)
                        .chain(read.iter().cloned())
                        .collect()
                } else {
                    bodies.clone()
                };
                (name.clone(), bodies)
            })
            .collect()
    }

    /// `aliased`: the method `class_name#method_name` copies, where it is
    /// an alias its class body makes.
    pub fn aliased(&self, class_name: &str, method_name: &str) -> Option<&Sym> {
        self.aliases
            .get(class_name.trim_start_matches("::"))?
            .get(&sym(method_name))
    }

    /// The name of the body `class_name#method_name` runs: the one its class
    /// body copies under that name, where that is all the name stands for.
    pub fn copied(&self, class_name: &str, method_name: &str) -> String {
        let mut name = method_name.to_string();
        let mut seen = BTreeSet::new();
        while seen.insert(name.clone()) && self.definitions_of(class_name, &name) == 1 {
            match self.aliased(class_name, &name) {
                Some(copied) => name = copied.as_str().to_string(),
                None => break,
            }
        }
        name
    }

    /// Whether `class_name` defines `method_name` once.
    pub fn sole_body(&self, class_name: &str, method_name: &str) -> bool {
        self.definitions_of(class_name, method_name) == 1
    }

    fn definitions_of(&self, class_name: &str, method_name: &str) -> usize {
        self.methods_of(class_name)
            .and_then(|methods| methods.get(&sym(method_name)))
            .map_or(0, Vec::len)
    }

    /// `literal_receiver?`, with the classes that may share an ivar with
    /// the call's (`RunsWhileBuilt.related_to`).
    pub fn literal_receiver_related(&self, call: &Use, related: &dyn Fn(&str) -> bool) -> bool {
        if !(call.singleton == Some(true) || call.enclosing.is_none()) {
            return literal_writes_receiver(call, &self.methods, Some(related));
        }
        class_object_receiver(
            call,
            &self.singleton_methods,
            &self.class_body_ivars,
            Some(related),
        )
    }

    /// `replayed_everywhere?`.
    pub fn replayed_everywhere(&self, name: &Sym) -> bool {
        self.block_calls
            .get(name)
            .is_none_or(|kinds| kinds.iter().all(|kind| kind.as_str() != "other"))
    }

    /// `may_call?`.
    pub fn may_call(&self, name: &Sym) -> bool {
        self.calls.get(name).is_none_or(|calls| !calls.is_empty())
    }

    /// The method names `ElementReads` answers for.
    pub fn element_names(&self) -> &ElementNames {
        &self.elements
    }

    /// `used_names`.
    pub fn used_names(&self) -> BTreeSet<Sym> {
        let mut names: BTreeSet<Sym> = self
            .uses
            .iter()
            .flat_map(|uses| uses.keys().cloned())
            .collect();
        names.extend(self.reader_uses.keys().cloned());
        names.extend(self.calls.keys().cloned());
        names
    }

    /// `constant_literal`: the value node and qualified name of a constant
    /// the project writes once.
    pub fn constant_literal(&self, name: &Sym) -> Option<(&Tree, &str)> {
        if self.constant_writes.get(name) != Some(&1) {
            return None;
        }
        let (_, qualified) = self.constant_literals.get(name)?;
        Some((self.constant_values.get(name)?, qualified))
    }
}

fn merge_bodies(index: &mut BTreeMap<String, Methods>, scanned: BTreeMap<String, Methods>) {
    for (class, methods) in scanned {
        let entry = index.entry(class).or_default();
        for (name, bodies) in methods {
            entry.entry(name).or_default().extend(bodies);
        }
    }
}

/// `accumulated_names`: the ivars a class's methods start as `[]`, and the
/// readers that hand them out.
fn accumulated_names(methods: &Methods) -> Vec<Sym> {
    let ivars: BTreeSet<Sym> = methods
        .values()
        .flatten()
        .flatten()
        .flat_map(|body| body.empties.iter().cloned())
        .collect();
    let mut names: Vec<Sym> = ivars.iter().cloned().collect();
    names.extend(readers(methods, &ivars));
    names
}

/// `bound_names`.
fn bound_names(initializers: &[Option<Body>], methods: &Methods) -> Vec<Sym> {
    let ivars: BTreeSet<Sym> = initializers
        .iter()
        .flatten()
        .flat_map(|body| body.bindings.keys().cloned())
        .collect();
    readers(methods, &ivars)
}

fn readers(methods: &Methods, ivars: &BTreeSet<Sym>) -> Vec<Sym> {
    methods
        .iter()
        .filter(|(_, bodies)| {
            bodies.iter().flatten().any(|body| {
                body.returns
                    .as_ref()
                    .is_some_and(|ivar| ivars.contains(ivar))
            })
        })
        .map(|(name, _)| name.clone())
        .collect()
}

fn each_forwarder(each: &Use, out: &mut BTreeSet<Sym>) {
    if let Some(forwarded_by) = &each.forwarded_by {
        out.insert(forwarded_by.clone());
    }
    for nested in each
        .value
        .iter()
        .flatten()
        .chain(each.handed.iter().flat_map(|handed| handed.iter()))
    {
        each_forwarder(nested, out);
    }
}

/// `collect_defs`: every `def` and `defs` under `node`, by name.
fn collect_all_defs(
    node: &Tree,
    file: usize,
    by_name: &mut HashMap<Sym, Vec<(usize, *const Tree)>>,
) {
    let named = match node.kind {
        "def" => sym_at(node, 0),
        "defs" => sym_at(node, 1),
        _ => None,
    };
    if let Some(name) = named {
        by_name
            .entry(name)
            .or_default()
            .push((file, node as *const Tree));
    }
    for child in kids(node) {
        collect_all_defs(child, file, by_name);
    }
}

/// `LiteralWrites.instance_names`.
fn instance_names(methods: &BTreeMap<String, Methods>) -> BTreeSet<Sym> {
    let bodies: Vec<&Body> = methods
        .values()
        .flat_map(|by_name| by_name.values().flatten().flatten())
        .collect();
    let ivars: BTreeSet<Sym> = bodies
        .iter()
        .flat_map(|body| {
            body.literal_writes
                .iter()
                .flatten()
                .cloned()
                .chain(body.memoized_hash.clone())
        })
        .collect();
    let mut names = ivars.clone();
    for by_name in methods.values() {
        for (name, each) in by_name {
            let held = each.iter().any(|body| {
                body.as_ref()
                    .and_then(|body| body.memoizes.as_ref().or(body.returns.as_ref()))
                    .is_some_and(|ivar| ivars.contains(ivar))
            });
            if held {
                names.insert(name.clone());
            }
        }
    }
    names
}

/// `LiteralWrites.receiver?`.
fn literal_writes_receiver(
    call: &Use,
    methods: &BTreeMap<String, Methods>,
    related: Option<&dyn Fn(&str) -> bool>,
) -> bool {
    let Some(ivar) = &call.on_ivar else {
        return false;
    };
    let called = call.called.clone().unwrap_or_default();
    if ["Hash", "Array"]
        .iter()
        .any(|name| methods.get(*name).is_some_and(|m| m.contains_key(&called)))
    {
        return false;
    }
    methods.iter().all(|(class_name, by_name)| {
        by_name.values().all(|bodies| {
            bodies.iter().all(|body| {
                body.as_ref().is_some_and(|body| {
                    !body.writes.contains(ivar)
                        || body
                            .literal_writes
                            .as_ref()
                            .is_some_and(|w| w.contains(ivar))
                })
            })
        }) || related.is_some_and(|related| !related(class_name))
    })
}

/// `LiteralWrites.class_object_receiver?`.
fn class_object_receiver(
    call: &Use,
    singleton_methods: &BTreeMap<String, Methods>,
    class_bodies: &BTreeMap<String, BTreeMap<Sym, bool>>,
    related: Option<&dyn Fn(&str) -> bool>,
) -> bool {
    let Some(ivar) = &call.on_ivar else {
        return false;
    };
    let relates = |class_name: &str| related.is_none_or(|related| related(class_name));
    let bodies: Vec<&BTreeMap<Sym, bool>> = class_bodies
        .iter()
        .filter(|(class_name, ivars)| ivars.contains_key(ivar) && relates(class_name))
        .map(|(_, ivars)| ivars)
        .collect();
    let literal = !bodies.is_empty()
        || singleton_methods.iter().any(|(class_name, by_name)| {
            relates(class_name)
                && by_name.values().any(|each| {
                    each.iter().any(|body| {
                        body.as_ref().is_some_and(|b| {
                            b.literal_writes.as_ref().is_some_and(|w| w.contains(ivar))
                        })
                    })
                })
        });
    literal
        && bodies.iter().all(|ivars| ivars[ivar])
        && literal_writes_receiver(call, singleton_methods, related)
}

/// `TypeInference::TakenAnswers.of`: the names the project takes the answer
/// of, called where a value is used, or written as a symbol or string.
fn taken_answers(node: &Tree, taken_value: bool, taken: &mut BTreeSet<Sym>) {
    if matches!(node.kind, "sym" | "str") {
        if let Some(text) = literal_text(node) {
            taken.insert(Sym::new(text));
            return;
        }
    }
    if taken_value && matches!(node.kind, "send" | "csend") {
        if let Some(name) = sym_at(node, 1) {
            taken.insert(name);
        }
    }
    let children: Vec<(Option<&Tree>, bool)> = {
        fn as_node(child: &Child) -> Option<&Tree> {
            match child {
                Child::Node(tree) => Some(tree),
                _ => None,
            }
        }
        let all: Vec<&Child> = node.children.iter().collect();
        match node.kind {
            "begin" | "kwbegin" => all
                .iter()
                .enumerate()
                .map(|(i, c)| (as_node(c), i == all.len() - 1 && taken_value))
                .collect(),
            "if" => all
                .iter()
                .enumerate()
                .map(|(i, c)| (as_node(c), if i == 0 { true } else { taken_value }))
                .collect(),
            "def" => {
                let initializer =
                    sym_at(node, 0).is_some_and(|n| INITIALIZERS.contains(&n.as_str()));
                vec![(node.node(1), true), (node.node(2), !initializer)]
            }
            "class" | "module" | "sclass" => all
                .iter()
                .enumerate()
                .map(|(i, c)| (as_node(c), i + 1 < all.len()))
                .collect(),
            _ => all.iter().map(|c| (as_node(c), true)).collect(),
        }
    };
    for (child, value) in children {
        if let Some(child) = child {
            taken_answers(child, value, taken);
        }
    }
}

// ------------------------------------------------------------ block_calls ----

/// `ClassMemoAnalyzer.block_calls`: how each call of one of `names` is
/// made, `replayed` with a closed block, `blockless`, or `other`.
fn block_calls(
    node: Option<&Tree>,
    names: &BTreeSet<Sym>,
    source: &[u8],
    found: &mut BTreeMap<Sym, Vec<Sym>>,
) {
    let Some(node) = node else { return };
    if node.kind == "alias" {
        return block_calls(node.node(1), names, source, found);
    }
    if super::helpers::lambda_body(node) {
        if let Some(send) = node.node(0) {
            if let Some(name) = sym_at(send, 1).filter(|name| names.contains(name)) {
                let named = send
                    .node(0)
                    .is_none_or(|r| matches!(r.kind, "self" | "const"));
                let kind = if named && replayable(node, source) {
                    "replayed"
                } else {
                    "other"
                };
                found.entry(name).or_default().push(sym(kind));
                for child in send.children.iter().skip(2) {
                    if let Child::Node(child) = child {
                        block_calls(Some(child), names, source, found);
                    }
                }
                for child in node.children.iter().skip(1) {
                    if let Child::Node(child) = child {
                        block_calls(Some(child), names, source, found);
                    }
                }
                return;
            }
        }
    }
    if matches!(node.kind, "send" | "csend") {
        if let Some(name) = sym_at(node, 1).filter(|name| names.contains(name)) {
            let passes_block = super::helpers::arguments(node)
                .iter()
                .any(|a| a.kind == "block_pass");
            found.entry(name).or_default().push(sym(if passes_block {
                "other"
            } else {
                "blockless"
            }));
        }
    } else if matches!(node.kind, "sym" | "str") {
        if let Some(name) = literal_text(node)
            .map(Sym::new)
            .filter(|name| names.contains(name))
        {
            found.entry(name).or_default().push(sym("other"));
        }
    }
    for child in kids(node) {
        block_calls(Some(child), names, source, found);
    }
}

/// `Yields.replayable?`.
fn replayable(block: &Tree, source: &[u8]) -> bool {
    crate::yields::closed_params(block, source).is_some_and(|names| names.len() == 1)
}

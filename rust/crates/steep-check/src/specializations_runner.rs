//! `Specializations::Runner`: each method's return per argument tuple,
//! found by checking each body under the tuples its call sites supply,
//! generation after generation, until nothing changes.

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::io::Write;
use std::rc::Rc;
use steep_types::collections::{HashMap, HashSet};

use indexmap::IndexMap;

use steep_rbs::constant_resolver::ConstantResolver;
use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use crate::arguments::{Arguments, ParamDefault};
use crate::builder::Builder;
use crate::collector::{self, BlockFact};
use crate::construction::{Construction, FileSource, Typing};
use crate::local_assignments::expression_begin;
use crate::specializations::{
    Demand, Exit, Kept, KeptDefs, KeptKey, Live, NodeKey, Reader, Reads, RunState, Store, Value,
};
use crate::type_text::to_s;
use crate::types::Steep;

/// `WIDEN_AFTER`.
mod call_site_unions;
mod file_states;
mod harvested_methods;
mod receivers;
pub use receivers::Record;
mod string_evals;
mod writer;
mod written_locals;

use call_site_unions::SiteReader;
use file_states::{FileStates, States, TopLevel};
use harvested_methods::HarvestedMethods;
pub use writer::{dump, dump_defined_methods, dump_string_evals};

const WIDEN_AFTER: usize = 3;
/// `LITERAL_WIDTH`.
const LITERAL_WIDTH: usize = 64;
/// `STATE_WIDTH`.
const STATE_WIDTH: usize = 8192;

/// What a check reads besides its file, its typing and the specializations
/// store.
pub struct CheckEnv<'c, 'a> {
    pub resolver: &'c RefCell<ConstantResolver>,
    pub folder: &'c RefCell<dyn crate::literal::Folder + 'a>,
    pub registry: &'c crate::literal_method_registry::LiteralMethodRegistry,
    pub bindings: &'c RefCell<crate::constructor_bindings::registry::ConstructorBindingRegistry>,
    pub descendants: &'c crate::reflection::DescendantIndex,
    pub postconditions: &'c crate::postconditions::Store,
    pub contracts: &'c crate::contracts::Store,
    pub registries: &'c crate::registries::Registries,
    pub callbacks: &'c crate::callbacks::Store,
    pub underscore_casts: bool,
}

/// A source of the target, by its path relative to the project.
pub struct File<'f> {
    pub path: String,
    pub source: &'f FileSource<'f>,
}

type Tuples = Vec<(String, Vec<Arguments>)>;
type Found = Vec<(String, Vec<(String, TypeId)>)>;
/// What a generation's specialized checks found of the receivers in each
/// body, one per tuple.
type Received = IndexMap<String, Vec<receivers::Found>>;
/// `Collector.defaults`: by position and by name.
type Defaults = (Vec<(usize, ParamDefault)>, Vec<(String, ParamDefault)>);

/// What the Runner found, for the writer.
#[derive(Default)]
pub struct Output {
    /// `methods`: each entry the sidecar keeps, written.
    pub methods: Vec<(String, Vec<(String, crate::postconditions::Raw)>)>,
    pub declarations: Vec<(String, String)>,
    pub selves: Vec<(String, Vec<String>)>,
    /// `receivers`: by site, relative to the project.
    pub receivers: Vec<(String, Vec<String>)>,
    /// `unrecorded_receivers`: by site, relative to the project.
    pub unrecorded_receivers: Vec<(String, String)>,
    pub exits: Vec<(String, Vec<(String, crate::postconditions::Raw)>)>,
    pub loaded: WrittenClasses,
    /// `HarvestedMethods#signatures`: each method a block was found to
    /// define, as `[params, returns, block site]`.
    pub defined_methods: Vec<(String, [String; 3])>,
    /// `@evals`: by call site, relative to the project, what a writer's
    /// call writes there, `None` for a hole.
    pub evals: Vec<(String, Vec<Option<crate::evals::Chunk>>)>,
    pub folds: crate::evals_folds::Folds,
    /// `entering`: by path, the files whose top level starts with any.
    pub entering: Vec<(String, WrittenClasses)>,
}

/// `Specializations.sidecar_classes`: each class's ivars, written.
pub type WrittenClasses = Vec<(String, Vec<(String, crate::postconditions::Raw)>)>;

/// A check the run keeps, to read its typing again.
struct Checked {
    file: usize,
    typing: RefCell<Typing>,
    active: Vec<(NodeKey, Arguments)>,
    /// Each active body's tuple as its call sites supplied it, before the
    /// definition's defaults.
    supplied: Vec<Arguments>,
    kept_defs: Option<KeptDefs>,
    reads: RefCell<Reads>,
    /// Whether the store may demand an exit: not in `collect`'s checks.
    demands: bool,
}

/// What a demanded check came to: its exit, its return and the tuples its
/// call sites supply, `None` where the check failed.
type DemandRead = Option<(Option<Exit>, Option<TypeId>, Tuples)>;
/// A specialized check kept: the bodies it substituted, the questions it
/// asked and what it came to.
type KeptCheck = (Vec<(NodeKey, Arguments)>, Rc<Reads>, Outcome);

pub struct Runner<'c, 'a> {
    env: CheckEnv<'c, 'a>,
    files: Vec<File<'c>>,
    store: &'c Store,
    state: RefCell<RunState>,
    file_states: RefCell<FileStates>,
    /// `@record`: the receivers of the calls naming a reader.
    record: RefCell<receivers::Record>,
    /// `ConstructorBindingRegistry#used_names`: the readers whose receivers
    /// the record keeps.
    used_names: std::cell::OnceCell<BTreeSet<String>>,
    trace: Option<RefCell<Box<dyn Write + 'c>>>,
    project_dir: String,
    /// `definitions`: each method's file and `def`, in the order found.
    definitions: RefCell<Vec<(String, (usize, *const Tree))>>,
    /// `@sites`' facts: what each body this generation's `collect` read so
    /// far does with its block.
    facts: RefCell<Vec<(String, BlockFact)>>,
    /// The methods whose answer, for any call, has `untyped` for an arm.
    open_answers: RefCell<HashSet<String>>,
    /// The methods with a literal for a parameter's default, but for an
    /// `initialize`, which is read as the `.new` it runs in.
    defaulted: RefCell<HashSet<String>>,
    /// `@sites.unread`, memoized the first time a check asks for it.
    unread: RefCell<Option<BTreeSet<String>>>,
    demanding: RefCell<HashSet<(String, String)>>,
    /// `@growth`: the generations in which each key took a new tuple.
    growth: RefCell<Vec<(String, BTreeSet<usize>)>>,
    demanded_exits: RefCell<Vec<(String, String)>>,
    demanded_sites: RefCell<Tuples>,
    /// `@checks`: what each specialized check came to, by the bodies it
    /// substituted, with the questions it asked.
    checks: RefCell<Vec<KeptCheck>>,
    /// `@demands`: what each demanded check came to, likewise.
    demands: RefCell<HashMap<String, (Rc<Reads>, DemandRead)>>,
    /// `@harvested`: the methods `define_method` blocks were found to be.
    harvested: RefCell<HarvestedMethods>,
    /// `HarvestedMethods`' `@rounds` and `@checks`.
    harvest_kept: RefCell<harvested_methods::HarvestKept>,
    /// `@definers`: the methods that define methods with `define_method`.
    definers: RefCell<BTreeSet<String>>,
    /// `locations`: the sites each call of a writer or a definer is made
    /// at, by the arguments it passes there.
    locations: RefCell<Locations>,
    /// `writers`: the methods that write code with a string eval, a
    /// `const_set` or an `include`.
    writers: RefCell<BTreeSet<String>>,
    /// `@evals`: by call site, what a writer's call writes there.
    evals: RefCell<Vec<(String, Vec<Option<crate::evals::Chunk>>)>>,
    folds: RefCell<crate::evals_folds::Folds>,
}

/// `locations`: by method, the sites each set of arguments is passed at.
type Locations = Vec<(String, Vec<(Arguments, Vec<String>)>)>;

fn push_unique(list: &mut Vec<Arguments>, arguments: Arguments, steep: &mut Steep) -> bool {
    if arguments.position_in(list, steep).is_some() {
        return false;
    }
    list.push(arguments);
    true
}

fn same_nodes(a: &[(NodeKey, Arguments)], b: &[(NodeKey, Arguments)], steep: &mut Steep) -> bool {
    a.len() == b.len()
        && a.iter().all(|(key, arguments)| {
            b.iter()
                .any(|(known, other)| known == key && arguments.same(other, steep))
        })
}

fn entry<'v, V: Default>(list: &'v mut Vec<(String, V)>, key: &str) -> &'v mut V {
    let index = match list.iter().position(|(known, _)| known == key) {
        Some(index) => index,
        None => {
            list.push((key.to_string(), V::default()));
            list.len() - 1
        }
    };
    &mut list[index].1
}

fn get<'v, V>(list: &'v [(String, V)], key: &str) -> Option<&'v V> {
    list.iter().find(|(known, _)| known == key).map(|(_, v)| v)
}

fn quote(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

impl<'c, 'a> Runner<'c, 'a> {
    pub fn new(
        env: CheckEnv<'c, 'a>,
        files: Vec<File<'c>>,
        store: &'c Store,
        record: Record,
        project_dir: &str,
        trace: Option<Box<dyn Write + 'c>>,
    ) -> Runner<'c, 'a> {
        Runner {
            env,
            files,
            store,
            state: RefCell::new(RunState::default()),
            file_states: RefCell::new(FileStates::default()),
            record: RefCell::new(record),
            used_names: std::cell::OnceCell::new(),
            trace: trace.map(RefCell::new),
            project_dir: format!("{}/", project_dir.trim_end_matches('/')),
            definitions: RefCell::new(Vec::new()),
            facts: RefCell::new(Vec::new()),
            open_answers: RefCell::new(HashSet::default()),
            defaulted: RefCell::new(HashSet::default()),
            unread: RefCell::new(None),
            demanding: RefCell::new(HashSet::default()),
            growth: RefCell::new(Vec::new()),
            demanded_exits: RefCell::new(Vec::new()),
            demanded_sites: RefCell::new(Vec::new()),
            checks: RefCell::new(Vec::new()),
            demands: RefCell::new(HashMap::default()),
            harvested: RefCell::new(HarvestedMethods::default()),
            harvest_kept: RefCell::new(harvested_methods::HarvestKept::default()),
            definers: RefCell::new(BTreeSet::new()),
            locations: RefCell::new(Vec::new()),
            writers: RefCell::new(BTreeSet::new()),
            evals: RefCell::new(Vec::new()),
            folds: RefCell::new(crate::evals_folds::Folds::default()),
        }
    }

    /// The receivers recorded, which the run of the next target adds to.
    pub fn into_record(self) -> Record {
        self.record.into_inner()
    }

    fn used_names(&self) -> &BTreeSet<String> {
        self.used_names.get_or_init(|| {
            let bindings = self.env.bindings.borrow();
            bindings
                .used_names()
                .into_iter()
                .map(|name| name.as_str().to_string())
                .collect()
        })
    }

    /// `Receivers::Record#receivers`, as the run's store reads them.
    fn publish_receivers(&self) {
        let receivers = self.record.borrow().receivers.clone();
        self.state.borrow_mut().receivers = receivers.into_iter().collect();
    }

    /// `@sites.unread`: the keys whose body cannot read what its block
    /// returns, from the facts read when it was first asked for.
    fn is_unread(&self, key: &str) -> bool {
        if self.unread.borrow().is_none() {
            *self.unread.borrow_mut() = Some(collector::unread(&self.facts.borrow()));
        }
        self.unread
            .borrow()
            .as_ref()
            .is_some_and(|unread| unread.contains(key))
    }

    /// What a check that reads its sites only for the trace takes as
    /// `unread`, without asking for it.
    fn unread_so_far(&self) -> BTreeSet<String> {
        self.unread.borrow().clone().unwrap_or_default()
    }

    fn traced(&self, line: &str) {
        if let Some(trace) = &self.trace {
            writeln!(trace.borrow_mut(), "{line}").expect("the trace");
        }
    }

    fn relative(&self, text: &str) -> String {
        text.replace(&self.project_dir, "")
    }

    fn definition(&self, key: &str) -> Option<(usize, *const Tree)> {
        get(&self.definitions.borrow(), key).copied()
    }

    /// `Source::OnlyDefs`: the `def`s kept for bodies at `offsets`, and the
    /// ones enclosing them.
    fn kept_defs(&self, file: usize, offsets: &[u32]) -> Option<KeptDefs> {
        if offsets.is_empty() {
            return None;
        }
        let harvested = self.harvested.borrow();
        let mut positions = offsets.to_vec();
        positions.extend(
            offsets
                .iter()
                .filter_map(|&offset| harvested.kept_def(file, offset)),
        );
        let tree = self.files[file].source.tree;
        let mut offsets = HashSet::default();
        enclosing_defs(tree, &positions, &mut Vec::new(), &mut offsets);
        keep_nested_defs(tree, false, &mut offsets);
        Some(KeptDefs { tree, offsets })
    }

    /// `Runner#type_check` of the file at `file`, under `active`, handing
    /// the construction to `read` once the file is checked. A check at the
    /// run's top level (`file_check`), not one a demanded exit nests in,
    /// keeps the class exits it leaves.
    fn check<R>(
        &self,
        builder: &mut Builder<'a>,
        file: usize,
        top: bool,
        demands: bool,
        active: Vec<(NodeKey, Arguments, Arguments)>,
        read: impl FnOnce(&mut Construction, &Checked) -> Res<R>,
    ) -> Res<(Checked, Option<R>)> {
        let supplied = active
            .iter()
            .map(|(_, _, supplied)| supplied.clone())
            .collect();
        let active: Vec<(NodeKey, Arguments)> = active
            .into_iter()
            .map(|(key, with, _)| (key, with))
            .collect();
        let path = &self.files[file].source.path;
        let offsets: Vec<u32> = active
            .iter()
            .filter(|(key, _)| key.path == *path)
            .map(|(key, _)| key.offset)
            .collect();
        let checked = Checked {
            file,
            typing: RefCell::new(Typing::default()),
            kept_defs: self.kept_defs(file, &offsets),
            active,
            supplied,
            reads: RefCell::new(Reads::default()),
            demands,
        };
        let outcome = self.with_construction(builder, &checked, |construction| {
            let tree = construction.source.tree;
            let (context, _) = construction.file_context(tree, &self.files[file].path)?;
            let (_, left) = construction.synthesize(&context, tree, None, false)?;
            let entered = states_of(context.env.class_states.clone());
            let left = states_of(left.env.class_states.clone());
            let typing = construction.typing.borrow();
            let observed = observed(construction.builder, &typing, &entered, &left);
            let started_loaded = typing.started_loaded();
            drop(typing);
            construction.specializations.record_classes(
                &self.files[file].path,
                &observed,
                started_loaded,
                &mut construction.builder.factory,
            )?;
            Ok((entered, left, observed))
        });
        let read = match outcome {
            Ok((entered, left, observed)) => {
                let read = self.with_construction(builder, &checked, |c| read(c, &checked))?;
                if top {
                    let typing = checked.typing.borrow();
                    let mut state = self.state.borrow_mut();
                    for (name, ivars) in typing.class_exits() {
                        state.class_exits.insert(name.clone(), ivars.clone());
                    }
                    let loaded = states_of(state.loaded.iter().cloned());
                    let top_level = TopLevel {
                        entered,
                        left,
                        loaded,
                        observed,
                        defined: typing.defined_classes().clone(),
                        coded: typing.coded_classes().clone(),
                    };
                    self.file_states.borrow_mut().record(
                        &self.files[file].path,
                        top_level,
                        checked.kept_defs.is_none(),
                    );
                }
                Some(read)
            }
            Err(error) if error.starts_with(crate::construction::UNSUPPORTED) => return Err(error),
            Err(error) => {
                self.traced(&format!("! {}", quote(&error)));
                None
            }
        };
        Ok((checked, read))
    }

    fn with_construction<R>(
        &self,
        builder: &mut Builder<'a>,
        checked: &Checked,
        f: impl FnOnce(&mut Construction) -> Res<R>,
    ) -> Res<R> {
        let reader = Reader::with_live(
            self.store,
            Live {
                state: &self.state,
                active: checked.active.clone(),
                kept_defs: checked.kept_defs.clone(),
                demand: checked.demands.then_some(self as &dyn Demand),
                reads: Some(&checked.reads),
                file: Some(checked.file),
            },
        );
        builder.push_bounds(0, Vec::new());
        let mut construction = Construction {
            builder: &mut *builder,
            resolver: self.env.resolver,
            folder: self.env.folder,
            registry: self.env.registry,
            bindings: self.env.bindings,
            descendants: self.env.descendants,
            postconditions: self.env.postconditions,
            specializations: &reader,
            contracts: self.env.contracts,
            registries: self.env.registries,
            callbacks: self.env.callbacks,
            source: self.files[checked.file].source,
            typing: &checked.typing,
            underscore_casts: self.env.underscore_casts,
        };
        let result = f(&mut construction);
        builder.pop_bounds(0);
        result
    }

    /// What one check of a file came to, as the trace writes it and the
    /// Runner reads it: each substituted body's return and exit, and the
    /// tuples its call sites supply.
    /// `Checks#outcome_of` for a body of the round whose `def` another one
    /// substituted: what that def returns and leaves in this check, under
    /// the arguments its own call sites passed.
    fn shadowed_outcome(
        &self,
        c: &mut Construction,
        checked: &Checked,
        node_key: &NodeKey,
        supplied: &Arguments,
        outcome: &mut Outcome,
    ) -> Res<()> {
        let file = &self.files[checked.file];
        let definitions = collector::definitions(file.source.tree, &file.source.annotations);
        let def_node = match &node_key.harvested {
            Some(key) => self.definition(key).map(|(_, block)| block),
            None => definitions
                .iter()
                .find(|(_, node)| expression_begin(unsafe { &**node }) == Some(node_key.offset))
                .map(|&(_, node)| node),
        };
        let Some(def_node) = def_node else {
            return Ok(());
        };
        // SAFETY: a node of the checked tree.
        let def_node = unsafe { &*def_node };
        let returned = self.returned_type(c, def_node, &node_key.key)?;
        let found = receivers::collect(c, def_node, self.used_names(), &mut IndexMap::new());
        outcome.receivers.push((node_key.key.clone(), found));
        outcome.returns.push((node_key.key.clone(), returned));
        let exit = c.typing.borrow().exit_ivars_of(def_node).cloned();
        if exit_kept(&c.builder.factory.steep, supplied, exit.as_ref()) {
            outcome.exits.push((node_key.key.clone(), exit));
        }
        Ok(())
    }

    fn outcome(&self, c: &mut Construction, checked: &Checked, asks: bool) -> Res<Outcome> {
        let file = &self.files[checked.file];
        let whole = checked.kept_defs.is_none();
        self.traced(&format!(
            "C {} {}",
            quote(&file.path),
            if whole { "whole" } else { "pruned" }
        ));
        let definitions = collector::definitions(file.source.tree, &file.source.annotations);
        let mut outcome = Outcome::default();
        for ((node_key, checked_arguments), arguments) in
            checked.active.iter().zip(&checked.supplied)
        {
            if node_key.path != file.source.path {
                continue;
            }
            let key = node_key.harvested.clone().or_else(|| {
                definitions
                    .iter()
                    .find(|(_, node)| expression_begin(unsafe { &**node }) == Some(node_key.offset))
                    .map(|(key, _)| key.clone())
            });
            let Some(key) = key else { continue };
            let steep = &c.builder.factory.steep;
            let offset = file.source.char_offset(node_key.offset);
            self.traced(&format!(
                "A {} {} {}",
                offset,
                quote(&self.relative(&key)),
                quote(&self.relative(&checked_arguments.key(steep)))
            ));
            let def_node = match &node_key.harvested {
                Some(key) => self.definition(key).map(|(_, block)| block),
                None => definitions
                    .iter()
                    .find(|(_, node)| expression_begin(unsafe { &**node }) == Some(node_key.offset))
                    .map(|&(_, node)| node),
            };
            let Some(def_node) = def_node else { continue };
            // SAFETY: a node of the checked tree.
            let def_node = unsafe { &*def_node };
            let traced = node_key.harvested.is_none();
            let returned = self.returned_type(c, def_node, &node_key.key)?;
            let found = receivers::collect(c, def_node, self.used_names(), &mut IndexMap::new());
            outcome.receivers.push((node_key.key.clone(), found));
            if traced {
                let shown = if key == node_key.key {
                    returned
                } else {
                    self.returned_type(c, def_node, &key)?
                };
                let steep = &mut c.builder.factory.steep;
                self.traced(&format!(
                    "R {} {}",
                    offset,
                    shown.map_or("-".to_string(), |ty| quote(&to_s(steep, ty)))
                ));
            }
            let steep = &mut c.builder.factory.steep;
            let exit = c.typing.borrow().exit_ivars_of(def_node).cloned();
            if let Some(exit) = exit.as_ref().filter(|_| traced) {
                let written = raw_json(&sidecar_exit(steep, exit));
                self.traced(&format!("E {offset} {written}"));
            }
            outcome.returns.push((node_key.key.clone(), returned));
            if exit_kept(steep, arguments, exit.as_ref()) {
                outcome.exits.push((node_key.key.clone(), exit));
            }
        }
        let so_far = self.unread_so_far();
        let sites = if asks {
            c.call_sites(&|key| self.specializes_bare(key), &|key| {
                self.is_unread(key)
            })?
        } else {
            c.call_sites(&|key| self.specializes_bare(key), &|key| {
                so_far.contains(key)
            })?
        };
        let traced_sites = if self.trace.is_some() && self.unread_so_far() != so_far {
            Some(c.call_sites(&|key| self.specializes_bare(key), &|key| {
                so_far.contains(key)
            })?)
        } else {
            None
        };
        let steep = &c.builder.factory.steep;
        for (key, tuples) in traced_sites.as_ref().unwrap_or(&sites) {
            for arguments in tuples {
                self.traced(&format!(
                    "S {} {}",
                    quote(&self.relative(key)),
                    quote(&self.relative(&arguments.key(steep)))
                ));
            }
        }
        for (name, ivars) in c.typing.borrow().class_exits() {
            for (ivar, ty) in ivars {
                let text = ty.map_or(String::new(), |ty| to_s(steep, ty));
                self.traced(&format!(
                    "X {} {} {}",
                    quote(name),
                    quote(ivar),
                    quote(&text)
                ));
            }
        }
        self.traced(".");
        outcome.sites = sites;
        outcome.class_exits = c.typing.borrow().class_exits().clone();
        Ok(outcome)
    }

    /// `returned_type`: what an `initialize` builds, or what a body returns.
    fn returned_type(
        &self,
        c: &mut Construction,
        def_node: &Tree,
        key: &str,
    ) -> Res<Option<TypeId>> {
        if collector::constructor(key, def_node) {
            let typing = c.typing.borrow();
            let Some(exit) = typing.exit_ivars_of(def_node) else {
                return Ok(None);
            };
            if exit.ivars.is_empty() {
                return Ok(None);
            }
            let mut ivars = Vec::new();
            for (name, value) in &exit.ivars {
                match value {
                    Value::Type(ty) => ivars.push((name.clone(), *ty)),
                    Value::Unrepresentable => {
                        return Err(format!(
                            "{} an unrepresentable constructed state",
                            crate::construction::UNSUPPORTED
                        ))
                    }
                }
            }
            drop(typing);
            let back = c.instance(&format!("::{}", key.trim_end_matches(".new")));
            return Ok(Some(crate::types::object_state(
                &mut c.builder.factory.steep,
                back,
                None,
                ivars,
            )));
        }
        Ok(self.known_answer(c, def_node, key))
    }

    /// `body_type`, and where what the body answers for any call has
    /// `untyped` for an arm, the arms this call takes even if one is that.
    fn known_answer(&self, c: &mut Construction, def_node: &Tree, key: &str) -> Option<TypeId> {
        if !self.open_answers.borrow().contains(key) {
            return body_type(c, def_node);
        }
        let types = end_types(c, def_node)?;
        Some(c.builder.factory.steep.union(&types))
    }

    /// `Runner#run` for one target: the entries found, the declarations and
    /// the `self`s they run on, and the exits.
    pub fn run(&self, builder: &mut Builder<'a>) -> Res<Output> {
        self.find_writers();
        self.find_definers();
        let (baselines, callees, typings) = self.collect(builder)?;
        let framing = SiteReader::new(&typings, &callees, self.definitions.borrow().clone(), false);
        let mut tuples = self.collect_tuples(builder, &typings, &framing)?;
        let mut output = Output::default();
        if tuples.is_empty() {
            let defined = self.harvest_defines(builder)?;
            self.adopt_harvested(&defined, &mut Vec::new(), &mut builder.factory.steep);
            output.defined_methods = self.signatures(&[]);
            self.harvest_evals(builder)?;
            self.write_evals(&mut output);
            self.write_loads(builder, &mut output);
            return Ok(output);
        }
        let mut found: Found = Vec::new();
        let mut widened: HashSet<(String, String)> = HashSet::default();
        let mut seen: HashSet<String> = HashSet::default();
        let mut generation = 0usize;
        self.growth.borrow_mut().clear();
        let mut changes: HashMap<(String, String), usize> = HashMap::default();
        loop {
            self.state.borrow_mut().demanded.clear();
            let exits_before = self.exits_snapshot(builder);
            {
                let demanded: Vec<(String, String)> = self.demanded_exits.borrow().clone();
                let mut state = self.state.borrow_mut();
                for (key, argument_key) in demanded {
                    state.store_exit(&key, &argument_key, None);
                }
            }
            let (discovered, mut revealed, received) =
                self.specialize(builder, &found, &baselines, &tuples)?;
            let moved = self.record.borrow_mut().adopt(received);
            if moved {
                self.publish_receivers();
                self.state.borrow_mut().kept.clear();
            }
            self.set_typed(&found);
            let defined = self.harvest_defines(builder)?;
            let defining =
                self.adopt_harvested(&defined, &mut revealed, &mut builder.factory.steep);
            let discovered = self.settle(
                builder,
                &found,
                discovered,
                &baselines,
                &mut widened,
                &mut changes,
            );
            let grown = self.grow(builder, &tuples, &revealed, generation);
            for (key, entries) in &discovered {
                for (argument_key, ty) in entries {
                    let steep = &builder.factory.steep;
                    self.traced(&format!(
                        "F {} {} {}",
                        quote(&self.relative(key)),
                        quote(&self.relative(argument_key)),
                        quote(&to_s(steep, *ty))
                    ));
                }
            }
            self.traced("G");
            let exits_after = self.exits_snapshot(builder);
            let stale = self.file_states.borrow().stale_paths();
            if !moved
                && defining.is_empty()
                && same_found(&discovered, &found, &mut builder.factory.steep)
                && same_tuples(&grown, &tuples, &mut builder.factory.steep)
                && exits_before == exits_after
                && stale.is_empty()
            {
                found = discovered;
                if !self.publish_written_locals(builder, &callees, &found)? {
                    break;
                }
                tuples = grown;
                generation += 1;
                continue;
            }
            let state_key = format!(
                "{}|{}|{}|{}|{:?}|{:?}|{:?}",
                found_key(builder, &discovered),
                tuples_key(builder, &grown),
                exits_after,
                self.entering_key(builder),
                self.record.borrow().receivers,
                self.definers.borrow(),
                self.state.borrow().written_locals
            );
            if !seen.insert(state_key)
                && !self.publish_written_locals(builder, &callees, &discovered)?
            {
                break;
            }
            let mut changed: BTreeSet<String> =
                changed_keys(&found, &discovered, &mut builder.factory.steep);
            changed.extend(changed_exit_keys(&exits_before, &exits_after));
            changed.extend(defining);
            let mut paths = affected_paths(&callees, &changed);
            for path in stale {
                let file = self.files.iter().position(|file| file.path == path);
                if let Some(file) = file.filter(|file| !paths.contains(file)) {
                    paths.push(file);
                }
            }
            found = discovered;
            self.state.borrow_mut().demanded.clear();
            let sites = self.call_sites(builder, &found, &paths, &framing)?;
            tuples = self.grow(builder, &grown, &sites, generation);
            generation += 1;
        }
        self.call_site_unions(builder, &found, &tuples, &baselines, &callees, &mut output)?;
        output.defined_methods = self.signatures(&output.declarations);
        let steep = &mut builder.factory.steep;
        for (key, entries) in &found {
            let writable: Vec<(String, crate::postconditions::Raw)> = entries
                .iter()
                .filter(|(argument_key, _)| crate::arguments::persistable_key(argument_key))
                .map(|(argument_key, ty)| {
                    let writable = sidecar_writable(steep, *ty);
                    (argument_key.clone(), sidecar_value(steep, writable))
                })
                .collect();
            if !writable.is_empty() {
                output.methods.push((key.clone(), writable));
            }
        }
        let _ = typings;
        self.set_typed(&found);
        self.harvest_evals(builder)?;
        let steep = &mut builder.factory.steep;
        let state = self.state.borrow();
        for (key, entries) in &state.exits {
            let written: Vec<(String, crate::postconditions::Raw)> = entries
                .iter()
                .map(|(argument_key, exit)| (argument_key.clone(), sidecar_exit(steep, exit)))
                .collect();
            if !written.is_empty() {
                output.exits.push((key.clone(), written));
            }
        }
        drop(state);
        self.write_evals(&mut output);
        self.write_loads(builder, &mut output);
        Ok(output)
    }

    fn write_evals(&self, output: &mut Output) {
        output.evals = self.evals.borrow().clone();
        output.folds = self.folds.borrow().clone();
    }

    /// What `write` reads besides the generations' entries: the receivers
    /// recorded, and the class states the load leaves.
    fn write_loads(&self, builder: &mut Builder<'a>, output: &mut Output) {
        let steep = &mut builder.factory.steep;
        output.receivers = self
            .record
            .borrow()
            .receivers
            .iter()
            .map(|(site, types)| (self.relative(site), types.clone()))
            .collect();
        output.unrecorded_receivers = self
            .record
            .borrow()
            .unrecorded()
            .map(|(site, ty)| (self.relative(site), ty.clone()))
            .collect();
        let file_states = self.file_states.borrow();
        output.loaded = sidecar_classes(steep, &file_states.loaded());
        output.entering = file_states
            .entering()
            .into_iter()
            .map(|(path, states)| {
                let path = std::path::Path::new(&self.project_dir).join(path);
                (path.display().to_string(), sidecar_classes(steep, &states))
            })
            .filter(|(_, classes)| !classes.is_empty())
            .collect();
    }

    /// `call_site_unions`: each method's answer across every call of it,
    /// where every call was answered and it is not what the body answers
    /// anyway, and the `self`s each runs on that are not its own class.
    fn call_site_unions(
        &self,
        builder: &mut Builder<'a>,
        found: &Found,
        tuples: &Tuples,
        baselines: &[(String, String)],
        callees: &[(usize, BTreeSet<String>)],
        output: &mut Output,
    ) -> Res<()> {
        self.set_typed(found);
        let store = Reader::with_live(
            self.store,
            Live {
                state: &self.state,
                active: Vec::new(),
                kept_defs: None,
                demand: Some(self),
                reads: None,
                file: None,
            },
        );
        let reader = SiteReader::new(&[], callees, self.definitions.borrow().clone(), true);
        for (key, _) in tuples {
            if let Some(selves) = reader.foreign_selves(self, builder, key)? {
                output.selves.push((key.clone(), selves));
            }
        }
        let mut keys: Vec<&String> = found.iter().map(|(key, _)| key).collect();
        for (key, _) in tuples {
            if !keys.contains(&key) {
                keys.push(key);
            }
        }
        for key in keys {
            let (file, def_node) = self.definition(key).ok_or("a definition")?;
            // SAFETY: a node of a source the run keeps.
            let def_node = unsafe { &*def_node };
            if collector::constructor(key, def_node) {
                continue;
            }
            let Some(union) = reader.union(self, builder, &store, key)? else {
                continue;
            };
            let steep = &mut builder.factory.steep;
            let union = rbs_writable(steep, union);
            let text = to_s(steep, union);
            let answer = match reader.typing(self, builder, file)? {
                Some(checked) => {
                    self.with_construction(builder, &checked, |c| Ok(body_type(c, def_node)))?
                }
                None => None,
            };
            let steep = &mut builder.factory.steep;
            let answered = answer.is_some_and(|answer| {
                let answer = rbs_writable(steep, answer);
                to_s(steep, answer) == text
            });
            if get(baselines, key).is_some_and(|baseline| *baseline == text) && answered {
                continue;
            }
            output.declarations.push((key.clone(), text));
        }
        for (key, selves) in &output.selves {
            self.traced(&format!(
                "V {} {}",
                quote(&self.relative(key)),
                quote(&self.relative(&selves.join(", ")))
            ));
        }
        for (key, text) in &output.declarations {
            self.traced(&format!(
                "D {} {}",
                quote(&self.relative(key)),
                quote(&self.relative(text))
            ));
        }
        Ok(())
    }

    /// `Store#call_return_type`: what the body returned for each choice the
    /// arguments leave open, under its receiver's class or without it, or
    /// under any block.
    fn call_return_type(
        &self,
        builder: &mut Builder<'a>,
        store: &Reader,
        key: &str,
        arguments: &Arguments,
    ) -> Res<Option<TypeId>> {
        let alternatives = arguments.alternatives(&builder.factory.steep);
        let mut types = Vec::new();
        for alternative in alternatives {
            let steep = &mut builder.factory.steep;
            let mut keys = vec![alternative.key(steep)];
            if alternative.self_type.is_some() {
                keys.push(alternative.without_self().key(steep));
            }
            if let Some(any) = alternative.any_block(steep) {
                keys.push(any.key(steep));
            }
            let mut found = None;
            for argument_key in keys {
                found = store.return_type(key, &argument_key, &mut builder.factory)?;
                if found.is_some() {
                    break;
                }
            }
            match found {
                Some(ty) => types.push(ty),
                None => return Ok(None),
            }
        }
        Ok(Some(builder.factory.steep.union(&types)))
    }

    fn exits_snapshot(&self, builder: &mut Builder) -> String {
        let steep = &mut builder.factory.steep;
        let state = self.state.borrow();
        let mut keys: Vec<&String> = state.exits.keys().collect();
        keys.sort();
        let mut out = String::new();
        for key in keys {
            let mut entries: Vec<&(String, Exit)> = state.exits[key].iter().collect();
            entries.sort_by(|a, b| a.0.cmp(&b.0));
            for (argument_key, exit) in entries {
                let exit = crate::specializations::exit_equality(steep, exit);
                out.push_str(&format!(
                    "{key}\u{1}{argument_key}\u{1}{}{:?}\u{2}",
                    raw_json(&sidecar_exit(steep, &exit)),
                    exit.writes
                ));
            }
        }
        for (name, ivars) in &state.class_exits {
            for (ivar, ty) in ivars {
                let text = ty.map_or(String::new(), |ty| equality_text(steep, ty));
                out.push_str(&format!("{name}\u{1}{ivar}\u{1}{text}\u{3}"));
            }
        }
        out
    }

    /// `@file_states.entering`, as the generations' `seen` key spells it.
    fn entering_key(&self, builder: &mut Builder) -> String {
        let steep = &mut builder.factory.steep;
        let mut out = String::new();
        for (path, states) in self.file_states.borrow().entering() {
            for (name, mut ivars) in states {
                ivars.sort_by(|a, b| a.0.cmp(&b.0));
                for (ivar, ty) in ivars {
                    let text = equality_text(steep, ty);
                    out.push_str(&format!("{path}\u{1}{name}\u{1}{ivar}\u{1}{text}\u{2}"));
                }
                out.push_str(&format!("{path}\u{1}{name}\u{3}"));
            }
        }
        out
    }

    /// `collect`: every file checked under its declarations, each body's
    /// baseline, the tuples the call sites supply, and what each file calls.
    #[allow(clippy::type_complexity)]
    fn collect(
        &self,
        builder: &mut Builder<'a>,
    ) -> Res<(
        Vec<(String, String)>,
        Vec<(usize, BTreeSet<String>)>,
        Vec<Rc<Checked>>,
    )> {
        let mut baselines: Vec<(String, String)> = Vec::new();
        let mut callees: Vec<(usize, BTreeSet<String>)> = Vec::new();
        let mut checks = Vec::new();
        self.facts.borrow_mut().clear();
        self.open_answers.borrow_mut().clear();
        self.defaulted.borrow_mut().clear();
        *self.unread.borrow_mut() = None;
        for file in 0..self.files.len() {
            let (checked, _) =
                self.check(builder, file, true, false, Vec::new(), |c, checked| {
                    self.outcome(c, checked, false)
                })?;
            checks.push(std::rc::Rc::new(checked));
        }
        for (file, checked) in checks.iter().enumerate() {
            let source = self.files[file].source;
            let definitions = collector::definitions(source.tree, &source.annotations);
            self.with_construction(builder, checked, |c| {
                let names = self.used_names();
                let mut record = self.record.borrow_mut();
                let found = receivers::collect(c, source.tree, names, &mut record.unwritten);
                if record.record(found) {
                    self.state.borrow_mut().kept.clear();
                }
                drop(record);
                for (key, node) in &definitions {
                    // SAFETY: a node of the checked tree.
                    let node = unsafe { &**node };
                    let mut facts = self.facts.borrow_mut();
                    match facts.iter_mut().find(|(known, _)| known == key) {
                        Some(slot) => slot.1 = c.block_facts(node),
                        None => facts.push((key.clone(), c.block_facts(node))),
                    }
                }
                for (key, node) in &definitions {
                    *entry(&mut self.definitions.borrow_mut(), key) = (file, *node);
                    // SAFETY: a node of the checked tree.
                    let node = unsafe { &**node };
                    let (positionals, keywords) = defaults(c.builder, node);
                    let initialize = crate::construction::sym(node.children.first()).as_deref()
                        == Some("initialize");
                    if !initialize && !(positionals.is_empty() && keywords.is_empty()) {
                        self.defaulted.borrow_mut().insert(key.clone());
                    }
                    if let Some(ty) = body_type(c, node) {
                        let steep = &mut c.builder.factory.steep;
                        if steep.open_union(ty) {
                            self.open_answers.borrow_mut().insert(key.clone());
                        }
                        let written = rbs_writable(steep, ty);
                        *entry(&mut baselines, key) = to_s(steep, written);
                    }
                }
                callees.push((file, c.callees()?));
                Ok(())
            })?;
        }
        self.publish_receivers();

        Ok((baselines, callees, checks))
    }

    /// Whether a call of `key` that passes nothing is a specialization of its
    /// body: a method a block defines, or one its defaults say more of.
    fn specializes_bare(&self, key: &str) -> bool {
        self.harvested.borrow().harvested(key) || self.defaulted.borrow().contains(key)
    }

    /// The tuples the call sites `collect` checked supply, but for the calls
    /// made inside a method every call of which is read (`framed?`).
    fn collect_tuples(
        &self,
        builder: &mut Builder<'a>,
        checks: &[Rc<Checked>],
        framing: &SiteReader,
    ) -> Res<Tuples> {
        let mut tuples: Tuples = Vec::new();
        let writers = self.located_keys();
        let mut unframed = Vec::new();
        for (file, checked) in checks.iter().enumerate() {
            let sites = self.with_construction(builder, checked, |c| c.each_call_site(false))?;
            let mut located = Vec::new();
            for site in sites {
                let Some(arguments) = site.arguments else {
                    continue;
                };
                if self.framed(builder, framing, file, site.node)? {
                    continue;
                }
                if writers.contains(&site.key) {
                    located.push((site.key.clone(), arguments.clone(), site.node));
                }
                unframed.push((site.key, arguments));
            }
            self.with_construction(builder, checked, |c| {
                for (key, arguments, node) in &located {
                    // SAFETY: a node of the checked tree.
                    self.record_location(c, key, arguments, file, unsafe { &**node });
                }
                Ok(())
            })?;
        }
        for (key, arguments) in unframed {
            let found = collector::tuples(
                &mut builder.factory.steep,
                &key,
                &arguments,
                self.specializes_bare(&key),
                self.is_unread(&key),
            );
            if found.is_empty() {
                self.record.borrow_mut().untupled(&key);
            }
            let list = entry(&mut tuples, &key);
            for tuple in found {
                push_unique(list, tuple, &mut builder.factory.steep);
            }
        }
        self.harvested.borrow_mut().remember(
            &tuples,
            &self.definitions.borrow(),
            &mut builder.factory.steep,
        );
        let definitions = self.definitions.borrow();
        tuples.retain(|(key, _)| get(&definitions, key).is_some());
        drop(definitions);
        self.keep_defined_locations();
        Ok(tuples)
    }

    /// `@framed`: whether the call at `node` in `file` is made inside a
    /// method every call of which is read, each with a tuple its body is
    /// re-checked under.
    fn framed(
        &self,
        builder: &mut Builder<'a>,
        framing: &SiteReader,
        file: usize,
        node: *const Tree,
    ) -> Res<bool> {
        let specialized = |builder: &mut Builder<'a>, key: &str, arguments: &Arguments| {
            !collector::tuples(
                &mut builder.factory.steep,
                key,
                arguments,
                self.specializes_bare(key),
                self.is_unread(key),
            )
            .is_empty()
        };
        framing.framed(self, builder, file, node, &specialized)
    }

    /// `rounds`: one round per tuple position, each split so that a block
    /// is checked as one method at a time (`HarvestedMethods#separate`).
    fn rounds(&self, tuples: &Tuples, steep: &mut Steep) -> Vec<Vec<(String, Arguments)>> {
        let depth = tuples.iter().map(|(_, list)| list.len()).max().unwrap_or(0);
        let harvested = self.harvested.borrow();
        let definitions = self.definitions.borrow();
        (0..depth)
            .flat_map(|index| {
                let round = tuples
                    .iter()
                    .filter_map(|(key, list)| list.get(index).map(|a| (key.clone(), a.clone())))
                    .collect();
                harvested.separate(round, &definitions, steep)
            })
            .collect()
    }

    /// `with_defaults`: a call omitting an optional runs the body with the
    /// definition's default; a `.new` runs on an object that holds nothing.
    fn with_defaults(
        &self,
        builder: &mut Builder<'a>,
        key: &str,
        arguments: &Arguments,
        def_node: &Tree,
    ) -> Arguments {
        let (positionals, keywords) = defaults(builder, def_node);
        let mut arguments = arguments.clone();
        if collector::constructor(key, def_node) {
            arguments = arguments.with_self_ivars(fresh_ivars(builder, key));
        }
        arguments.positional_defaults = positionals;
        arguments.keyword_defaults = keywords;
        arguments
    }

    fn node_key(&self, file: usize, def_node: &Tree, key: &str) -> NodeKey {
        NodeKey {
            path: self.files[file].source.path.clone(),
            offset: expression_begin(def_node).unwrap_or(0),
            harvested: self
                .harvested
                .borrow()
                .harvested(key)
                .then(|| key.to_string()),
            key: key.to_string(),
        }
    }

    /// `specialize`: the returns every known tuple produces, and the tuples
    /// the bodies supply once their parameters hold the tuple.
    fn specialize(
        &self,
        builder: &mut Builder<'a>,
        found: &Found,
        baselines: &[(String, String)],
        tuples: &Tuples,
    ) -> Res<(Found, Tuples, Received)> {
        self.set_typed(found);
        let mut discovered: Found = Vec::new();
        let mut received = Received::new();
        let mut revealed: Tuples = Vec::new();
        for active in self.rounds(tuples, &mut builder.factory.steep) {
            let mut by_file: Vec<(usize, Vec<(String, Arguments)>)> = Vec::new();
            for (key, arguments) in &active {
                let (file, _) = self.definition(key).ok_or("a definition")?;
                entry_usize(&mut by_file, file).push((key.clone(), arguments.clone()));
            }
            let mut outcomes: Vec<(usize, Outcome)> = Vec::new();
            for (file, entries) in &by_file {
                let mut checked_active: Vec<(NodeKey, Arguments, Arguments)> = Vec::new();
                let mut shadowed: Vec<(NodeKey, Arguments)> = Vec::new();
                for (key, arguments) in entries {
                    let (_, def_node) = self.definition(key).ok_or("a definition")?;
                    // SAFETY: a node of a source the run keeps.
                    let def_node = unsafe { &*def_node };
                    let node_key = self.node_key(*file, def_node, key);
                    let with = self.with_defaults(builder, key, arguments, def_node);
                    let body = (node_key, with, arguments.clone());
                    let same_def = checked_active.iter().position(|(known, _, _)| {
                        known.path == body.0.path && known.offset == body.0.offset
                    });
                    match same_def {
                        Some(at) => {
                            let (earlier, _, supplied) =
                                std::mem::replace(&mut checked_active[at], body);
                            shadowed.push((earlier, supplied));
                        }
                        None => checked_active.push(body),
                    }
                }
                let outcome = self.specialized_check(builder, *file, checked_active, shadowed)?;
                outcomes.push((*file, outcome));
            }
            for (key, arguments) in &active {
                let (file, _) = self.definition(key).ok_or("a definition")?;
                let outcome = &outcomes
                    .iter()
                    .find(|(f, _)| *f == file)
                    .expect("an outcome")
                    .1;
                {
                    let steep = &mut builder.factory.steep;
                    let argument_key = arguments.key(steep);
                    if let Some((_, exit)) = outcome.exits.iter().find(|(k, _)| k == key) {
                        self.state
                            .borrow_mut()
                            .store_exit(key, &argument_key, exit.clone());
                    }
                    let Some(Some(ty)) = get(&outcome.returns, key).copied() else {
                        continue;
                    };
                    let ty = unsolved_as_untyped(steep, ty);
                    if get(baselines, key).is_some_and(|b| *b == to_s(steep, ty))
                        && !(arguments.stateful() && steep.mentions_self(ty))
                    {
                        continue;
                    }
                    let entries = entry(&mut discovered, key);
                    match entries.iter_mut().find(|(known, _)| *known == argument_key) {
                        Some(slot) => slot.1 = ty,
                        None => entries.push((argument_key, ty)),
                    }
                }
            }
            for (_, outcome) in &outcomes {
                self.harvested.borrow_mut().remember(
                    &outcome.sites,
                    &self.definitions.borrow(),
                    &mut builder.factory.steep,
                );
            }
            for (_, outcome) in &outcomes {
                for (key, found) in &outcome.receivers {
                    received.entry(key.clone()).or_default().push(found.clone());
                }
            }
            for (_, outcome) in &outcomes {
                for (key, list) in &outcome.sites {
                    if self.definition(key).is_some() {
                        let target = entry(&mut revealed, key);
                        for arguments in list {
                            push_unique(target, arguments.clone(), &mut builder.factory.steep);
                        }
                    }
                }
            }
            for (key, list) in std::mem::take(&mut *self.demanded_sites.borrow_mut()) {
                if self.definition(&key).is_some() {
                    let target = entry(&mut revealed, &key);
                    for arguments in list {
                        push_unique(target, arguments, &mut builder.factory.steep);
                    }
                }
            }
        }
        Ok((discovered, revealed, received))
    }

    /// `Checks#outcome`: a check is reused where the store answers what it
    /// asked as before, its class exits merged again; one that is not is
    /// run in the same place in the round.
    fn specialized_check(
        &self,
        builder: &mut Builder<'a>,
        file: usize,
        active: Vec<(NodeKey, Arguments, Arguments)>,
        shadowed: Vec<(NodeKey, Arguments)>,
    ) -> Res<Outcome> {
        let by_node: Vec<(NodeKey, Arguments)> = active
            .iter()
            .map(|(key, with, _)| (key.clone(), with.clone()))
            .collect();
        let previous = self
            .checks
            .borrow()
            .iter()
            .find(|(known, _, _)| same_nodes(known, &by_node, &mut builder.factory.steep))
            .map(|(_, reads, outcome)| (reads.clone(), outcome.clone()));
        if let Some((reads, outcome)) = previous {
            if self.answers_as_before(builder, file, &by_node, &reads)? {
                let mut state = self.state.borrow_mut();
                for (name, ivars) in &outcome.class_exits {
                    state.class_exits.insert(name.clone(), ivars.clone());
                }
                return Ok(outcome);
            }
        }
        let (checked, outcome) = self.check(builder, file, true, true, active, |c, checked| {
            let mut outcome = self.outcome(c, checked, true)?;
            for (node_key, supplied) in &shadowed {
                self.shadowed_outcome(c, checked, node_key, supplied, &mut outcome)?;
            }
            Ok(outcome)
        })?;
        let outcome = outcome.unwrap_or_default();
        let reads = checked.reads.into_inner().kept();
        let mut checks = self.checks.borrow_mut();
        let steep = &mut builder.factory.steep;
        match checks
            .iter_mut()
            .find(|(known, _, _)| same_nodes(known, &by_node, steep))
        {
            Some(slot) => *slot = (by_node, reads, outcome.clone()),
            None => checks.push((by_node, reads, outcome.clone())),
        }
        Ok(outcome)
    }

    /// `Reads#same?` under the store a check of `active` in `file` reads.
    fn answers_as_before(
        &self,
        builder: &mut Builder<'a>,
        file: usize,
        active: &[(NodeKey, Arguments)],
        reads: &Reads,
    ) -> Res<bool> {
        let path = &self.files[file].source.path;
        let offsets: Vec<u32> = active
            .iter()
            .filter(|(key, _)| key.path == *path)
            .map(|(key, _)| key.offset)
            .collect();
        let reader = Reader::with_live(
            self.store,
            Live {
                state: &self.state,
                active: active.to_vec(),
                kept_defs: self.kept_defs(file, &offsets),
                demand: Some(self),
                reads: None,
                file: Some(file),
            },
        );
        builder.push_bounds(0, Vec::new());
        let same = reads.same(&reader, builder);
        builder.pop_bounds(0);
        same
    }

    /// What `Runner#store` reads of the run: the entries found, and the
    /// class states `@file_states` holds now.
    fn set_typed(&self, found: &Found) {
        let file_states = self.file_states.borrow();
        let mut state = self.state.borrow_mut();
        state.typed = found.iter().cloned().collect();
        state.loaded = file_states.loaded();
        state.entering = file_states.entering().into_iter().collect();
    }

    /// `settle`: each entry that keeps moving from one generation to the next
    /// widened, and each one widening took back to the declaration dropped.
    /// The first answers are often made before the methods the run finds
    /// written exist, so one that moves is not yet one that never settles.
    fn settle(
        &self,
        builder: &mut Builder<'a>,
        found: &Found,
        discovered: Found,
        baselines: &[(String, String)],
        widened: &mut HashSet<(String, String)>,
        changes: &mut HashMap<(String, String), usize>,
    ) -> Found {
        let mut result: Found = Vec::new();
        for (key, entries) in discovered {
            let mut settled = Vec::new();
            for (tuple, mut ty) in entries {
                let previous = get(found, &key).and_then(|list| get(list, &tuple)).copied();
                let id = (key.clone(), tuple.clone());
                let unsettled = previous.is_some_and(|previous| {
                    previous != ty && {
                        let count = changes.entry(id.clone()).or_insert(0);
                        *count += 1;
                        *count > WIDEN_AFTER
                    }
                });
                if widened.contains(&id) || unsettled {
                    let wide = widen_literals(builder, ty);
                    if wide != ty {
                        widened.insert(id);
                    }
                    ty = wide;
                }
                let steep = &builder.factory.steep;
                if get(baselines, &key).is_some_and(|b| *b == to_s(steep, ty))
                    && !steep.mentions_self(ty)
                {
                    continue;
                }
                settled.push((tuple, ty));
            }
            if !settled.is_empty() {
                result.push((key, settled));
            }
        }
        result
    }

    /// `grow`: the tuples already known, and the ones the returns just
    /// revealed, each kept only while it is not widened.
    fn grow(
        &self,
        builder: &mut Builder<'a>,
        tuples: &Tuples,
        collected: &Tuples,
        generation: usize,
    ) -> Tuples {
        let mut growth = self.growth.borrow_mut();
        let mut grown = tuples.clone();
        for (key, list) in collected {
            for arguments in list {
                let steep = &mut builder.factory.steep;
                if get(tuples, key)
                    .is_some_and(|known| arguments.position_in(known, steep).is_some())
                {
                    continue;
                }
                if widened(builder, &growth, key, arguments, generation) {
                    continue;
                }
                push_unique(
                    entry(&mut grown, key),
                    arguments.clone(),
                    &mut builder.factory.steep,
                );
                entry(&mut growth, key).insert(generation);
            }
        }
        grown
    }

    /// `call_sites`: the tuples the call sites in `paths` supply, read under
    /// what the run found.
    fn call_sites(
        &self,
        builder: &mut Builder<'a>,
        found: &Found,
        paths: &[usize],
        framing: &SiteReader,
    ) -> Res<Tuples> {
        self.set_typed(found);
        let mut tuples: Tuples = Vec::new();
        for &file in paths {
            let (checked, sites) =
                self.check(builder, file, true, true, Vec::new(), |c, checked| {
                    let outcome = self.outcome(c, checked, false)?;
                    let _ = outcome;
                    let mut sites = Vec::new();
                    for site in c.each_call_site(false)? {
                        let Some(arguments) = site.arguments else {
                            continue;
                        };
                        sites.push((site.key, arguments, site.node));
                    }
                    Ok(sites)
                })?;
            let kept = sites.is_some().then_some(checked);
            let writers = self.located_keys();
            let mut located = Vec::new();
            for (key, arguments, node) in sites.unwrap_or_default() {
                if self.framed(builder, framing, file, node)? {
                    continue;
                }
                if self.definition(&key).is_none() {
                    let found = collector::tuples(
                        &mut builder.factory.steep,
                        &key,
                        &arguments,
                        true,
                        self.is_unread(&key),
                    );
                    self.harvested.borrow_mut().remember(
                        &[(key, found)],
                        &self.definitions.borrow(),
                        &mut builder.factory.steep,
                    );
                    continue;
                }
                let found = collector::tuples(
                    &mut builder.factory.steep,
                    &key,
                    &arguments,
                    self.specializes_bare(&key),
                    self.is_unread(&key),
                );
                let list = entry(&mut tuples, &key);
                for tuple in found {
                    push_unique(list, tuple, &mut builder.factory.steep);
                }
                if writers.contains(&key) {
                    located.push((key, arguments, node));
                }
            }
            if !located.is_empty() {
                if let Some(checked) = &kept {
                    self.with_construction(builder, checked, |c| {
                        for (key, arguments, node) in &located {
                            // SAFETY: a node of the checked tree.
                            self.record_location(c, key, arguments, file, unsafe { &**node });
                        }
                        Ok(())
                    })?;
                }
            }
        }
        Ok(tuples)
    }
}

impl<'a> Demand for Runner<'_, 'a> {
    fn keep_again(&self, builder: &mut Builder<'_>, key: &KeptKey) -> Res<Kept> {
        // SAFETY: as in `demand`.
        let builder: &mut Builder<'a> = unsafe { std::mem::transmute(builder) };
        let (file, ctx, active, demands) = {
            let state = self.state.borrow();
            let keeper = state
                .keepers
                .get(key)
                .ok_or("a kept value with no keeper")?;
            (
                keeper.file,
                keeper.ctx.clone(),
                keeper.active.clone(),
                keeper.demands,
            )
        };
        let checked = Checked {
            file,
            typing: RefCell::new(Typing::default()),
            kept_defs: None,
            active,
            supplied: Vec::new(),
            reads: RefCell::new(Reads::default()),
            demands,
        };
        self.with_construction(builder, &checked, |c| c.compute_kept(&ctx, key))
    }

    /// `demand_exit`.
    fn demand(
        &self,
        builder: &mut Builder<'_>,
        key: &str,
        arguments: &Arguments,
        in_checked_body: bool,
    ) -> Res<Option<Exit>> {
        if !self.demanding.borrow().is_empty() && !in_checked_body {
            return Ok(None);
        }
        let steep = &mut builder.factory.steep;
        if !(arguments.stateful() || arguments.hands_records(steep)) {
            return Ok(None);
        }
        let Some((file, def_node)) = self.definition(key) else {
            return Ok(None);
        };
        if widened(builder, &self.growth.borrow(), key, arguments, 0) {
            return Ok(None);
        }
        let steep = &mut builder.factory.steep;
        let argument_key = arguments.key(steep);
        let memo = (key.to_string(), argument_key.clone());
        if let Some((exit, _)) = self.state.borrow().demanded.get(&memo) {
            return Ok(exit.clone());
        }
        if !self.demanding.borrow_mut().insert(memo.clone()) {
            return Ok(None);
        }
        // SAFETY: a node of a source the run keeps.
        let def_node_ref = unsafe { &*def_node };
        // SAFETY: the builder outlives this call; the check it makes is
        // nested in the one asking.
        let builder: &mut Builder<'a> = unsafe { std::mem::transmute(builder) };
        let framed = self.harvested.borrow().framed(key, arguments);
        let mut bodies: Vec<(NodeKey, Arguments, Arguments)> = Vec::new();
        for (body_key, body_arguments) in framed {
            let Some((body_file, body_def)) = self.definition(&body_key) else {
                continue;
            };
            // SAFETY: a node of a source the run keeps.
            let body_def = unsafe { &*body_def };
            let node_key = self.node_key(body_file, body_def, &body_key);
            let with = self.with_defaults(builder, &body_key, &body_arguments, body_def);
            let body = (node_key, with, body_arguments);
            let same_node = |known: &NodeKey| {
                known.path == body.0.path
                    && known.offset == body.0.offset
                    && known.harvested == body.0.harvested
            };
            match bodies.iter_mut().find(|(known, _, _)| same_node(known)) {
                Some(slot) => *slot = body,
                None => bodies.push(body),
            }
        }
        let steep = &builder.factory.steep;
        let mut kept_key = format!("{key}\u{1}{argument_key}");
        for (node_key, with, _) in &bodies {
            kept_key.push_str(&format!(
                "\u{1}{}\u{1}{}\u{1}{}\u{1}{}",
                node_key.path,
                node_key.offset,
                node_key.harvested.as_deref().unwrap_or(""),
                with.key(steep)
            ));
        }
        let active: Vec<(NodeKey, Arguments)> = bodies
            .iter()
            .map(|(node_key, with, _)| (node_key.clone(), with.clone()))
            .collect();
        let previous = self.demands.borrow().get(&kept_key).cloned();
        let kept = match previous {
            Some((reads, read)) => match self.answers_as_before(builder, file, &active, &reads) {
                Ok(true) => Some(Ok(read)),
                Ok(false) => None,
                Err(error) => Some(Err(error)),
            },
            None => None,
        };
        let result = match kept {
            Some(read) => read,
            None => self
                .check(builder, file, false, true, bodies, |c, checked| {
                    let outcome = self.outcome(c, checked, true)?;
                    let exit = c.typing.borrow().exit_ivars_of(def_node_ref).cloned();
                    let returned = self.returned_type(c, def_node_ref, key)?;
                    Ok((exit, returned, outcome.sites))
                })
                .map(|(checked, read)| {
                    self.demands
                        .borrow_mut()
                        .insert(kept_key, (checked.reads.into_inner().kept(), read.clone()));
                    read
                }),
        };
        self.demanding.borrow_mut().remove(&memo);
        let read = result?;
        let (exit, returned) = match read {
            Some((exit, returned, sites)) => {
                let steep = &builder.factory.steep;
                if exit_kept(steep, arguments, exit.as_ref()) {
                    self.state
                        .borrow_mut()
                        .store_exit(key, &argument_key, exit.clone());
                }
                {
                    let mut demanded = self.demanded_exits.borrow_mut();
                    if !demanded.contains(&memo) {
                        demanded.push(memo.clone());
                    }
                }
                let mut demanded_sites = self.demanded_sites.borrow_mut();
                for (key, list) in sites {
                    let target = entry(&mut demanded_sites, &key);
                    for arguments in list {
                        push_unique(target, arguments, &mut builder.factory.steep);
                    }
                }
                (exit, returned)
            }
            None => (None, None),
        };
        let stored = self.state.borrow().exit(key, &argument_key).cloned();
        let _ = exit;
        self.state
            .borrow_mut()
            .demanded
            .insert(memo, (stored.clone(), returned));
        Ok(stored)
    }
}

/// What one check of a file came to.
#[derive(Clone, Default)]
struct Outcome {
    returns: Vec<(String, Option<TypeId>)>,
    exits: Vec<(String, Option<Exit>)>,
    sites: Tuples,
    receivers: Vec<(String, receivers::Found)>,
    class_exits: crate::specializations::ClassExits,
}

fn states_of(states: impl IntoIterator<Item = (String, crate::type_env::ClassState)>) -> States {
    states.into_iter().collect()
}

/// `ObjectStates::ClassStates.observed`: the classes whose entering state
/// the check may have read, spelled as `named_classes` spells them.
fn observed(
    builder: &Builder,
    typing: &Typing,
    entered: &States,
    left: &States,
) -> BTreeSet<String> {
    let steep = &builder.factory.steep;
    let mut observed = typing.asked_classes().clone();
    for (_, ty) in typing.each_typing() {
        singletons(steep, ty, &mut observed);
    }
    for (name, ivars) in entered {
        if !file_states::same_ivars(left.get(name), Some(ivars)) {
            observed.insert(name.trim_start_matches("::").to_string());
        }
    }
    observed
}

fn singletons(steep: &crate::types::Steep, ty: TypeId, names: &mut BTreeSet<String>) {
    let kind = steep.kind(ty);
    if kind == steep.k.singleton {
        let name = steep.types.text(steep.atom(ty));
        names.insert(name.trim_start_matches("::").to_string());
    } else if kind == steep.k.union || kind == steep.k.intersection {
        for &member in steep.kids(ty) {
            singletons(steep, member, names);
        }
    }
}

fn entry_usize<V: Default>(list: &mut Vec<(usize, V)>, key: usize) -> &mut V {
    let index = match list.iter().position(|(known, _)| *known == key) {
        Some(index) => index,
        None => {
            list.push((key, V::default()));
            list.len() - 1
        }
    };
    &mut list[index].1
}

/// The `def`s at `offsets` and every `def` enclosing one.
fn enclosing_defs(node: &Tree, offsets: &[u32], enclosing: &mut Vec<u32>, kept: &mut HashSet<u32>) {
    let is_def = matches!(node.kind, "def" | "defs");
    if is_def {
        let offset = expression_begin(node).unwrap_or(u32::MAX);
        enclosing.push(offset);
        if offsets.contains(&offset) {
            kept.extend(enclosing.iter().copied());
        }
    }
    for child in crate::local_assignments::nodes(node) {
        enclosing_defs(child, offsets, enclosing, kept);
    }
    if is_def {
        enclosing.pop();
    }
}

/// `Source.delete_defs` leaves a kept `def` whole, so every `def` written
/// inside one is kept with it.
fn keep_nested_defs(node: &Tree, inside_kept: bool, kept: &mut HashSet<u32>) {
    let mut inside_kept = inside_kept;
    if matches!(node.kind, "def" | "defs") {
        let offset = expression_begin(node).unwrap_or(u32::MAX);
        if inside_kept {
            kept.insert(offset);
        }
        inside_kept |= kept.contains(&offset);
    }
    for child in crate::local_assignments::nodes(node) {
        keep_nested_defs(child, inside_kept, kept);
    }
}

/// `Returns.body_type`: what a body evaluates to across its ends, none where
/// one of them is `untyped`.
fn body_type(c: &mut Construction, def_node: &Tree) -> Option<TypeId> {
    let types = end_types(c, def_node)?;
    let steep = &mut c.builder.factory.steep;
    if types.iter().any(|&ty| steep.kind(ty) == steep.k.any) {
        return None;
    }
    Some(steep.union(&types))
}

/// The type of each end of a body, none where it has no end or one is not
/// typed. A `return []` is typed by the declaration, and holds nothing that
/// could widen an array another end returns.
fn end_types(c: &mut Construction, def_node: &Tree) -> Option<Vec<TypeId>> {
    let body = crate::exits::pair_body(def_node)?;
    let body_ty = c.typing.borrow().type_of(body)?;
    let mut returns = Vec::new();
    crate::returned_values::each_return(body, &mut |node| returns.push(node));
    let mut values = Vec::new();
    let mut empties = Vec::new();
    for node in returns {
        let mut tails = Vec::new();
        crate::returned_values::each_tail(node, false, &mut |tail| tails.push(tail));
        for tail in tails {
            if c.flow_dead(tail) {
                continue;
            }
            if tail.kind == "return" && tail.children.len() > 1 {
                return None;
            }
            if tail.kind == "return" {
                values.push(c.nil());
                continue;
            }
            let ty = c.typing.borrow().type_of(tail)?;
            if tail.kind == "array" && tail.children.is_empty() && c.is_array_instance(ty) {
                empties.push(ty);
            } else {
                values.push(ty);
            }
        }
    }
    values.insert(0, body_ty);
    if !values.iter().any(|&ty| c.is_array_instance(ty)) {
        values.append(&mut empties);
    }
    let steep = &mut c.builder.factory.steep;
    let types: Vec<TypeId> = values
        .into_iter()
        .filter(|&ty| steep.kind(ty) != steep.k.bot)
        .collect();
    if types.is_empty() {
        return None;
    }
    let kept = types
        .iter()
        .copied()
        .filter(|&ty| {
            !(steep.kind(ty) == steep.k.object_state && types.contains(&steep.kids(ty)[0]))
        })
        .collect();
    Some(kept)
}

/// `Collector.defaults`.
fn defaults(builder: &mut Builder, def_node: &Tree) -> Defaults {
    let mut positionals = Vec::new();
    let mut keywords = Vec::new();
    let Some(params) = crate::arguments::def_params(def_node) else {
        return (positionals, keywords);
    };
    let mut index = 0usize;
    let mut past_rest = false;
    let mut earlier: Vec<(String, ParamDefault)> = Vec::new();
    for arg in params {
        let name = crate::construction::sym(arg.children.first()).unwrap_or_default();
        let read = match arg.kind {
            "arg" | "procarg0" | "optarg" => {
                let read = ParamDefault::Read {
                    index: Some(index),
                    keyword: None,
                };
                index += 1;
                Some(read)
            }
            "kwarg" | "kwoptarg" => Some(ParamDefault::Read {
                index: None,
                keyword: Some(name.clone()),
            }),
            "restarg" => {
                past_rest = true;
                None
            }
            _ => None,
        };
        let Some(read) = read else { continue };
        if matches!(arg.kind, "optarg" | "kwoptarg") {
            if let Some(default) = default_type(builder, arg.node(1), &earlier) {
                match &read {
                    ParamDefault::Read {
                        keyword: Some(keyword),
                        ..
                    } => keywords.push((keyword.clone(), default)),
                    ParamDefault::Read {
                        index: Some(index), ..
                    } => positionals.push((*index, default)),
                    _ => {}
                }
            }
        }
        let keyword = matches!(
            &read,
            ParamDefault::Read {
                keyword: Some(_),
                ..
            }
        );
        if !(past_rest && !keyword) {
            match earlier.iter_mut().find(|(known, _)| *known == name) {
                Some(slot) => slot.1 = read,
                None => earlier.push((name, read)),
            }
        }
    }
    (positionals, keywords)
}

/// `Collector.default_type`.
fn default_type(
    builder: &mut Builder,
    node: Option<&Tree>,
    earlier: &[(String, ParamDefault)],
) -> Option<ParamDefault> {
    let node = node?;
    let steep = &mut builder.factory.steep;
    let ty = match node.kind {
        "true" => steep.intern(steep.k.literal, "b:true", &[]),
        "false" => steep.intern(steep.k.literal, "b:false", &[]),
        "nil" => steep.base(steep.k.nil),
        "sym" | "str" | "int" => {
            let atom = crate::construction::literal_atom(node)?;
            steep.intern(steep.k.literal, &atom, &[])
        }
        "lvar" => {
            let name = crate::construction::sym(node.children.first())?;
            return earlier
                .iter()
                .find(|(n, _)| *n == name)
                .map(|(_, read)| read.clone());
        }
        "array" => {
            let mut elements = Vec::new();
            for child in crate::local_assignments::nodes(node) {
                match default_type(builder, Some(child), &[])? {
                    ParamDefault::Type(ty) => elements.push(ty),
                    ParamDefault::Read { .. } => return None,
                }
            }
            let steep = &mut builder.factory.steep;
            steep.intern(steep.k.tuple, "", &elements)
        }
        _ => return None,
    };
    Some(ParamDefault::Type(ty))
}

/// `fresh_ivars`: every ivar of the class a `.new` builds, as `nil`.
fn fresh_ivars(builder: &mut Builder, key: &str) -> Vec<(String, TypeId)> {
    let owner = format!("::{}", key.trim_end_matches(".new"));
    let Ok(definition) = builder
        .factory
        .builder
        .build_instance(&owner.as_str().into())
    else {
        return Vec::new();
    };
    let nil = builder.factory.steep.base(builder.factory.steep.k.nil);
    definition
        .variable_types()
        .into_iter()
        .filter(|(kind, _, _)| *kind == "IV")
        .map(|(_, name, _)| (name.to_string(), nil))
        .collect()
}

fn unsolved_as_untyped(steep: &mut crate::types::Steep, ty: TypeId) -> TypeId {
    let mut variables = Vec::new();
    crate::send::free_var_names(steep, ty, &mut variables);
    let mut subst = steep_types::Subst::default();
    let any = steep.base(steep.k.any);
    for variable in variables {
        let name = steep.types.text(variable);
        let fresh = name
            .strip_suffix(')')
            .and_then(|rest| rest.rsplit_once('('))
            .is_some_and(|(_, digits)| {
                !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
            });
        if fresh {
            subst.add(variable, any);
        }
    }
    steep.subst(ty, &subst)
}

/// `KeptSelf.exit_kept?`.
fn exit_kept(steep: &crate::types::Steep, arguments: &Arguments, exit: Option<&Exit>) -> bool {
    arguments.stateful()
        || arguments.hands_records(steep)
        || exit.is_some_and(|exit| exit.keeps_self || exit.name_error.is_some())
}

/// `widened?`.
fn widened(
    builder: &Builder,
    growth: &[(String, BTreeSet<usize>)],
    key: &str,
    arguments: &Arguments,
    generation: usize,
) -> bool {
    let steep = &builder.factory.steep;
    if arguments.stateful() {
        return arguments.key(steep).len() > STATE_WIDTH;
    }
    if arguments.self_type.is_some() && !arguments.fixes_a_value(steep) {
        return false;
    }
    let kept_growing = get(growth, key)
        .map(|generations| generations.iter().filter(|&&g| g != generation).count())
        .unwrap_or(0)
        >= WIDEN_AFTER;
    kept_growing
        || arguments
            .argument_types(steep)
            .iter()
            .any(|&ty| to_s(steep, ty).len() > width_of(steep, ty))
}

/// How long the text of an argument may grow: what an object holds as far
/// here as on a receiver, and a class, which no generation grows, however
/// long its name is.
fn width_of(steep: &Steep, ty: TypeId) -> usize {
    let kind = steep.kind(ty);
    if kind == steep.k.object_state {
        STATE_WIDTH
    } else if kind == steep.k.singleton {
        usize::MAX
    } else {
        LITERAL_WIDTH
    }
}

/// `Specializations.widen_literals`.
fn widen_literals(builder: &mut Builder, ty: TypeId) -> TypeId {
    let steep = &builder.factory.steep;
    if steep.kind(ty) == steep.k.literal {
        return builder.literal_back_type(ty);
    }
    let kids = steep.kids(ty).to_vec();
    if kids.is_empty() {
        return ty;
    }
    let widened: Vec<TypeId> = kids.iter().map(|&k| widen_literals(builder, k)).collect();
    if widened == kids {
        return ty;
    }
    let steep = &mut builder.factory.steep;
    let (kind, atom) = (steep.kind(ty), steep.atom(ty));
    let atom = steep.types.text(atom).to_string();
    if kind == steep.k.union {
        return steep.union(&widened);
    }
    steep.intern(kind, &atom, &widened)
}

/// `Specializations.rbs_writable`: every type RBS cannot spell as its
/// `back_type`.
pub(crate) fn rbs_writable(steep: &mut crate::types::Steep, ty: TypeId) -> TypeId {
    if steep.kind(ty) == steep.k.closed_proc {
        let plain = steep.plain_proc(ty);
        return rbs_writable(steep, plain);
    }
    if steep.kind(ty) == steep.k.object_state {
        let back = steep.kids(ty)[0];
        return rbs_writable(steep, back);
    }
    if let Some(back) = crate::types::not_in_rbs_back_type(steep, ty) {
        return rbs_writable(steep, back);
    }
    map_children(steep, ty, rbs_writable)
}

/// `Specializations.sidecar_writable`: `rbs_writable`, but an object whose
/// ivars are known kept as one, alone or in a tuple or a record.
fn sidecar_writable(steep: &mut crate::types::Steep, ty: TypeId) -> TypeId {
    let kind = steep.kind(ty);
    let k = &steep.k;
    if [k.object_state, k.tuple, k.record, k.field, k.optional_field].contains(&kind) {
        return map_children(steep, ty, sidecar_writable);
    }
    if kind == k.closed_proc {
        let source = steep
            .closed_proc_digest(ty)
            .and_then(|digest| steep.closed_sources.get(digest))
            .cloned()
            .expect("a closed proc's source");
        let plain = steep.plain_proc(ty);
        let plain = rbs_writable(steep, plain);
        return steep.closed_proc(plain, &source.source, source.captures);
    }
    if kind == k.anonymous_class {
        return ty;
    }
    rbs_writable(steep, ty)
}

/// `map_type`: `ty` with `f` applied to each of its children.
pub(crate) fn map_children(
    steep: &mut crate::types::Steep,
    ty: TypeId,
    mut f: impl FnMut(&mut crate::types::Steep, TypeId) -> TypeId,
) -> TypeId {
    let kids = steep.kids(ty).to_vec();
    if kids.is_empty() {
        return ty;
    }
    let written: Vec<TypeId> = kids.iter().map(|&kid| f(steep, kid)).collect();
    if written == kids {
        return ty;
    }
    let (kind, atom) = (steep.kind(ty), steep.atom(ty));
    let atom = steep.types.text(atom).to_string();
    if kind == steep.k.union {
        return steep.union(&written);
    }
    steep.intern(kind, &atom, &written)
}

/// `Specializations.sidecar_value`: a type as RBS, or, for what RBS cannot
/// spell, as the parts that say all it is.
fn sidecar_value(steep: &mut crate::types::Steep, ty: TypeId) -> crate::postconditions::Raw {
    use crate::postconditions::Raw;
    let kind = steep.kind(ty);
    if kind == steep.k.closed_proc {
        let source = steep
            .closed_proc_digest(ty)
            .and_then(|digest| steep.closed_sources.get(digest))
            .cloned()
            .expect("a closed proc's source");
        let plain = steep.plain_proc(ty);
        let mut pairs = vec![
            (Raw::Str("proc".into()), Raw::Str(to_s(steep, plain))),
            (Raw::Str("block".into()), Raw::Str(source.source.clone())),
        ];
        if !source.captures.is_empty() {
            let captures = source
                .captures
                .iter()
                .map(|(name, value)| (Raw::Str(name.clone()), sidecar_value(steep, *value)))
                .collect();
            pairs.push((Raw::Str("captures".into()), Raw::Hash(captures)));
        }
        return Raw::Hash(pairs);
    }
    if kind == steep.k.anonymous_class {
        let name = steep.types.text(steep.atom(ty)).to_string();
        return Raw::Hash(vec![(Raw::Str("anonymous_class".into()), Raw::Str(name))]);
    }
    if kind == steep.k.object_state {
        let back = steep.kids(ty)[0];
        let ivars: Vec<(Raw, Raw)> = crate::types::state_ivars(steep, ty)
            .into_iter()
            .map(|(name, value)| (Raw::Str(name), sidecar_value(steep, value)))
            .collect();
        let mut pairs = vec![
            (Raw::Str("class".into()), Raw::Str(to_s(steep, back))),
            (Raw::Str("ivars".into()), Raw::Hash(ivars)),
        ];
        if let Some(contents) = crate::types::state_contents(steep, ty) {
            pairs.push((Raw::Str("contents".into()), sidecar_value(steep, contents)));
        }
        return Raw::Hash(pairs);
    }
    if kind == steep.k.tuple {
        let elements = steep.kids(ty).to_vec();
        let values: Vec<Raw> = elements.iter().map(|&e| sidecar_value(steep, e)).collect();
        if values.iter().all(|v| matches!(v, Raw::Str(_))) {
            return Raw::Str(to_s(steep, ty));
        }
        return Raw::Array(values);
    }
    if kind == steep.k.record {
        let fields = steep.kids(ty).to_vec();
        let mut class_keys = false;
        let values: Vec<(Raw, Raw)> = fields
            .iter()
            .map(|&field| {
                class_keys |= steep.types.text(steep.atom(field)).starts_with("c:");
                let optional = steep.kind(field) == steep.k.optional_field;
                let key = format!(
                    "{}{}",
                    if optional { "?" } else { "" },
                    crate::type_text::record_key_text(steep, field)
                );
                let value = steep.kids(field)[0];
                (Raw::Str(key), sidecar_value(steep, value))
            })
            .collect();
        if !class_keys && values.iter().all(|(_, v)| matches!(v, Raw::Str(_))) {
            return Raw::Str(to_s(steep, ty));
        }
        return Raw::Hash(vec![(Raw::Str("record".into()), Raw::Hash(values))]);
    }
    Raw::Str(to_s(steep, ty))
}

/// `Specializations.sidecar_classes`.
fn sidecar_classes(
    steep: &mut crate::types::Steep,
    states: &[(String, crate::type_env::ClassState)],
) -> WrittenClasses {
    states
        .iter()
        .map(|(name, ivars)| {
            let ivars = ivars
                .iter()
                .map(|(ivar, ty)| {
                    let writable = sidecar_writable(steep, *ty);
                    (ivar.clone(), sidecar_value(steep, writable))
                })
                .collect();
            (name.clone(), ivars)
        })
        .collect()
}

/// `Specializations.sidecar_exit`.
fn sidecar_exit(steep: &mut crate::types::Steep, exit: &Exit) -> crate::postconditions::Raw {
    use crate::postconditions::Raw;
    let mut values = |values: &[(String, Value)]| -> Raw {
        Raw::Hash(
            values
                .iter()
                .map(|(name, value)| {
                    let written = match value {
                        Value::Type(ty) => {
                            let writable = sidecar_writable(steep, *ty);
                            sidecar_value(steep, writable)
                        }
                        Value::Unrepresentable => Raw::Str("!".into()),
                    };
                    (Raw::Str(name.clone()), written)
                })
                .collect(),
        )
    };
    let mut pairs = vec![(Raw::Str("ivars".into()), values(&exit.ivars))];
    if !exit.typed.is_empty() {
        pairs.push((Raw::Str("typed".into()), values(&exit.typed)));
    }
    if !exit.classes.is_empty() {
        pairs.push((
            Raw::Str("classes".into()),
            Raw::Hash(
                exit.classes
                    .iter()
                    .map(|(name, ivars)| (Raw::Str(name.clone()), values(ivars)))
                    .collect(),
            ),
        ));
    }
    if !exit.params.is_empty() {
        pairs.push((Raw::Str("params".into()), values(&exit.params)));
    }
    if exit.keeps_self {
        pairs.push((Raw::Str("keeps_self".into()), Raw::Bool(true)));
    }
    if let Some(name_error) = &exit.name_error {
        pairs.push((Raw::Str("name_error".into()), Raw::Str(name_error.clone())));
    }
    Raw::Hash(pairs)
}

fn same_tuples(a: &Tuples, b: &Tuples, steep: &mut Steep) -> bool {
    a.len() == b.len()
        && a.iter().all(|(key, list)| {
            get(b, key).is_some_and(|other| {
                other.len() == list.len()
                    && list.iter().all(|t| t.position_in(other, steep).is_some())
            })
        })
}

/// `found` as the generations' `seen` key spells it: a hash, so in no
/// order, each type by Steep's `==`.
fn found_key(builder: &mut Builder, found: &Found) -> String {
    let steep = &mut builder.factory.steep;
    let mut lines: Vec<String> = Vec::new();
    for (key, entries) in found {
        for (tuple, ty) in entries {
            lines.push(format!(
                "{key}\u{1}{tuple}\u{1}{}\u{2}",
                equality_text(steep, *ty)
            ));
        }
    }
    lines.sort();
    lines.concat()
}

/// `grown` as the `seen` key spells it: sets of tuples, each by `==`.
fn tuples_key(builder: &mut Builder, tuples: &Tuples) -> String {
    let steep = &mut builder.factory.steep;
    let mut lines: Vec<String> = Vec::new();
    for (key, list) in tuples {
        for arguments in list {
            let arguments = arguments.equality(steep);
            lines.push(format!("{key}\u{1}{}\u{2}", arguments.key(steep)));
        }
    }
    lines.sort();
    lines.concat()
}

fn equality_text(steep: &mut Steep, ty: TypeId) -> String {
    let key = steep.equality_key(ty);
    to_s(steep, key)
}

/// `Hash#==` of two entries of `found`: the same tuples, each with a type
/// `same` as the other's.
fn same_entries(
    a: Option<&Vec<(String, TypeId)>>,
    b: Option<&Vec<(String, TypeId)>>,
    steep: &mut Steep,
) -> bool {
    match (a, b) {
        (Some(a), Some(b)) => {
            a.len() == b.len()
                && a.iter()
                    .all(|(tuple, ty)| get(b, tuple).is_some_and(|other| steep.same(*ty, *other)))
        }
        (a, b) => a.is_none() && b.is_none(),
    }
}

fn same_found(a: &Found, b: &Found, steep: &mut Steep) -> bool {
    a.len() == b.len()
        && a.iter()
            .all(|(key, entries)| same_entries(Some(entries), get(b, key), steep))
}

fn changed_keys(before: &Found, after: &Found, steep: &mut Steep) -> BTreeSet<String> {
    let mut keys = BTreeSet::new();
    for (key, _) in before.iter().chain(after) {
        if !same_entries(get(before, key), get(after, key), steep) {
            keys.insert(key.clone());
        }
    }
    keys
}

fn changed_exit_keys(before: &str, after: &str) -> BTreeSet<String> {
    let parse = |text: &str| -> Vec<(String, String)> {
        text.split('\u{2}')
            .filter(|line| !line.is_empty())
            .filter_map(|line| {
                line.split_once('\u{1}')
                    .map(|(k, rest)| (k.to_string(), rest.to_string()))
            })
            .collect()
    };
    let (before, after) = (parse(before), parse(after));
    let mut keys = BTreeSet::new();
    for (key, _) in before.iter().chain(&after) {
        let mine: Vec<&String> = before
            .iter()
            .filter(|(k, _)| k == key)
            .map(|(_, v)| v)
            .collect();
        let theirs: Vec<&String> = after
            .iter()
            .filter(|(k, _)| k == key)
            .map(|(_, v)| v)
            .collect();
        if mine != theirs {
            keys.insert(key.clone());
        }
    }
    keys
}

fn affected_paths(callees: &[(usize, BTreeSet<String>)], keys: &BTreeSet<String>) -> Vec<usize> {
    if keys.is_empty() {
        return Vec::new();
    }
    callees
        .iter()
        .filter(|(_, called)| !called.is_disjoint(keys))
        .map(|(file, _)| *file)
        .collect()
}

/// `JSON.generate` of a sidecar value, as the trace writes it.
fn raw_json(raw: &crate::postconditions::Raw) -> String {
    use crate::postconditions::Raw;
    match raw {
        Raw::Str(text) | Raw::Other(text) => quote(text),
        Raw::Int(n) => n.to_string(),
        Raw::Bool(b) => b.to_string(),
        Raw::Nil => "null".into(),
        Raw::Array(items) => format!(
            "[{}]",
            items.iter().map(raw_json).collect::<Vec<_>>().join(",")
        ),
        Raw::Hash(pairs) => format!(
            "{{{}}}",
            pairs
                .iter()
                .map(|(k, v)| format!("{}:{}", raw_json(k), raw_json(v)))
                .collect::<Vec<_>>()
                .join(",")
        ),
    }
}

//! `Steep::TypeConstruction#synthesize`, as the fork has it, grown one rung
//! of node kinds at a time (#818, step 4.5). It reads the project's
//! `LiteralMethodRegistry`; the hooks that read any other fork store
//! (postconditions, contracts, specializations, callbacks, the other
//! registries) are the rest of Phase 3, and with those stores empty they do
//! nothing, so they are not here yet.

use std::cell::RefCell;
use std::rc::Rc;
use steep_types::collections::HashMap;

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::{Symbol, TypeId};

use steep_rbs::constant_resolver::{Constant, ConstantResolver, ContextKey};

use crate::builder::Builder;
use crate::local_assignments::Analysis;
use crate::subtyping::{Constraints, R};
use crate::type_env::{Env, TypeEnv};
use crate::types::Steep;

pub(crate) type Id = *const Tree;

/// The prefix of the error a node kind the port does not cover yet gives.
pub const UNSUPPORTED: &str = "unsupported node";

/// What the whole file is read for once: `Source#local_assignments`.
pub struct FileSource<'t> {
    pub tree: &'t Tree,
    pub local_assignments: Analysis,
    /// `Source#accumulators`.
    pub accumulators: crate::accumulators::Analysis<'t>,
    /// `Source#constants`.
    pub constants: HashMap<Id, crate::constants::Written<'t>>,
    /// `Source#mapping`: each node's annotations.
    pub annotations: HashMap<Id, Vec<crate::annotation::Annotation>>,
    /// Each method context's analyses, by its `def` node.
    pub analyses: RefCell<HashMap<Id, Rc<crate::method_context::MethodAnalyses>>>,
    /// Each method context's `HeldIvars`, once built.
    pub held_ivars: RefCell<HashMap<Id, Rc<crate::method_context::HeldIvars>>>,
    /// `# frozen_string_literal: true` among the comments the file starts
    /// with (`ObjectStates.frozen_source?`).
    pub frozen_strings: bool,
    /// The file's text, which a closed block's source is read from.
    pub code: &'t [u8],
    /// The file's path, expanded, as `HarvestedMethods` keys its blocks.
    pub path: String,
    /// `Collector.definitions`, each `def` node's key, once read.
    pub definitions: RefCell<Option<Rc<HashMap<Id, String>>>>,
    /// The file's entry in the module self types sidecar, read only where
    /// `STEEP_MODULE_CONVENTION` is set.
    pub module_self_types: Option<crate::postconditions::Raw>,
}

impl FileSource<'_> {
    /// The character offset Ruby's parser gives the byte offset `begin`.
    pub fn char_offset(&self, begin: u32) -> usize {
        let end = (begin as usize).min(self.code.len());
        String::from_utf8_lossy(&self.code[..end]).chars().count()
    }
}

/// The annotations of each node of `tree`, which `parsed` holds by preorder
/// index.
pub fn annotations_of(
    tree: &Tree,
    parsed: &crate::source::Source,
) -> HashMap<Id, Vec<crate::annotation::Annotation>> {
    let mut nodes = Vec::new();
    crate::constructor_bindings::helpers::each_node(tree, &mut |node| nodes.push(node));
    parsed
        .mapping
        .iter()
        .filter_map(|(index, located)| {
            let list = located.iter().map(|l| l.annotation.clone()).collect();
            index.map(|i| (nodes[i] as Id, list))
        })
        .collect()
}

impl<'t> FileSource<'t> {
    /// The file `parsed` was read from, with each node's annotations.
    pub fn of_parsed(
        tree: &'t Tree,
        parsed: &crate::source::Source,
        code: &'t [u8],
        path: String,
        entry: Option<crate::postconditions::Raw>,
    ) -> FileSource<'t> {
        let mut file = FileSource::new(tree, annotations_of(tree, parsed), code);
        file.path = path;
        file.module_self_types = entry;
        file
    }

    pub fn new(
        tree: &'t Tree,
        annotations: HashMap<Id, Vec<crate::annotation::Annotation>>,
        code: &'t [u8],
    ) -> FileSource<'t> {
        FileSource {
            code,
            path: String::new(),
            definitions: RefCell::new(None),
            module_self_types: None,
            frozen_strings: crate::constructor_bindings::registry::frozen_strings(code),
            tree,
            local_assignments: Analysis::analyze(tree),
            accumulators: crate::accumulators::Analysis::analyze(tree),
            constants: crate::constants::analyze(tree),
            annotations,
            analyses: RefCell::new(HashMap::default()),
            held_ivars: RefCell::new(HashMap::default()),
        }
    }
}

/// What `Typing#add_call` records for a node: the call's kind, the method
/// it named and the type it returned.
#[derive(Clone, Debug)]
pub struct CallRecord {
    pub kind: CallKind,
    /// `call.pure? || KNOWN_PURE_METHODS.superset?(decl names)`.
    pub pure: bool,
    pub method_name: String,
    pub return_type: TypeId,
    pub receiver_type: TypeId,
    /// `MethodIdentity.key` of a typed call.
    pub key: Option<String>,
    /// The method type of the overload a typed call took.
    pub decls: Vec<TypeId>,
    pub decl_locations: Vec<Option<DeclLocation>>,
    /// `attr_method_backing_ivar(method_decls)`.
    pub backing_ivar: Option<String>,
    /// The `Type#method` names of the decls a typed call took.
    pub decl_names: Vec<String>,
    /// `ObjectStates.initialize_call?`.
    pub initializes: bool,
    /// Every decl is an attribute.
    pub attrs: bool,
    /// A decl is annotated `implicitly-returns-nil`.
    pub leaves_nil_out: bool,
    /// `MethodCall::Typed#actual_method_type`, as the port records it.
    pub actual_method_type: Option<TypeId>,
    /// `MethodCall::Special`.
    pub special: bool,
}

/// What a call's decls say beyond its type: the method types, the ivar an
/// attribute reader backs, the decls' names and whether each is an
/// `initialize`.
#[derive(Default)]
pub(crate) struct CallDecls {
    pub special: bool,
    pub actual_method_type: Option<TypeId>,
    pub types: Vec<TypeId>,
    pub locations: Vec<Option<DeclLocation>>,
    pub backing_ivar: Option<String>,
    pub names: Vec<String>,
    pub initializes: bool,
    pub attrs: bool,
    pub leaves_nil_out: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallKind {
    Typed,
    Error,
    NoMethod,
    Untyped,
    Unreachable,
}

/// What `steep stats` reports of a file.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CallCounts {
    pub typed: usize,
    pub untyped: usize,
    pub errors: usize,
}

/// A method type's buffer and where it starts in it, as line and column.
pub type DeclLocation = (steep_rbs::definition::Name, (u32, u32));

/// A diagnostic a check collects before it reports it: its class, its
/// node and what it says beyond them.
pub(crate) type Pending = (&'static str, *const Tree, Option<Note>);

/// A diagnostic `typing.add_error` recorded.
#[derive(Clone, Debug)]
pub struct Error {
    pub class: &'static str,
    pub node: Option<Id>,
    pub note: Option<Rc<Note>>,
}

impl Error {
    pub fn key(&self) -> (&'static str, Option<Id>) {
        (self.class, self.node)
    }
}

/// A type a `#$` comment applies, and where the comment writes it.
pub type Applied = (TypeId, (u32, u32));

/// `AST::Node::TypeApplication`: the `tapp` node, and its types where
/// they validate.
pub struct TypeApplication {
    pub node: Id,
    pub types: Option<Vec<Applied>>,
}

/// What a diagnostic says beyond what its class and node give.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Note {
    /// `header_line`, where the node alone does not spell it.
    pub header: Option<String>,
    /// `location`, as byte offsets, where it is not the node's own;
    /// `Some(None)` for none at all.
    pub range: Option<Option<(u32, u32)>>,
    /// `detail_lines`.
    pub detail: Option<String>,
    /// A mismatch's `actual`.
    pub actual: Option<TypeId>,
}

/// `Typing`'s `call_self_types`, `call_exact_selves`, `call_keyed_selves`,
/// `call_self_ivars` and `call_class_states`: one map per fact, so a call
/// typed again keeps a fact the later typing did not have.
#[derive(Default)]
struct RecordedFacts {
    self_types: HashMap<Id, TypeId>,
    exact_selves: HashMap<Id, TypeId>,
    keyed_selves: HashMap<Id, TypeId>,
    self_ivars: HashMap<Id, Vec<(String, TypeId)>>,
    class_states: HashMap<Id, Vec<(String, crate::type_env::ClassState)>>,
    forwarded: HashMap<Id, crate::arguments::Arguments>,
    handed_selves: HashMap<Id, TypeId>,
    receivers: HashMap<Id, Vec<(TypeId, crate::call_facts::CallFacts)>>,
}

impl RecordedFacts {
    /// `add_call`: the self type always, each other fact only where the
    /// call has one.
    fn insert(&mut self, id: Id, facts: crate::call_facts::CallFacts) {
        self.self_types.insert(id, facts.self_type);
        if let Some(exact_self) = facts.exact_self {
            self.exact_selves.insert(id, exact_self);
        }
        if let Some(keyed_self) = facts.keyed_self {
            self.keyed_selves.insert(id, keyed_self);
        }
        if let Some(forwarded) = facts.forwarded {
            self.forwarded.insert(id, forwarded);
        }
        if let Some(handed_self) = facts.handed_self {
            self.handed_selves.insert(id, handed_self);
        }
        if !facts.receivers.is_empty() {
            self.receivers.insert(id, facts.receivers);
        }
        if !facts.self_ivars.is_empty() {
            self.self_ivars.insert(id, facts.self_ivars);
        }
        if !facts.class_states.is_empty() {
            self.class_states.insert(id, facts.class_states);
        }
    }

    fn extend(&mut self, other: RecordedFacts) {
        self.self_types.extend(other.self_types);
        self.handed_selves.extend(other.handed_selves);
        self.receivers.extend(other.receivers);
        self.exact_selves.extend(other.exact_selves);
        self.keyed_selves.extend(other.keyed_selves);
        self.forwarded.extend(other.forwarded);
        self.self_ivars.extend(other.self_ivars);
        self.class_states.extend(other.class_states);
    }
}

#[derive(Default)]
pub(crate) struct Layer {
    arms: HashMap<Id, Option<crate::contents::Arm>>,
    /// In the order nodes were first typed, which `each_typing` walks.
    types: indexmap::IndexMap<Id, TypeId>,
    calls: indexmap::IndexMap<Id, CallRecord>,
    /// What `add_call` records of where each call was made.
    facts: RecordedFacts,
    errors: Vec<Error>,
    dead_clauses: steep_types::collections::HashSet<Id>,
    iterations: HashMap<Id, Option<Rc<Vec<crate::contents::PassRecord>>>>,
    vouched: HashMap<Id, TypeId>,
    nominals: HashMap<Id, TypeId>,
    unwidened: HashMap<Id, Vec<(String, TypeId)>>,
    /// `block_exits`: the env each block body left.
    block_exits: HashMap<Id, Rc<crate::type_env::TypeEnv>>,
    /// `exit_ivars`: what each body checked under a call left, by its `def`.
    exit_ivars: HashMap<Id, crate::specializations::Exit>,
    /// `class_exits`: what each class body left its hash memos holding.
    class_exits: crate::specializations::ClassExits,
    /// `pass_typings`: the typing of each pass an iteration was checked
    /// in, by the block call, kept apart from this one.
    pass_typings: indexmap::IndexMap<Id, Vec<Layer>>,
    /// `defined_classes`: the classes and modules whose bodies the file
    /// opens, and `coded_classes`, those of them a body runs code in.
    defined_classes: indexmap::IndexSet<String>,
    coded_classes: indexmap::IndexSet<String>,
    /// `asked_classes`: the classes whose state a call asked the env for.
    asked_classes: std::collections::BTreeSet<String>,
    /// `started_loaded`: whether a body started from the class states the
    /// load leaves.
    started_loaded: bool,
    /// The block calls whose method type gives the block a `self`.
    rebinding: steep_types::collections::HashSet<Id>,
    /// `jump_envs`: the env each `break` and `return` left with.
    jump_envs: HashMap<Id, Rc<crate::type_env::TypeEnv>>,
    /// `explicit_supers`: the `super(...)` each bare `super` was checked
    /// as, a node `keep` holds.
    explicit_supers: HashMap<Id, Id>,
    branch_envs: HashMap<Id, BranchEnvs>,
    /// `contract_call_sites`: each contracted call and whether it satisfied
    /// the contract.
    contract_call_sites: Vec<(String, bool)>,
    /// `precondition_obligations`: what a method inherits of the contracts
    /// its body calls.
    precondition_obligations: Vec<(String, crate::contracts::Expr)>,
    /// `contract_receiver_types`: the receiver each contracted call passed,
    /// as `to_s` writes it.
    contract_receiver_types: Vec<(String, String)>,
    /// `source_index`'s definitions: each name as `to_s` writes it, a
    /// constant's or a method's, with the node that defines it.
    definitions: indexmap::IndexSet<(Rc<str>, Id)>,
    /// `source_index`'s references: the name each superclass resolved to.
    superclasses: HashMap<Id, Rc<str>>,
    /// `cursor_context`.
    cursor: Option<crate::cursor::CursorData>,
}

/// `branch_envs`: the env an `if` was entered with, and the envs its
/// condition left for each branch.
#[derive(Clone)]
pub struct BranchEnvs {
    pub entry: crate::type_env::Env,
    pub truthy: crate::type_env::Env,
    pub falsy: crate::type_env::Env,
}

/// `Typing`: each node's type, call and the errors reported, by node
/// identity, in layers: `new_child` opens one, `save` merges it into the one
/// below, `discard` drops it.
pub struct Typing {
    layers: Vec<Layer>,
    /// What the typing knew before the call being replayed, as far as the
    /// method context's analyses read it: types of `if` conditions, and the
    /// method keys of typed calls.
    pub outer_types: HashMap<Id, TypeId>,
    pub outer_call_keys: HashMap<Id, String>,
    /// The arm each conditional took, the passes each loop made and what the
    /// checker vouched for a call, as `Accumulators::Contents` reads them.
    pub outer_arms: HashMap<Id, crate::contents::Arm>,
    pub outer_iterations: HashMap<Id, Option<Rc<Vec<crate::contents::PassRecord>>>>,
    pub outer_vouched: HashMap<Id, TypeId>,
    /// `source_index`'s constant references: the name each `const` node
    /// resolved to.
    pub references: HashMap<Id, Rc<str>>,
    /// `TypeApplication#types?` of each call written with `#$ T, …`, by the
    /// call's node: each type and where the comment writes it; `None` where
    /// a type does not validate.
    pub type_applications: HashMap<Id, Rc<TypeApplication>>,
    /// Nodes whose recorded type names a type the port does not have.
    pub outer_unrepresentable: steep_types::collections::HashSet<Id>,
    /// The truthy and falsy envs of every `Logic::Env` type, those a record
    /// hands in and those the construction makes.
    pub logic_envs: HashMap<TypeId, (Env, Env)>,
    /// The `Logic::Env` types the construction made, in order: the atom of
    /// each is `r:<index>`.
    pub logic_made: Vec<TypeId>,
    /// The interpreter's map from a copied node's children to the originals.
    shared: RefCell<HashMap<Id, Id>>,
    /// The nodes the construction made, kept so that no other node takes
    /// the identity one of them was typed under. Boxed: a root moved out of
    /// its box would free the address it was typed at.
    #[allow(clippy::vec_box)]
    made: Vec<Box<Tree>>,
    /// How many `case` subjects `CaseWhen` named a local for.
    case_variables: usize,
    /// `record_branch_envs?`.
    pub record_branch_envs: bool,
    /// `cursor_context.index`: the byte offset whose context is kept.
    pub cursor: Option<u32>,
}

impl Default for Typing {
    fn default() -> Typing {
        Typing {
            layers: vec![Layer::default()],
            outer_types: HashMap::default(),
            outer_call_keys: HashMap::default(),
            outer_arms: HashMap::default(),
            outer_iterations: HashMap::default(),
            outer_vouched: HashMap::default(),
            references: HashMap::default(),
            type_applications: HashMap::default(),
            outer_unrepresentable: steep_types::collections::HashSet::default(),
            logic_envs: HashMap::default(),
            logic_made: Vec::new(),
            shared: RefCell::new(HashMap::default()),
            made: Vec::new(),
            case_variables: 0,
            record_branch_envs: false,
            cursor: None,
        }
    }
}

impl Layer {
    pub(crate) fn errors_empty(&self) -> bool {
        self.errors.is_empty()
    }

    pub(crate) fn into_errors(self) -> Vec<Error> {
        self.errors
    }

    /// `join_branches!`: the types `others` gave the nodes, joined into
    /// this layer's, and only the call facts every branch agrees on.
    pub(crate) fn join_branches(&mut self, others: &[Layer], steep: &mut Steep) {
        for other in others.iter().rev() {
            for (node, &ty) in &other.types {
                let joined = match self.types.get(node) {
                    Some(&mine) => steep.union(&[ty, mine]),
                    None => ty,
                };
                self.types.insert(*node, joined);
            }
            for (node, &theirs) in &other.facts.self_types {
                let joined = match self.facts.self_types.get(node) {
                    Some(&mine) => steep.union(&[theirs, mine]),
                    None => theirs,
                };
                self.facts.self_types.insert(*node, joined);
            }
            let theirs = &other.facts;
            let mine = &mut self.facts;
            mine.exact_selves
                .retain(|node, fact| theirs.exact_selves.get(node) == Some(fact));
            mine.keyed_selves
                .retain(|node, fact| theirs.keyed_selves.get(node) == Some(fact));
            mine.receivers
                .retain(|node, fact| theirs.receivers.get(node) == Some(fact));
            mine.self_ivars
                .retain(|node, fact| theirs.self_ivars.get(node) == Some(fact));
            mine.class_states
                .retain(|node, fact| theirs.class_states.get(node) == Some(fact));
        }
    }

    pub(crate) fn type_of(&self, node: &Tree) -> Option<TypeId> {
        self.types.get(&(node as Id)).copied()
    }

    pub(crate) fn jump_env_of(&self, node: &Tree) -> Option<Rc<crate::type_env::TypeEnv>> {
        self.jump_envs.get(&(node as Id)).cloned()
    }
}

impl Typing {
    /// The errors the current typing reported, without the ones below it.
    pub(crate) fn current_errors(&self) -> &[Error] {
        &self.layers.last().expect("a typing").errors
    }

    pub(crate) fn push_error(&mut self, error: Error) {
        self.top().errors.push(error);
    }

    /// Removes the layer `new_child` opened, to `merge` later or drop.
    pub(crate) fn take_child(&mut self) -> Layer {
        self.layers.pop().expect("a child typing")
    }

    /// `save!` of a layer `take_child` removed.
    pub(crate) fn merge(&mut self, layer: Layer) {
        let below = self.top();
        below.arms.extend(layer.arms);
        below.types.extend(layer.types);
        below.calls.extend(layer.calls);
        below.facts.extend(layer.facts);
        below.errors.extend(layer.errors);
        below.dead_clauses.extend(layer.dead_clauses);
        below.iterations.extend(layer.iterations);
        below.vouched.extend(layer.vouched);
        below.nominals.extend(layer.nominals);
        below.unwidened.extend(layer.unwidened);
        below.block_exits.extend(layer.block_exits);
        below.exit_ivars.extend(layer.exit_ivars);
        below.class_exits.extend(layer.class_exits);
        below.pass_typings.extend(layer.pass_typings);
        below.defined_classes.extend(layer.defined_classes);
        below.coded_classes.extend(layer.coded_classes);
        below.asked_classes.extend(layer.asked_classes);
        below.started_loaded |= layer.started_loaded;
        below.rebinding.extend(layer.rebinding);
        below.jump_envs.extend(layer.jump_envs);
        below.explicit_supers.extend(layer.explicit_supers);
        below.branch_envs.extend(layer.branch_envs);
        below.contract_call_sites.extend(layer.contract_call_sites);
        below
            .precondition_obligations
            .extend(layer.precondition_obligations);
        below
            .contract_receiver_types
            .extend(layer.contract_receiver_types);
        below.definitions.extend(layer.definitions);
        below.superclasses.extend(layer.superclasses);
        if let Some(data) = layer.cursor {
            self.set_cursor_data(data);
        }
    }

    /// `source_index.add_definition`.
    pub(crate) fn add_definition(&mut self, name: &str, node: &Tree) {
        self.top().definitions.insert((Rc::from(name), node as Id));
    }

    /// `source_index.add_reference`.
    fn add_reference(&mut self, name: &str, node: &Tree) {
        let id = self.original(node);
        self.references.insert(id, Rc::from(name));
    }

    /// `source_index.add_reference` of a superclass.
    pub(crate) fn add_superclass(&mut self, name: &str, node: &Tree) {
        self.top().superclasses.insert(node as Id, Rc::from(name));
    }

    /// `source_index.reference(constant_node:)`: the constant `node` names or
    /// defines.
    pub fn constant_name(&self, node: &Tree) -> Option<Rc<str>> {
        let id = node as Id;
        self.references
            .get(&id)
            .or_else(|| {
                self.layers
                    .iter()
                    .find_map(|layer| layer.superclasses.get(&id))
            })
            .or_else(|| {
                self.layers
                    .iter()
                    .flat_map(|layer| layer.definitions.iter())
                    .find_map(|(name, defined)| (*defined == id).then_some(name))
            })
            .cloned()
    }

    pub(crate) fn cursor_data(&mut self) -> &mut Option<crate::cursor::CursorData> {
        &mut self.top().cursor
    }

    /// `cursor_context.context`.
    pub fn cursor_context(&self) -> Option<&Context> {
        let (_, context) = self.layers.last()?.cursor.as_ref()?;
        Some(context)
    }

    pub fn definitions(&self) -> impl Iterator<Item = (&str, Id)> + '_ {
        self.layers
            .iter()
            .flat_map(|layer| layer.definitions.iter())
            .map(|(name, node)| (&**name, *node))
    }

    /// How many calls the check recorded of each kind.
    pub fn call_counts(&self) -> CallCounts {
        let mut counts = CallCounts::default();
        for call in self.layers.iter().flat_map(|layer| layer.calls.values()) {
            match call.kind {
                CallKind::Typed => counts.typed += 1,
                CallKind::Untyped => counts.untyped += 1,
                CallKind::Error | CallKind::NoMethod => counts.errors += 1,
                CallKind::Unreachable => {}
            }
        }
        counts
    }

    /// `observe_contract_call_site`.
    pub(crate) fn observe_contract_call_site(&mut self, key: &str, satisfied: bool) {
        self.top()
            .contract_call_sites
            .push((key.to_string(), satisfied));
    }

    /// `observe_precondition_obligation`.
    pub(crate) fn observe_precondition_obligation(
        &mut self,
        key: &str,
        expr: crate::contracts::Expr,
    ) {
        self.top()
            .precondition_obligations
            .push((key.to_string(), expr));
    }

    /// `observe_contract_receiver_type`.
    pub(crate) fn observe_contract_receiver_type(&mut self, key: &str, ty: String) {
        self.top()
            .contract_receiver_types
            .push((key.to_string(), ty));
    }

    /// `contract_call_sites`, `precondition_obligations` and
    /// `contract_receiver_types`, outermost layer first.
    #[allow(clippy::type_complexity)]
    pub fn contract_records(
        &self,
    ) -> (
        Vec<(String, bool)>,
        Vec<(String, crate::contracts::Expr)>,
        Vec<(String, String)>,
    ) {
        let mut records = (Vec::new(), Vec::new(), Vec::new());
        for layer in &self.layers {
            records.0.extend(layer.contract_call_sites.iter().cloned());
            records
                .1
                .extend(layer.precondition_obligations.iter().cloned());
            records
                .2
                .extend(layer.contract_receiver_types.iter().cloned());
        }
        records
    }

    /// `add_jump_env`.
    pub(crate) fn add_jump_env(&mut self, node: &Tree, env: Rc<crate::type_env::TypeEnv>) {
        let id = self.original(node);
        self.top().jump_envs.insert(id, env);
    }

    /// `record_branch_envs`.
    pub(crate) fn add_branch_envs(&mut self, node: &Tree, envs: BranchEnvs) {
        if self.record_branch_envs {
            let id = self.original(node);
            self.top().branch_envs.insert(id, envs);
        }
    }

    pub fn branch_envs_of(&self, node: &Tree) -> Option<&BranchEnvs> {
        let id = self.resolved(node);
        self.layers
            .iter()
            .rev()
            .find_map(|layer| layer.branch_envs.get(&id))
    }

    /// `jump_env_of`.
    pub(crate) fn jump_env_of(&self, node: &Tree) -> Option<Rc<crate::type_env::TypeEnv>> {
        let id = self.resolved(node);
        self.layers
            .iter()
            .rev()
            .find_map(|layer| layer.jump_envs.get(&id).cloned())
    }

    pub(crate) fn add_block_exit(&mut self, node: &Tree, env: Rc<crate::type_env::TypeEnv>) {
        let id = self.original(node);
        self.top().block_exits.insert(id, env);
    }

    /// `add_explicit_super`.
    pub(crate) fn add_explicit_super(&mut self, zsuper: &Tree, super_node: &Tree) {
        let id = self.original(zsuper);
        self.top().explicit_supers.insert(id, super_node as Id);
    }

    /// `explicit_super_of`: the `super(...)` a bare `super` was checked as.
    pub(crate) fn explicit_super_of(&self, node: &Tree) -> Option<&Tree> {
        let id = self.resolved(node);
        let found = self
            .layers
            .iter()
            .rev()
            .find_map(|layer| layer.explicit_supers.get(&id).copied())?;
        // SAFETY: a node `keep` holds for as long as the typing lives.
        Some(unsafe { &*found })
    }

    /// `Collector.written_super`: the bare `super` the source writes, for
    /// the `super(...)` it was checked as.
    pub(crate) fn written_super(&self, node: Id) -> Id {
        self.layers
            .iter()
            .rev()
            .find_map(|layer| {
                layer
                    .explicit_supers
                    .iter()
                    .find(|(_, explicit)| **explicit == node)
                    .map(|(zsuper, _)| *zsuper)
            })
            .unwrap_or(node)
    }

    /// The node a call recorded at `node` was checked as: the `super(...)`
    /// a bare `super` stands for, where it was.
    pub(crate) fn checked_call_node(&self, node: &Tree) -> *const Tree {
        if node.kind != "zsuper" {
            return node;
        }
        self.explicit_super_of(node)
            .map_or(node as *const Tree, |explicit| explicit as *const Tree)
    }

    pub(crate) fn block_exit_of(&self, node: &Tree) -> Option<Rc<crate::type_env::TypeEnv>> {
        let id = self.resolved(node);
        self.layers
            .iter()
            .rev()
            .find_map(|layer| layer.block_exits.get(&id).cloned())
    }

    pub(crate) fn add_rebinding(&mut self, node: &Tree) {
        let id = self.original(node);
        self.top().rebinding.insert(id);
    }

    pub(crate) fn rebinds(&self, node: &Tree) -> bool {
        let id = self.resolved(node);
        self.layers
            .iter()
            .any(|layer| layer.rebinding.contains(&id))
    }

    pub fn type_of(&self, node: &Tree) -> Option<TypeId> {
        let id = self.resolved(node);
        self.layers
            .iter()
            .rev()
            .find_map(|layer| layer.types.get(&id).copied())
            .or_else(|| self.outer_types.get(&id).copied())
    }

    /// `KeptSelf.typings_reaching`, as what each typing gives `node`: one
    /// per pass of every loop around it that `record_iterations` expanded,
    /// or this typing's where none did. A pass reads what it did not type
    /// itself from the typings around it.
    pub(crate) fn types_reaching(&self, node: &Tree) -> Vec<Option<TypeId>> {
        let mut found = Vec::new();
        let base = self.type_of(node);
        let own = |layer: &Layer, id: Id| layer.types.get(&id).copied();
        self.reach_through(&self.layers[0], node, base, &own, &mut found);
        found
    }

    /// The call each typing of `types_reaching` recorded at `node`.
    pub(crate) fn calls_reaching<'s>(&'s self, node: &Tree) -> Vec<Option<&'s CallRecord>> {
        let mut found = Vec::new();
        let base = self.call_of(node);
        let own = |layer: &'s Layer, id: Id| layer.calls.get(&id);
        self.reach_through(&self.layers[0], node, base, &own, &mut found);
        found
    }

    fn reach_through<'s, T: Copy>(
        &'s self,
        layer: &'s Layer,
        node: &Tree,
        outer: Option<T>,
        own: &dyn Fn(&'s Layer, Id) -> Option<T>,
        found: &mut Vec<Option<T>>,
    ) {
        let id = self.resolved(node);
        let own_here = own(layer, id).or(outer);
        let around = layer
            .pass_typings
            .iter()
            .filter(|(&loop_id, _)| loop_id != id)
            .filter_map(|(&loop_id, passes)| {
                // SAFETY: a loop node of the checked tree.
                let loop_node = unsafe { &*loop_id };
                let body = loop_node.node(2)?;
                inside(body, node).then(|| {
                    let size = loop_node
                        .loc
                        .as_ref()
                        .and_then(|loc| loc.expression)
                        .map_or(0, |range| range.end - range.begin);
                    (size, passes)
                })
            })
            .max_by_key(|(size, _)| *size);
        match around {
            Some((_, passes)) => {
                for pass in passes {
                    self.reach_through(pass, node, own_here, own, found);
                }
            }
            None => found.push(own_here),
        }
    }

    /// The method key of the typed call at `node`.
    pub fn call_key(&self, node: &Tree) -> Option<String> {
        match self.call_of(node) {
            Some(call) if call.kind == CallKind::Typed => call.key.clone(),
            Some(_) => None,
            None => self.outer_call_keys.get(&(node as Id)).cloned(),
        }
    }

    /// `arm_of`.
    pub fn arm_of(&self, node: &Tree) -> Option<crate::contents::Arm> {
        let id = self.resolved(node);
        for layer in self.layers.iter().rev() {
            if let Some(arm) = layer.arms.get(&id) {
                return *arm;
            }
        }
        self.outer_arms.get(&id).copied()
    }

    /// `add_arm`.
    pub(crate) fn add_arm(&mut self, node: &Tree, arm: Option<crate::contents::Arm>) {
        let id = self.original(node);
        self.top().arms.insert(id, arm);
    }

    /// A `Logic::Env` over `ty`, with the envs each branch of it narrows to.
    pub(crate) fn make_logic_env(
        &mut self,
        steep: &mut crate::types::Steep,
        truthy: Env,
        falsy: Env,
        ty: TypeId,
    ) -> TypeId {
        let atom = format!("r:{}", self.logic_made.len());
        let logic = steep.intern(steep.k.logic_env, &atom, &[ty]);
        self.logic_made.push(logic);
        self.logic_envs.insert(logic, (truthy, falsy));
        logic
    }

    /// `iterations_of`.
    pub fn iterations_of(&self, node: &Tree) -> Option<Rc<Vec<crate::contents::PassRecord>>> {
        let id = self.resolved(node);
        self.layers
            .iter()
            .rev()
            .find_map(|layer| layer.iterations.get(&id))
            .or_else(|| self.outer_iterations.get(&id))
            .cloned()
            .flatten()
    }

    /// `add_iterations`.
    pub(crate) fn add_iterations(
        &mut self,
        node: &Tree,
        passes: Option<Rc<Vec<crate::contents::PassRecord>>>,
    ) {
        let id = self.original(node);
        self.top().iterations.insert(id, passes);
    }

    /// `add_vouched`.
    pub(crate) fn add_vouched(&mut self, node: &Tree, ty: TypeId) {
        let id = self.original(node);
        self.top().vouched.insert(id, ty);
    }

    /// `add_nominal`.
    pub(crate) fn add_nominal(&mut self, node: &Tree, ty: TypeId) {
        let id = self.original(node);
        self.top().nominals.insert(id, ty);
    }

    /// `nominal_of`.
    pub(crate) fn nominal_of(&self, node: &Tree) -> Option<TypeId> {
        let id = self.resolved(node);
        self.layers
            .iter()
            .rev()
            .find_map(|layer| layer.nominals.get(&id))
            .copied()
    }

    /// `add_unwidened`: the literals a loop or block body's locals held
    /// before they were widened for it.
    pub(crate) fn add_unwidened(&mut self, node: &Tree, unwidened: Vec<(String, TypeId)>) {
        let id = self.original(node);
        let slot = self.top().unwidened.entry(id).or_default();
        for (name, ty) in unwidened {
            if !slot.iter().any(|(n, _)| *n == name) {
                slot.push((name, ty));
            }
        }
    }

    /// `unwidened_of`.
    pub(crate) fn unwidened_of(&self, node: &Tree) -> Option<Vec<(String, TypeId)>> {
        let id = self.resolved(node);
        self.layers
            .iter()
            .rev()
            .find_map(|layer| layer.unwidened.get(&id))
            .cloned()
    }

    /// `Err` where the type recorded for `node` before the call is one the
    /// port does not have.
    pub fn representable(&self, node: &Tree) -> Res<()> {
        if self.outer_unrepresentable.contains(&(node as Id)) && self.type_of(node).is_none() {
            return Err(format!("{UNSUPPORTED} a recorded type outside the port"));
        }
        Ok(())
    }

    /// `source_index.reference(constant_node:)`.
    pub fn reference(&self, node: &Tree) -> Option<Rc<str>> {
        self.references.get(&self.resolved(node)).cloned()
    }

    /// `vouched_of`.
    pub fn vouched_of(&self, node: &Tree) -> Option<TypeId> {
        let id = self.resolved(node);
        self.layers
            .iter()
            .rev()
            .find_map(|layer| layer.vouched.get(&id))
            .or_else(|| self.outer_vouched.get(&id))
            .copied()
    }

    pub fn call_of(&self, node: &Tree) -> Option<&CallRecord> {
        let id = self.resolved(node);
        self.layers
            .iter()
            .rev()
            .find_map(|layer| layer.calls.get(&id))
    }

    /// The facts `add_call` recorded of where the call at `node` was made,
    /// each as the nearest layer recorded it.
    pub(crate) fn facts_of(&self, node: &Tree) -> Option<crate::call_facts::CallFacts> {
        let id = self.resolved(node);
        let layers = || self.layers.iter().rev().map(|layer| &layer.facts);
        Some(crate::call_facts::CallFacts {
            self_type: *layers().find_map(|facts| facts.self_types.get(&id))?,
            exact_self: layers()
                .find_map(|facts| facts.exact_selves.get(&id))
                .copied(),
            keyed_self: layers()
                .find_map(|facts| facts.keyed_selves.get(&id))
                .copied(),
            self_ivars: layers()
                .find_map(|facts| facts.self_ivars.get(&id))
                .cloned()
                .unwrap_or_default(),
            class_states: layers()
                .find_map(|facts| facts.class_states.get(&id))
                .cloned()
                .unwrap_or_default(),
            forwarded: layers().find_map(|facts| facts.forwarded.get(&id)).cloned(),
            handed_self: layers()
                .find_map(|facts| facts.handed_selves.get(&id))
                .copied(),
            receivers: layers()
                .find_map(|facts| facts.receivers.get(&id))
                .cloned()
                .unwrap_or_default(),
        })
    }

    pub(crate) fn add_call_facts(&mut self, node: &Tree, facts: crate::call_facts::CallFacts) {
        let id = self.original(node);
        self.top().facts.insert(id, facts);
    }

    fn top(&mut self) -> &mut Layer {
        self.layers.last_mut().expect("a typing layer")
    }

    /// The node a copy's part stands for, for a read.
    fn resolved(&self, node: &Tree) -> Id {
        let id = node as Id;
        self.shared.borrow().get(&id).copied().unwrap_or(id)
    }

    /// The node the source's analyses know `node` as: a copy's part is the
    /// node it shares, as `node.updated` keeps it.
    pub(crate) fn source_id(&self, node: &Tree) -> Id {
        self.resolved(node)
    }

    /// The node a copy's part stands for, as `node.updated` shares it.
    fn original(&mut self, node: &Tree) -> Id {
        let id = node as Id;
        self.shared.get_mut().get(&id).copied().unwrap_or(id)
    }

    pub(crate) fn add_typing(&mut self, node: &Tree, ty: TypeId) {
        let id = self.original(node);
        self.top().types.insert(id, ty);
    }

    pub(crate) fn add_call(&mut self, node: &Tree, call: CallRecord) {
        let id = self.original(node);
        self.top().calls.insert(id, call);
    }

    /// `add_exit_ivars`, on the root typing.
    pub(crate) fn add_exit_ivars(&mut self, node: &Tree, exit: crate::specializations::Exit) {
        self.layers[0].exit_ivars.insert(node as Id, exit);
    }

    /// `add_pass_typing`.
    pub(crate) fn add_pass_typing(&mut self, node: &Tree, layer: Layer) {
        self.expand(node).push(layer);
    }

    /// `expand`: the passes of the iteration at `node`, known to be checked
    /// once per element even where there are none.
    pub(crate) fn expand(&mut self, node: &Tree) -> &mut Vec<Layer> {
        self.top().pass_typings.entry(node as Id).or_default()
    }

    /// Takes every pass typing the innermost layer holds, to read each as
    /// a child of this typing, and `restore_pass_typings` puts them back.
    pub(crate) fn take_pass_typings(&mut self) -> indexmap::IndexMap<Id, Vec<Layer>> {
        std::mem::take(&mut self.top().pass_typings)
    }

    pub(crate) fn restore_pass_typings(&mut self, passes: indexmap::IndexMap<Id, Vec<Layer>>) {
        self.top().pass_typings = passes;
    }

    /// `pass_typings_of`: takes the passes the iteration at `node` was
    /// checked in, from the innermost layer that holds them, to read each
    /// as a child of this typing; `restore_passes_of` puts them back.
    pub(crate) fn take_passes_of(&mut self, node: &Tree) -> Option<Vec<Layer>> {
        let id = node as Id;
        let layer = self
            .layers
            .iter_mut()
            .rev()
            .find(|layer| layer.pass_typings.contains_key(&id))?;
        layer.pass_typings.get_mut(&id).map(std::mem::take)
    }

    pub(crate) fn restore_passes_of(&mut self, node: &Tree, passes: Vec<Layer>) {
        let id = node as Id;
        if let Some(layer) = self
            .layers
            .iter_mut()
            .rev()
            .find(|layer| layer.pass_typings.contains_key(&id))
        {
            layer.pass_typings.insert(id, passes);
        }
    }

    /// Opens `layer` as the innermost one, a child of this typing.
    pub(crate) fn enter_layer(&mut self, layer: Layer) {
        self.layers.push(layer);
    }

    /// The nodes the innermost layer typed, in the order first typed.
    pub(crate) fn top_typings(&self) -> Vec<Id> {
        self.layers
            .last()
            .map_or_else(Vec::new, |layer| layer.types.keys().copied().collect())
    }

    /// The calls the innermost layer recorded.
    pub(crate) fn top_call_nodes(&self) -> Vec<Id> {
        self.layers
            .last()
            .map_or_else(Vec::new, |layer| layer.calls.keys().copied().collect())
    }

    /// `add_class_exit`.
    pub(crate) fn add_class_exit(&mut self, name: String, ivars: Vec<(String, Option<TypeId>)>) {
        self.top().class_exits.insert(name, ivars);
    }

    pub(crate) fn add_defined_class(&mut self, name: String, coded: bool) {
        let top = self.top();
        if coded {
            top.coded_classes.insert(name.clone());
        }
        top.defined_classes.insert(name);
    }

    pub(crate) fn ask_classes(&mut self, names: impl IntoIterator<Item = String>) {
        self.top().asked_classes.extend(names);
    }

    pub(crate) fn start_loaded(&mut self) {
        self.top().started_loaded = true;
    }

    pub fn defined_classes(&self) -> &indexmap::IndexSet<String> {
        &self.layers[0].defined_classes
    }

    pub fn coded_classes(&self) -> &indexmap::IndexSet<String> {
        &self.layers[0].coded_classes
    }

    pub fn asked_classes(&self) -> &std::collections::BTreeSet<String> {
        &self.layers[0].asked_classes
    }

    pub fn started_loaded(&self) -> bool {
        self.layers[0].started_loaded
    }

    /// `class_exits`, once the check is done.
    pub fn class_exits(&self) -> &crate::specializations::ClassExits {
        &self.layers[0].class_exits
    }

    /// `exit_ivars_of`.
    pub fn exit_ivars_of(&self, node: &Tree) -> Option<&crate::specializations::Exit> {
        self.layers
            .iter()
            .rev()
            .find_map(|layer| layer.exit_ivars.get(&(node as Id)))
    }

    /// `method_calls`: every node a call is recorded at.
    pub fn call_nodes(&self) -> Vec<Id> {
        let mut nodes: Vec<Id> = Vec::new();
        for layer in &self.layers {
            nodes.extend(layer.calls.keys().copied());
        }
        nodes
    }

    /// `each_typing`: each node typed, in the order first typed.
    pub fn each_typing(&self) -> impl Iterator<Item = (Id, TypeId)> + '_ {
        self.layers[0].types.iter().map(|(&node, &ty)| (node, ty))
    }

    /// `add_dead_clause`.
    pub(crate) fn add_dead_clause(&mut self, node: &Tree) {
        self.top().dead_clauses.insert(node as Id);
    }

    /// Keeps a node the construction made, once it is done with it.
    pub(crate) fn keep(&mut self, node: Box<Tree>) {
        self.made.push(node);
    }

    /// `"__case_when:#{SecureRandom.alphanumeric(5)}__"`, numbered instead of
    /// random.
    pub(crate) fn case_variable(&mut self) -> String {
        self.case_variables += 1;
        format!("__case_when:{:05}__", self.case_variables)
    }

    /// The errors a layer `take_child` removed reported.
    pub(crate) fn layer_errors(layer: &Layer) -> usize {
        layer.errors.len()
    }

    /// The errors a layer `take_child` removed reported, each by its class
    /// and node.
    pub(crate) fn layer_error_keys(layer: &Layer) -> Vec<(&'static str, Option<Id>)> {
        layer.errors.iter().map(Error::key).collect()
    }

    /// How many errors the innermost layer holds.
    pub(crate) fn top_errors(&self) -> usize {
        self.layers.last().map_or(0, |layer| layer.errors.len())
    }

    /// Keeps, of the innermost layer's errors from `from` on, those `keep`
    /// accepts.
    pub(crate) fn retain_top_errors(
        &mut self,
        from: usize,
        keep: impl Fn(&(&'static str, Option<Id>)) -> bool,
    ) {
        let errors = &mut self.top().errors;
        let tail: Vec<_> = errors
            .drain(from..)
            .filter(|error| keep(&error.key()))
            .collect();
        errors.extend(tail);
    }

    pub(crate) fn layer_call<'l>(layer: &'l Layer, node: &Tree) -> Option<&'l CallRecord> {
        layer.calls.get(&(node as Id))
    }

    pub fn add_error(&mut self, class: &'static str, node: &Tree) {
        let id = self.original(node);
        self.top().errors.push(Error {
            class,
            node: Some(id),
            note: None,
        });
    }

    /// `add_error` of a diagnostic a check collected.
    pub(crate) fn add_pending(&mut self, pending: &Pending) {
        let (class, at, note) = pending;
        // SAFETY: every pending error's node is a node of the tree being
        // checked or one the typing keeps.
        let node = unsafe { &**at };
        match note {
            Some(note) => self.add_noted_error(class, node, note.clone()),
            None => self.add_error(class, node),
        }
    }

    /// `add_error` of a diagnostic whose message or location needs more
    /// than its node.
    pub fn add_noted_error(&mut self, class: &'static str, node: &Tree, note: Note) {
        let id = self.original(node);
        self.top().errors.push(Error {
            class,
            node: Some(id),
            note: Some(Rc::new(note)),
        });
    }

    /// `Flow#unreachable_ranges`' nodes: those reported unreachable, and
    /// the dead clauses.
    pub(crate) fn dead_nodes(&self) -> Vec<Id> {
        let mut dead: Vec<Id> = self
            .errors()
            .into_iter()
            .filter(|(class, _)| {
                matches!(
                    *class,
                    "Ruby::UnreachableBranch" | "Ruby::UnreachableValueBranch"
                )
            })
            .filter_map(|(_, node)| node)
            .collect();
        for layer in &self.layers {
            dead.extend(layer.dead_clauses.iter().copied());
        }
        dead
    }

    /// Every error reported, outermost layer first.
    pub fn errors(&self) -> Vec<(&'static str, Option<Id>)> {
        self.layers
            .iter()
            .flat_map(|l| l.errors.iter().map(Error::key))
            .collect()
    }

    /// Every diagnostic reported, outermost layer first.
    pub fn diagnostics(&self) -> Vec<Error> {
        self.layers
            .iter()
            .flat_map(|l| l.errors.iter().cloned())
            .collect()
    }

    pub(crate) fn new_child(&mut self) {
        self.layers.push(Layer::default());
    }
}

impl crate::logic::LogicTyping for Typing {
    fn logic_type_of(&self, node: Id) -> Option<TypeId> {
        self.layers
            .iter()
            .rev()
            .find_map(|layer| layer.types.get(&node).copied())
            .or_else(|| self.outer_types.get(&node).copied())
    }

    fn logic_call_of(&self, node: Id) -> Option<crate::logic::Call> {
        let call = self
            .layers
            .iter()
            .rev()
            .find_map(|layer| layer.calls.get(&node))?;
        (call.kind == CallKind::Typed).then(|| crate::logic::Call {
            method_name: call.method_name.clone(),
            return_type: call.return_type,
            decls: call.decls.clone(),
            decl_names: call.decl_names.clone(),
        })
    }

    fn shared(&self) -> &RefCell<HashMap<Id, Id>> {
        &self.shared
    }
}

/// A module an `@implements` names beyond the first, as its module context.
#[derive(Clone, Debug, PartialEq)]
pub struct Reopened {
    pub instance_type: TypeId,
    pub module_type: TypeId,
    pub name: Rc<str>,
    /// `@implements singleton(::Foo)`: the definee is the singleton.
    pub singleton: bool,
}

/// `TypeInference::Context`, as far as the rungs ported so far read it.
#[derive(Clone)]
pub struct Context {
    pub env: Env,
    pub self_type: TypeId,
    pub instance_type: Option<TypeId>,
    pub module_type: Option<TypeId>,
    /// `method_context`.
    pub method: Option<Rc<crate::method_context::MethodContext>>,
    /// `variable_context.table`: each type variable in scope, with its
    /// upper bound where it declares one.
    pub type_variables: Vec<(Symbol, Option<TypeId>)>,
    /// `type_env.constant_env.context`.
    pub constant_context: ContextKey,
    /// `module_context.nesting`.
    pub nesting: Option<ContextKey>,
    /// `module_context.class_name`.
    pub class_name: Option<Rc<str>>,
    /// The name `module_context.instance_definition` was built for, and
    /// whether it is the singleton's (in `class << self`).
    pub instance_definition: Option<(Rc<str>, bool)>,
    /// The methods the construction's own annotations type, with the type
    /// each gives (`annotations.method_type`).
    pub annotated_methods: Rc<[(String, TypeId)]>,
    /// `block_context.body_type`: what a `@type block:` annotation says the
    /// block's body is.
    pub block_body_type: Option<TypeId>,
    /// `block_context.reopened_modules`: the modules an `@implements` names
    /// beyond the first, each the block's body is checked against again.
    pub reopened_modules: Rc<[Reopened]>,
    /// `break_context`: the type a `break` hands the call, and a `next` the
    /// block, where the code is inside one.
    pub break_context: Option<(TypeId, Option<TypeId>)>,
    /// `module_context.module_definition`: the singleton definition of the
    /// name.
    pub module_definition: Option<Rc<str>>,
    /// `module_context.implement_name`: the name, and whether it names the
    /// singleton (`@implements singleton(::Foo)`).
    pub implement_name: Option<(Rc<str>, bool)>,
    /// `module_context.defined_instance_methods` and
    /// `defined_module_methods`, shared as Ruby shares the module context.
    pub defined: Rc<std::cell::RefCell<crate::modules::Defined>>,
}

impl Context {
    /// `variable_context.upper_bounds`.
    pub fn upper_bounds(&self) -> impl Iterator<Item = (Symbol, TypeId)> + '_ {
        self.type_variables
            .iter()
            .filter_map(|&(name, bound)| bound.map(|bound| (name, bound)))
    }

    /// `update_type_env { other.context.type_env }`.
    pub(crate) fn with_env_of(&self, other: &Context) -> Context {
        Context {
            env: other.env.clone(),
            ..self.clone()
        }
    }

    pub(crate) fn with_env(&self, env: TypeEnv) -> Context {
        Context {
            env: Rc::new(env),
            ..self.clone()
        }
    }

    /// `TypeConstruction#self_type`.
    pub fn self_type(&self) -> TypeId {
        self.env.refined_self.unwrap_or(self.self_type)
    }
}

/// `TypeConstruction::Pair`: a type, and the context after it.
pub type Pair = (TypeId, Context);

pub struct Construction<'c, 'a> {
    pub builder: &'c mut Builder<'a>,
    pub resolver: &'c RefCell<ConstantResolver>,
    /// Runs the Ruby core methods literal intrinsics fold with.
    pub folder: &'c RefCell<dyn crate::literal::Folder + 'a>,
    /// The project's reopens of the methods the intrinsic tables answer for.
    pub registry: &'c crate::literal_method_registry::LiteralMethodRegistry,
    /// The project's `ConstructorBindingRegistry`.
    pub bindings: &'c RefCell<crate::constructor_bindings::registry::ConstructorBindingRegistry>,
    pub descendants: &'c crate::reflection::DescendantIndex,
    /// The project's `Postconditions::Store`.
    pub postconditions: &'c crate::postconditions::Store,
    /// The project's `Specializations::Store`.
    pub specializations: &'c crate::specializations::Reader<'c>,
    /// The project's `Contracts::Store`.
    pub contracts: &'c crate::contracts::Store,
    pub registries: &'c crate::registries::Registries,
    pub callbacks: &'c crate::callbacks::Store,
    pub source: &'c FileSource<'c>,
    pub typing: &'c RefCell<Typing>,
    pub underscore_casts: bool,
}

pub(crate) fn sym(child: Option<&Child>) -> Option<String> {
    match child {
        Some(Child::Sym(name)) => Some(String::from_utf8_lossy(name).into_owned()),
        _ => None,
    }
}

pub(crate) fn escape(bytes: &[u8]) -> String {
    let mut out = Vec::new();
    for &b in bytes {
        match b {
            b'\\' => out.extend_from_slice(b"\\\\"),
            b'\n' => out.extend_from_slice(b"\\n"),
            b'\t' => out.extend_from_slice(b"\\t"),
            b'(' => out.extend_from_slice(b"\\("),
            b')' => out.extend_from_slice(b"\\)"),
            b' ' => out.extend_from_slice(b"\\s"),
            b',' => out.extend_from_slice(b"\\c"),
            b'?' => out.extend_from_slice(b"\\q"),
            other => out.push(other),
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// The `Literal` atom of an `int`, `str` or `sym` node's value.
pub fn literal_atom(node: &Tree) -> Option<String> {
    match (node.kind, node.children.first()) {
        ("int", Some(Child::Int(text))) => Some(format!("i:{text}")),
        ("str", Some(Child::Str(text))) => Some(format!("s:{}", escape(text))),
        ("sym", Some(Child::Sym(text))) => Some(format!("y:{}", escape(text))),
        _ => None,
    }
}

impl Construction<'_, '_> {
    /// `specialization_arguments`: the arguments a specialization pass is
    /// checking the body at `node` under, `None` in an ordinary check.
    pub(crate) fn specialization_arguments(
        &self,
        node: &Tree,
    ) -> Option<crate::arguments::Arguments> {
        if self.specializations.is_empty() {
            return None;
        }
        let offset = crate::local_assignments::expression_begin(node)?;
        self.specializations
            .active_arguments(&self.source.path, offset)
            .cloned()
    }

    /// Whether the check leaves the `def` at `node` out (`Source::OnlyDefs`).
    pub(crate) fn pruned(&self, node: &Tree) -> bool {
        crate::local_assignments::expression_begin(node)
            .is_some_and(|offset| self.specializations.removed_def(self.source.tree, offset))
    }

    /// `LiteralIntrinsics.self_independent?`.
    pub(crate) fn self_independent(&mut self, key: &str) -> bool {
        self.registry
            .literal_entry(key)
            .is_some_and(|entry| entry.module_function)
    }

    fn steep(&mut self) -> &mut crate::types::Steep {
        &mut self.builder.factory.steep
    }

    fn base(&mut self, kind: fn(&crate::types::Kinds) -> Symbol) -> TypeId {
        let k = kind(&self.builder.factory.steep.k);
        self.steep().base(k)
    }

    pub(crate) fn any(&mut self) -> TypeId {
        self.base(|k| k.any)
    }

    pub(crate) fn nil(&mut self) -> TypeId {
        self.base(|k| k.nil)
    }

    fn kind_is(&self, ty: TypeId, kind: fn(&crate::types::Kinds) -> Symbol) -> bool {
        let steep = &self.builder.factory.steep;
        steep.kind(ty) == kind(&steep.k)
    }

    pub(crate) fn instance(&mut self, name: &str) -> TypeId {
        let k = self.builder.factory.steep.k.name_instance;
        self.steep().intern(k, name, &[])
    }

    pub(crate) fn literal(&mut self, atom: &str) -> TypeId {
        let k = self.builder.factory.steep.k.literal;
        self.steep().intern(k, atom, &[])
    }

    pub(crate) fn add_typing(&mut self, node: &Tree, ty: TypeId, ctx: Context) -> Pair {
        self.typing.borrow_mut().add_typing(node, ty);
        (ty, ctx)
    }

    /// `Union.used_as_untyped?`.
    pub(crate) fn used_as_untyped(&self, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        let any = |t: TypeId| steep.kind(t) == steep.k.any;
        any(ty) || (steep.kind(ty) == steep.k.union && steep.kids(ty).iter().any(|&t| any(t)))
    }

    /// `Union.without_untyped`.
    fn without_untyped(&mut self, ty: TypeId) -> TypeId {
        if !self.kind_is(ty, |k| k.union) {
            return ty;
        }
        let members: Vec<TypeId> = self
            .builder
            .factory
            .steep
            .kids(ty)
            .iter()
            .copied()
            .filter(|&t| !self.kind_is(t, |k| k.any))
            .collect();
        self.steep().union(&members)
    }

    /// `TypeConstruction#check_relation`.
    pub fn check_relation(&mut self, ctx: &Context, sub: TypeId, sup: TypeId) -> Res<R> {
        let constraints = Rc::new(RefCell::new(Constraints::default()));
        self.check_relation_with(ctx, sub, sup, &constraints)
    }

    /// `check_relation(..., constraints:)`.
    pub fn check_relation_with(
        &mut self,
        ctx: &Context,
        sub: TypeId,
        sup: TypeId,
        constraints: &Rc<RefCell<Constraints>>,
    ) -> Res<R> {
        let self_type = ctx.self_type();
        let any = self.any();
        let instance = ctx.instance_type.unwrap_or(any);
        let class = ctx.module_type.unwrap_or(any);
        let bounds = ctx.upper_bounds().map(|(n, t)| (n, Some(t))).collect();
        let constraints = constraints.clone();
        self.builder.push_variable_bounds(0, bounds, |b| {
            b.check(0, sub, sup, constraints, self_type, instance, class)
        })
    }

    pub(crate) fn fallback_to_any(&mut self, node: &Tree, ctx: Context) -> Pair {
        self.typing
            .borrow_mut()
            .add_error("Ruby::FallbackAny", node);
        let any = self.any();
        self.add_typing(node, any, ctx)
    }

    pub(crate) fn cast_lvar(&self, name: &str) -> bool {
        name == "__any__" || name == "__skip__" || (name == "_" && self.underscore_casts)
    }

    /// `TypeConstruction#test_literal_type`.
    pub(crate) fn test_literal_type(
        &mut self,
        ctx: &Context,
        atom: &str,
        hint: Option<TypeId>,
    ) -> Res<Option<TypeId>> {
        let Some(hint) = hint else { return Ok(None) };
        if self.kind_is(hint, |k| k.any) {
            return Ok(None);
        }
        let literal = self.literal(atom);
        let sup = self.without_untyped(hint);
        Ok(self
            .check_relation(ctx, literal, sup)?
            .success()
            .then_some(literal))
    }

    /// `synthesize`: what an error raised while typing the node leaves is an
    /// `UnexpectedError` and `untyped` for the whole subtree. A node kind the
    /// port does not cover yet stays an `Err`.
    pub fn synthesize(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
        condition: bool,
    ) -> Res<Pair> {
        match self.synthesize_node(ctx, node, hint, condition) {
            Err(error) if !error.starts_with(UNSUPPORTED) => {
                // An RBS error is spelled `RBS::<class>: <message>`; any
                // other is a `RuntimeError`'s message.
                let raised = match error.split_once(": ") {
                    Some((class, message)) if class.starts_with("RBS::") => {
                        format!("{message}({class})")
                    }
                    _ => format!("{error}(RuntimeError)"),
                };
                self.typing.borrow_mut().add_noted_error(
                    "Ruby::UnexpectedError",
                    node,
                    Note::says(format!("UnexpectedError: {raised}")),
                );
                self.type_any_rec(node);
                let any = self.any();
                Ok((any, ctx.clone()))
            }
            result => result,
        }
    }

    pub(crate) fn type_any_rec(&mut self, node: &Tree) {
        let any = self.any();
        self.typing.borrow_mut().add_typing(node, any);
        for child in node.children.iter() {
            if let Child::Node(child) = child {
                self.type_any_rec(child);
            }
        }
    }

    fn synthesize_node(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
        condition: bool,
    ) -> Res<Pair> {
        match node.kind {
            "begin" | "kwbegin" => self.synthesize_begin(ctx, node, hint, condition),
            "lvasgn" => self.synthesize_lvasgn(ctx, node, hint),
            "lvar" => {
                let name = sym(node.children.first()).ok_or("local name")?;
                if self.cast_lvar(&name) || (name == "_" && ctx.env.name(&name).is_none()) {
                    let any = self.any();
                    return Ok(self.add_typing(node, any, ctx.clone()));
                }
                let ctx = self.linked_reconciled(ctx.clone(), &name);
                match ctx.env.name(&name) {
                    Some(ty) => Ok(self.add_typing(node, ty, ctx)),
                    None => Ok(self.fallback_to_any(node, ctx)),
                }
            }
            "ivasgn" | "cvasgn" => {
                let name = sym(node.children.first()).ok_or("ivar name")?;
                let rhs = node.node(1).ok_or("assigned value")?;
                let held = ctx
                    .env
                    .name(&name)
                    .filter(|&held| !self.holds_literal(held));
                let hint = held.or_else(|| ctx.env.declared_ivar(&name));
                let (rhs_type, ctx) = self.synthesize(ctx, rhs, hint, false)?;
                let pair = self.ivasgn(&ctx, node, &name, rhs_type)?;
                let pair = self.born(pair, &name, rhs)?;
                self.entered_self_assigned(pair, &name, rhs)
            }
            "ivar" => {
                let name = sym(node.children.first()).ok_or("ivar name")?;
                match ctx.env.name(&name) {
                    Some(ty) => Ok(self.nested_ivar_read(ctx, node, &name, ty)),
                    None => Ok(self.fallback_to_any(node, ctx.clone())),
                }
            }
            "float" => {
                let ty = self.instance("::Float");
                Ok(self.add_typing(node, ty, ctx.clone()))
            }
            "rational" => {
                let ty = self.instance("::Rational");
                Ok(self.add_typing(node, ty, ctx.clone()))
            }
            "complex" => {
                let ty = self.instance("::Complex");
                Ok(self.add_typing(node, ty, ctx.clone()))
            }
            "nil" => {
                let ty = self.nil();
                Ok(self.add_typing(node, ty, ctx.clone()))
            }
            "int" | "sym" | "str" => {
                let atom = literal_atom(node).ok_or("literal value")?;
                let ty = match self.test_literal_type(ctx, &atom, hint)? {
                    Some(literal) => literal,
                    None => {
                        let class = match node.kind {
                            "int" => "::Integer",
                            "sym" => "::Symbol",
                            _ => "::String",
                        };
                        self.instance(class)
                    }
                };
                Ok(self.add_typing(node, ty, ctx.clone()))
            }
            "true" | "false" => {
                let literal = self.literal(if node.kind == "true" {
                    "b:true"
                } else {
                    "b:false"
                });
                let fits_hint = match hint {
                    Some(hint)
                        if !self.kind_is(hint, |k| k.any) && !self.kind_is(hint, |k| k.top) =>
                    {
                        let sup = self.without_untyped(hint);
                        self.check_relation(ctx, literal, sup)?.success()
                    }
                    _ => false,
                };
                let ty = if condition || fits_hint {
                    literal
                } else {
                    self.base(|k| k.boolean)
                };
                Ok(self.add_typing(node, ty, ctx.clone()))
            }
            "self" => {
                let ty = self.base(|k| k.self_type);
                Ok(self.add_typing(node, ty, ctx.clone()))
            }
            "cbase" => {
                let ty = self.base(|k| k.void);
                Ok(self.add_typing(node, ty, ctx.clone()))
            }
            "const" => {
                let name = sym(node.children.get(1)).ok_or("constant name")?;
                let (ty, ctx, constant) =
                    self.synthesize_constant(ctx, Some(node), node.node(0), &name, None)?;
                if let Some(constant) = constant {
                    self.typing.borrow_mut().add_reference(&constant, node);
                    let location = node.loc.as_ref().and_then(|l| l.expression);
                    self.check_deprecation_constant(&constant, node, location);
                }
                Ok((ty, ctx))
            }
            "casgn" => self.synthesize_casgn(ctx, node),
            "block" => self.synthesize_block_call(ctx, node, hint),
            "numblock" | "itblock" => self.synthesize_implicit_params_block(ctx, node, hint),
            "if" => self.synthesize_if(ctx, node, hint),
            "and" | "or" => self.synthesize_and_or(ctx, node, hint, condition),
            "return" => self.synthesize_return(ctx, node),
            "dstr" | "dsym" | "xstr" => self.synthesize_dstr(ctx, node),
            "break" => self.synthesize_break(ctx, node),
            "next" => self.synthesize_next(ctx, node),
            "retry" => {
                let bot = self.base_of(|k| k.bot);
                Ok(self.add_typing(node, bot, ctx.clone()))
            }
            "case" => self.synthesize_case(ctx, node, hint, condition),
            "while" | "until" => self.synthesize_while(ctx, node, hint),
            "while_post" | "until_post" => self.synthesize_while_post(ctx, node, hint),
            "rescue" => self.synthesize_rescue(ctx, node, hint),
            "resbody" => self.synthesize_resbody(ctx, node, hint),
            "ensure" => self.synthesize_ensure(ctx, node),
            "procarg0" => self.synthesize_procarg0(ctx, node),
            "def" | "defs" if self.pruned(node) => {
                // `Source.delete_defs`: a `def` left out reads as `nil`, a
                // `defs` as its receiver.
                match node.node(0).filter(|_| node.kind == "defs") {
                    Some(receiver) => self.synthesize(ctx, receiver, hint, false),
                    None => {
                        let ty = self.nil();
                        Ok(self.add_typing(node, ty, ctx.clone()))
                    }
                }
            }
            "def" => self.synthesize_def(ctx, node, hint),
            "defs" => self.synthesize_defs(ctx, node, hint),
            "args" => self.synthesize_args(ctx, node),
            "arg" | "kwarg" | "optarg" | "kwoptarg" | "restarg" | "kwrestarg" => {
                self.synthesize_param(ctx, node)
            }
            "send" => self.type_send(ctx, node, hint),
            "csend" => self.synthesize_csend(ctx, node, hint),
            "hash" | "kwargs" => self.synthesize_hash(ctx, node, hint),
            "array" => self.synthesize_array(ctx, node, hint),
            "masgn" => self.synthesize_masgn(ctx, node),
            "gvar" => self.synthesize_gvar(ctx, node),
            "gvasgn" => self.synthesize_gvasgn(ctx, node),
            "back_ref" => self.synthesize_back_ref(ctx, node, hint),
            "nth_ref" => self.synthesize_nth_ref(ctx, node),
            "irange" | "erange" => self.synthesize_range(ctx, node),
            "regexp" => self.synthesize_regexp(ctx, node),
            "regopt" => {
                let any = self.any();
                self.typing.borrow_mut().add_typing(node, any);
                Ok((any, ctx.clone()))
            }
            "alias" => {
                let nil = self.nil();
                self.typing.borrow_mut().add_typing(node, nil);
                Ok((nil, ctx.clone()))
            }
            "defined?" => self.synthesize_defined(ctx, node),
            "block_pass" => self.synthesize_block_pass(ctx, node, hint),
            "op_asgn" => self.synthesize_op_asgn(ctx, node, hint),
            "yield" => self.synthesize_yield(ctx, node),
            "super" => self.synthesize_super(ctx, node, hint),
            "class" => self.synthesize_class(ctx, node),
            "module" => self.synthesize_module(ctx, node),
            "sclass" => self.synthesize_sclass(ctx, node),
            "zsuper" => self.synthesize_zsuper(ctx, node, hint),
            "forwarded_args" | "forward_arg" => {
                let any = self.any();
                Ok(self.add_typing(node, any, ctx.clone()))
            }
            "splat" => {
                self.typing.borrow_mut().add_noted_error(
                    "Ruby::UnsupportedSyntax",
                    node,
                    Note::says("Unsupported splat node occurrence".to_string()),
                );
                for child in crate::local_assignments::nodes(node) {
                    self.synthesize(ctx, child, None, false)?;
                }
                let any = self.any();
                self.typing.borrow_mut().add_typing(node, any);
                Ok((any, ctx.clone()))
            }
            "assertion" => self.synthesize_assertion(ctx, node, hint),
            "tapp" => self.synthesize_type_application(ctx, node, hint),
            "or_asgn" | "and_asgn" => self.synthesize_or_and_asgn(ctx, node, hint),
            "cvar" => {
                let name = sym(node.children.first()).ok_or("cvar name")?;
                match ctx.env.name(&name) {
                    Some(ty) => Ok(self.add_typing(node, ty, ctx.clone())),
                    None => Ok(self.fallback_to_any(node, ctx.clone())),
                }
            }
            "blockarg" => {
                let any = self.any();
                self.typing.borrow_mut().add_typing(node, any);
                Ok((any, ctx.clone()))
            }
            "mlhs" => {
                let mut constr = ctx.clone();
                for child in node.children.iter() {
                    if let Child::Node(child) = child {
                        constr = self.synthesize(&constr, child, None, false)?.1;
                    }
                }
                Ok((self.any(), constr))
            }
            "match_with_lvasgn" => {
                for child in crate::local_assignments::nodes(node) {
                    self.synthesize(ctx, child, None, false)?;
                }
                let any = self.any();
                Ok(self.add_typing(node, any, ctx.clone()))
            }
            "for" => self.synthesize_for(ctx, node),
            _ => {
                self.typing
                    .borrow_mut()
                    .add_error("Ruby::UnsupportedSyntax", node);
                let any = self.any();
                Ok(self.add_typing(node, any, ctx.clone()))
            }
        }
    }

    fn synthesize_begin(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
        condition: bool,
    ) -> Res<Pair> {
        let children: Vec<&Tree> = node
            .children
            .iter()
            .filter_map(|c| match c {
                Child::Node(t) => Some(t),
                _ => None,
            })
            .collect();
        let Some((last, mid)) = children.split_last() else {
            let nil = self.nil();
            return Ok(self.add_typing(node, nil, ctx.clone()));
        };
        let nil = self.nil();
        let mut pair: Pair = (nil, ctx.clone());
        for child in mid {
            let next = self.synthesize(&pair.1, child, None, false)?;
            let entered = pair.1.env.clone();
            pair = self.plus(pair, next);
            if !Rc::ptr_eq(&entered, &pair.1.env) {
                self.typing
                    .borrow_mut()
                    .set_rest_cursor(child, node, &pair.1);
            }
        }
        let next = self.synthesize(&pair.1, last, hint, condition)?;
        let (ty, ctx) = self.plus(pair, next);
        Ok(self.add_typing(node, ty, ctx))
    }

    /// `Pair#+`: once a statement is `bot`, what follows is unreachable.
    fn plus(&self, pair: Pair, other: Pair) -> Pair {
        if self.kind_is(pair.0, |k| k.bot) {
            (pair.0, other.1)
        } else {
            other
        }
    }

    fn synthesize_lvasgn(
        &mut self,
        ctx: &Context,
        node: &Tree,
        mut hint: Option<TypeId>,
    ) -> Res<Pair> {
        let name = sym(node.children.first()).ok_or("local name")?;
        let rhs = node.node(1);
        if name == "__skip__" {
            let any = self.any();
            return Ok(self.add_typing(node, any, ctx.clone()));
        }
        if self.cast_lvar(&name) {
            let any = self.any();
            let (_, ctx) = match rhs {
                Some(rhs) => self.synthesize(ctx, rhs, Some(any), false)?,
                None => (any, ctx.clone()),
            };
            return Ok(self.add_typing(node, any, ctx));
        }
        let enforced = ctx.env.locals.get(&name).and_then(|entry| entry.1);
        if let Some(enforced) = enforced {
            match hint {
                None => hint = Some(enforced),
                Some(h) => {
                    if self.check_relation(ctx, enforced, h)?.success() {
                        hint = Some(enforced);
                    }
                }
            }
        }
        let Some(rhs) = rhs else {
            let ty = match enforced {
                Some(enforced) => enforced,
                None => self.any(),
            };
            return Ok(self.add_typing(node, ty, ctx.clone()));
        };
        let (rhs_type, rhs_ctx) = self.synthesize(ctx, rhs, hint, false)?;
        let mut var_type = rhs_type;
        if let Some(nominal) = self.typing.borrow().nominal_of(rhs) {
            let vouched = self.typing.borrow().vouched_of(rhs) == Some(rhs_type);
            if vouched && self.fresh_call(rhs) {
                var_type = nominal;
            }
        }
        let id = self.typing.borrow().source_id(node);
        if self.source.local_assignments.interpolated.contains(&id) && enforced.is_none() {
            if let Some(literal) = self.decided_literal(rhs) {
                var_type = literal;
            }
        }
        if self.source.local_assignments.decided.contains(&id) && enforced.is_none() {
            var_type = self.literal(if rhs.kind == "true" {
                "b:true"
            } else {
                "b:false"
            });
        }
        if let Some(enforced) = enforced {
            let result = self.check_relation(ctx, rhs_type, enforced)?;
            if result.failure() {
                let note = self.mismatch(
                    "Ruby::IncompatibleAssignment",
                    node,
                    enforced,
                    rhs_type,
                    None,
                    &result,
                );
                self.typing.borrow_mut().add_noted_error(
                    "Ruby::IncompatibleAssignment",
                    node,
                    note,
                );
                var_type = enforced;
            }
            if self.used_as_untyped(rhs_type) {
                var_type = enforced;
            }
        }
        let env = rhs_ctx.env.assign_local_variable(&name, var_type, enforced);
        let ctx = self.return_establishments(rhs_ctx.with_env(env), &name, rhs)?;
        Ok(self.add_typing(node, rhs_type, ctx))
    }

    /// `ModuleHelper#module_name_from_node`: the name a constant node writes,
    /// or `None` where its parent is not a constant path.
    pub(crate) fn module_name_from_node(parent: Option<&Tree>, name: &str) -> Option<String> {
        fn namespace(node: Option<&Tree>) -> Option<String> {
            let Some(node) = node else {
                return Some(String::new());
            };
            match node.kind {
                "cbase" => Some("::".to_string()),
                "const" => {
                    let parent = namespace(node.node(0))?;
                    let name = sym(node.children.get(1))?;
                    Some(format!("{parent}{name}::"))
                }
                _ => None,
            }
        }
        namespace(parent).map(|ns| format!("{ns}{name}"))
    }

    pub(crate) fn constant_type(&mut self, constant: &Constant) -> TypeId {
        self.builder.factory.ty(constant.ty)
    }

    /// `TypeEnv#constant(name, false)`.
    pub(crate) fn resolve_constant(&mut self, ctx: &Context, name: &str) -> Res<Option<Constant>> {
        let rbs = &mut self.builder.factory.builder;
        self.resolver
            .borrow_mut()
            .resolve(rbs, name, &ctx.constant_context)
    }

    /// `TypeConstruction#synthesize_constant`: the type, the context after
    /// it, and the constant's absolute name where one was found. `unknown`
    /// replaces the `UnknownConstant` error a missing constant reports.
    pub(crate) fn synthesize_constant(
        &mut self,
        ctx: &Context,
        node: Option<&Tree>,
        parent: Option<&Tree>,
        name: &str,
        unknown: Option<(&Tree, &'static str)>,
    ) -> Res<(TypeId, Context, Option<String>)> {
        if let Some(annotated) = Self::module_name_from_node(parent, name)
            .and_then(|full| ctx.env.constant_types.get(&full).copied())
        {
            return Ok(match node {
                Some(node) => {
                    let ctx = self.synthesize_children(ctx, node)?;
                    let (ty, ctx) = self.add_typing(node, annotated, ctx);
                    (ty, ctx, None)
                }
                None => (annotated, ctx.clone(), None),
            });
        }
        let found = match parent {
            None => self.resolve_constant(ctx, name)?,
            Some(parent) if parent.kind == "cbase" => {
                let nil = self.nil();
                self.add_typing(parent, nil, ctx.clone());
                self.resolver.borrow().toplevel(name).cloned()
            }
            Some(parent) => {
                let (parent_type, _) = self.synthesize(ctx, parent, None, false)?;
                let parent_type = if self.kind_is(parent_type, |k| k.self_type) {
                    ctx.self_type()
                } else {
                    parent_type
                };
                let parent_type = self.builder.factory.deep_expand_alias(parent_type)?;
                match parent_type {
                    Some(t) if self.kind_is(t, |k| k.singleton) => {
                        let steep = &self.builder.factory.steep;
                        let module = steep.types.text(steep.atom(t)).to_string();
                        let rbs = &mut self.builder.factory.builder;
                        self.resolver
                            .borrow_mut()
                            .resolve_child(rbs, &module, name)?
                    }
                    Some(t) if self.used_as_untyped(t) => {
                        if let Some(node) = node {
                            self.add_typing(node, t, ctx.clone());
                        }
                        return Ok((t, ctx.clone(), None));
                    }
                    _ => None,
                }
            }
        };
        if let Some(constant) = found {
            let ty = self.constant_type(&constant);
            if let Some(node) = node {
                self.add_typing(node, ty, ctx.clone());
            }
            return Ok((ty, ctx.clone(), Some(constant.name.to_string())));
        }
        if let Some((at, kind)) = unknown.or(node.map(|node| (node, "constant"))) {
            self.typing.borrow_mut().add_noted_error(
                "Ruby::UnknownConstant",
                at,
                unknown_constant(kind, name),
            );
        }
        let any = self.any();
        if let Some(node) = node {
            self.add_typing(node, any, ctx.clone());
        }
        Ok((any, ctx.clone(), None))
    }

    pub(crate) fn synthesize_children(&mut self, ctx: &Context, node: &Tree) -> Res<Context> {
        let mut ctx = ctx.clone();
        for child in node.children.iter() {
            if let Child::Node(child) = child {
                ctx = self.synthesize(&ctx, child, None, false)?.1;
            }
        }
        Ok(ctx)
    }

    fn synthesize_casgn(&mut self, ctx: &Context, node: &Tree) -> Res<Pair> {
        let parent = node.node(0);
        let name = sym(node.children.get(1)).ok_or("constant name")?;
        let (constant_type, constr, constant) =
            self.synthesize_constant_decl(ctx, node, parent, &name)?;
        if let Some(constant) = &constant {
            self.typing.borrow_mut().add_definition(constant, node);
            let location = node.loc.as_ref().and_then(|l| l.get("name"));
            self.check_deprecation_constant(constant, node, location);
        }
        let value = match node.children.last() {
            Some(Child::Node(value)) => value,
            _ => return Err("casgn value".to_string()),
        };
        let (value_type, constr) = self.synthesize(&constr, value, Some(constant_type), false)?;
        let result = self.check_relation(ctx, value_type, constant_type)?;
        if result.failure() {
            let note = self.mismatch(
                "Ruby::IncompatibleAssignment",
                node,
                constant_type,
                value_type,
                None,
                &result,
            );
            self.typing
                .borrow_mut()
                .add_noted_error("Ruby::IncompatibleAssignment", node, note);
            Ok(self.add_typing(node, constant_type, constr))
        } else {
            Ok(self.add_typing(node, value_type, constr))
        }
    }

    /// `TypeConstruction#synthesize_constant_decl`, with no node of its own:
    /// a constant it cannot find is reported on the `casgn`.
    fn synthesize_constant_decl(
        &mut self,
        ctx: &Context,
        casgn: &Tree,
        parent: Option<&Tree>,
        name: &str,
    ) -> Res<(TypeId, Context, Option<String>)> {
        if let Some(annotated) = Self::module_name_from_node(parent, name)
            .and_then(|full| ctx.env.constant_types.get(&full).copied())
        {
            return Ok((annotated, ctx.clone(), None));
        }
        if parent.is_some() {
            return self.synthesize_constant(ctx, None, parent, name, Some((casgn, "constant")));
        }
        let Some(nesting) = &ctx.nesting else {
            return self.synthesize_constant(ctx, None, None, name, Some((casgn, "constant")));
        };
        if let Some(Some(parent_nesting)) = nesting.last() {
            let found = self
                .resolver
                .borrow()
                .table_children(parent_nesting)
                .and_then(|children| children.get(name).cloned().flatten());
            if let Some(constant) = found {
                let ty = self.constant_type(&constant);
                return Ok((ty, ctx.clone(), Some(constant.name.to_string())));
            }
        }
        self.typing.borrow_mut().add_noted_error(
            "Ruby::UnknownConstant",
            casgn,
            unknown_constant("constant", name),
        );
        let any = self.any();
        Ok((any, ctx.clone(), None))
    }

    /// `TypeConstruction#check_deprecation_constant`.
    pub(crate) fn check_deprecation_constant(
        &mut self,
        name: &str,
        node: &Tree,
        location: Option<steep_syntax::builder::Range>,
    ) {
        let deprecated = self
            .builder
            .factory
            .builder
            .env()
            .constant_annotations(name)
            .and_then(|annotations| {
                crate::diagnostics::deprecated(annotations.iter().map(String::as_str))
            });
        if let Some(message) = deprecated {
            let note = Note {
                actual: None,
                detail: None,
                header: Some(crate::diagnostics::deprecated_header(
                    node.kind,
                    message.as_deref(),
                )),
                range: Some(location.map(|r| (r.begin, r.end))),
            };
            self.typing
                .borrow_mut()
                .add_noted_error("Ruby::DeprecatedReference", node, note);
        }
    }

    /// `TypeConstruction#decided_literal`.
    fn decided_literal(&mut self, node: &Tree) -> Option<TypeId> {
        match node.kind {
            "str" => literal_atom(node).map(|atom| self.literal(&atom)),
            "begin" => match node.children.last() {
                Some(Child::Node(last)) => self.decided_literal(last),
                _ => None,
            },
            "if" => {
                let index = match self.typing.borrow().arm_of(node)? {
                    crate::contents::Arm::Then => 1,
                    crate::contents::Arm::Else => 2,
                };
                match node.children.get(index) {
                    Some(Child::Node(arm)) => self.decided_literal(arm),
                    _ => None,
                }
            }
            _ => {
                let ty = self.typing.borrow().type_of(node)?;
                self.kind_is(ty, |k| k.literal).then_some(ty)
            }
        }
    }

    /// Whether `ty` is written values, which say nothing of the next one.
    fn holds_literal(&mut self, ty: TypeId) -> bool {
        let steep = self.steep();
        let members = match steep.kind(ty) == steep.k.union {
            true => steep.kids(ty).to_vec(),
            false => vec![ty],
        };
        let mut written = members
            .iter()
            .filter(|&&m| steep.kind(m) != steep.k.nil)
            .peekable();
        written.peek().is_some() && written.all(|&m| steep.kind(m) == steep.k.literal)
    }

    /// `TypeConstruction#ivasgn`.
    pub(crate) fn ivasgn(
        &mut self,
        ctx: &Context,
        node: &Tree,
        name: &str,
        rhs_type: TypeId,
    ) -> Res<Pair> {
        let declared = ctx.env.declared_ivar(name);
        let mut passed = false;
        match declared {
            Some(declared) => {
                let result = self.check_relation(ctx, rhs_type, declared)?;
                if result.failure() {
                    let note = self.mismatch(
                        "Ruby::IncompatibleAssignment",
                        node,
                        declared,
                        rhs_type,
                        None,
                        &result,
                    );
                    self.typing.borrow_mut().add_noted_error(
                        "Ruby::IncompatibleAssignment",
                        node,
                        note,
                    );
                } else {
                    passed = true;
                }
            }
            None => {
                let mut typing = self.typing.borrow_mut();
                if node.kind == "cvasgn" {
                    typing.add_error("Ruby::FallbackAny", node);
                } else {
                    typing.add_noted_error(
                        "Ruby::UnknownInstanceVariable",
                        node,
                        Note {
                            actual: None,
                            detail: None,
                            header: Some(format!(
                                "Cannot find the declaration of instance variable: `{name}`"
                            )),
                            range: None,
                        },
                    );
                }
            }
        }
        let narrowed = self.assigned_ivar(ctx.env.name(name), declared, rhs_type, passed);
        let mut env = ctx.env.invalidate_variable(name);
        if let Some(narrowed) = narrowed {
            env = env.refine_types(&[], &[(name.to_string(), narrowed)], &[]);
        }
        let ctx = ctx.with_env(env);
        Ok(self.add_typing(node, rhs_type, ctx))
    }

    /// `ObjectStates.assigned_ivar`.
    fn assigned_ivar(
        &mut self,
        current: Option<TypeId>,
        declared: Option<TypeId>,
        rhs: TypeId,
        passed: bool,
    ) -> Option<TypeId> {
        let refined = match (declared, current) {
            (Some(declared), Some(current)) => !self.steep().same(current, declared),
            (Some(_), None) => true,
            (None, _) => false,
        };
        let union = declared.is_some_and(|d| self.kind_is(d, |k| k.union));
        if passed && (union || refined || self.state_in(rhs)) {
            return Some(rhs);
        }
        if refined {
            declared
        } else {
            None
        }
    }

    /// `ObjectStates.state_in`: whether the type is, or holds, an object
    /// state.
    fn state_in(&self, ty: TypeId) -> bool {
        crate::types::state_in(&self.builder.factory.steep, ty).is_some()
    }
}

/// `Diagnostic::Ruby::UnknownConstant`, `class!`ed or `module!`ed by `kind`.
pub(crate) fn unknown_constant(kind: &str, name: &str) -> Note {
    Note {
        actual: None,
        detail: None,
        header: Some(format!("Cannot find the declaration of {kind}: `{name}`")),
        range: None,
    }
}

impl Note {
    /// A note whose header the node alone does not spell.
    pub fn says(header: String) -> Note {
        Note {
            header: Some(header),
            ..Note::default()
        }
    }
}

impl Construction<'_, '_> {
    /// The note of a diagnostic saying `actual` does not fit `expected`:
    /// `IncompatibleAssignment` on `node`, or a body that does not fit its
    /// declared type (the setter's `method`, for a setter body).
    pub(crate) fn mismatch(
        &mut self,
        class: &str,
        node: &Tree,
        expected: TypeId,
        actual: TypeId,
        method: Option<&str>,
        result: &R,
    ) -> Note {
        let actual_type = actual;
        let (expected, actual) = (self.type_s(expected), self.type_s(actual));
        let header = match class {
            "Ruby::IncompatibleAssignment" => {
                let element = match node.kind {
                    "ivasgn" | "lvasgn" | "gvasgn" | "cvasgn" => "a variable",
                    "casgn" => "a constant",
                    _ => "an expression",
                };
                format!("Cannot assign a value of type `{actual}` to {element} of type `{expected}`")
            }
            "Ruby::MethodBodyTypeMismatch" => format!(
                "Cannot allow method body have type `{actual}` because declared as type `{expected}`"
            ),
            "Ruby::SetterBodyTypeMismatch" => format!(
                "Setter method `{}` cannot have type `{actual}` because declared as type `{expected}`",
                method.unwrap_or_default()
            ),
            "Ruby::BlockBodyTypeMismatch" => format!(
                "Cannot allow block body have type `{actual}` because declared as type `{expected}`"
            ),
            _ => class.strip_prefix("Ruby::").unwrap_or(class).to_string(),
        };
        Note {
            header: Some(header),
            detail: self.detail_lines(result),
            actual: Some(actual_type),
            ..Note::default()
        }
    }

    /// A diagnostic that says `header` above the failure path of `result`.
    pub(crate) fn says_failing(&mut self, header: String, result: &R) -> Note {
        Note {
            header: Some(header),
            detail: self.detail_lines(result),
            ..Note::default()
        }
    }

    /// `IncompatibleArgumentForwarding`: `header` above the failure path
    /// `ResultPrinter2` prints.
    pub(crate) fn says_forwarding_failed(&mut self, header: String, result: &R) -> Note {
        Note {
            header: Some(header),
            detail: crate::diagnostics::forwarding_detail_lines(
                &mut self.builder.factory.steep,
                result,
            ),
            ..Note::default()
        }
    }

    /// `ResultPrinter#detail_lines`.
    pub(crate) fn detail_lines(&mut self, result: &R) -> Option<String> {
        crate::diagnostics::detail_lines(&mut self.builder.factory.steep, result)
    }

    /// `Diagnostic::Ruby::UnresolvedOverloading`.
    pub(crate) fn unresolved_overloading(
        &mut self,
        method_name: &str,
        receiver_type: TypeId,
        entry: &crate::shape::Entry,
    ) -> Note {
        let header = format!(
            "Cannot find compatible overloading of method `{method_name}` of type `{}`",
            self.type_s(receiver_type)
        );
        let steep = &mut self.builder.factory.steep;
        let mut detail = String::from("Method types:");
        let definition = format!("  def {method_name}");
        for (index, overload) in entry.overloads.iter().enumerate() {
            let method_type = steep.read_method_type(overload.method_type);
            let text = crate::type_text::method_type(steep, &method_type);
            if index == 0 {
                detail.push_str(&format!("\n{definition}: {text}"));
            } else {
                detail.push_str(&format!("\n{}| {text}", " ".repeat(definition.len())));
            }
        }
        Note {
            header: Some(header),
            detail: Some(detail),
            ..Note::default()
        }
    }

    /// `type.to_s`.
    pub(crate) fn type_s(&self, ty: TypeId) -> String {
        crate::type_text::to_s(&self.builder.factory.steep, ty)
    }
}

/// `KeptSelf.inside?`: `node` is `body` or one of its nodes.
fn inside(body: &Tree, node: &Tree) -> bool {
    std::ptr::eq(body, node)
        || crate::local_assignments::nodes(body).any(|child| inside(child, node))
}

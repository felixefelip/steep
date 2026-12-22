//! `Postconditions::Inferrer`: what each method a file defines proves for
//! its callers, read off the file's typing (`Inferrer.infer`, with
//! `ReturnEstablishmentInferrer`, `RunsBlock` and `AttrWriterInferrer`).

use std::cell::RefCell;
use std::rc::Rc;
use steep_types::collections::HashMap;

use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::builder::{Builder, Config};
use crate::construction::{CallKind, CallRecord, Typing};
use crate::logic::Interpreter;
use crate::subtyping::Constraints;
use crate::type_env::{PureCall, TypeEnv};

/// A hash of names to types, in insertion order.
type Typed = Vec<(String, TypeId)>;

/// `{ gate_ivar: }` or `{ gate_via: }`, with the type it guards.
#[derive(Clone, Debug, PartialEq)]
pub enum Gate {
    Ivar(String),
    Via(Vec<String>),
}

#[derive(Clone, Debug)]
pub struct BlockCallEstablishment {
    pub keys: Vec<String>,
    pub consts: Vec<(String, TypeId)>,
    pub halt_keys: Vec<String>,
}

/// `InferredEntry`. Hashes are vectors in insertion order, sets vectors
/// without repeats.
#[derive(Clone, Debug, Default)]
pub struct InferredEntry {
    pub class_name: String,
    pub method_name: String,
    pub singleton: bool,
    pub ivars: Vec<(String, TypeId)>,
    pub self_type_string: Option<String>,
    pub when_true_ivars: Vec<(String, TypeId)>,
    pub when_true_methods: Vec<(String, TypeId)>,
    pub when_true_self_type_string: Option<String>,
    pub returns_establishes: Vec<String>,
    pub may_write_ivars: Vec<String>,
    pub self_call_deps: Vec<String>,
    pub unconditional_call_deps: Vec<String>,
    pub when_true_consts: Vec<(String, TypeId)>,
    pub when_true_call_deps: Vec<String>,
    pub disjunction_chains: Vec<Vec<Vec<String>>>,
    pub when_true_block_truthy: bool,
    pub block_forward_deps: Vec<String>,
    pub block_disjunction: Vec<Vec<String>>,
    pub block_call_establishments: Vec<BlockCallEstablishment>,
    pub param_call_deps: Vec<(usize, Vec<Vec<String>>)>,
    pub param_establishments: Vec<(usize, Vec<(String, TypeId)>)>,
    pub self_arg_calls: Vec<(String, Vec<usize>)>,
    pub returns_ivar: Option<String>,
    pub conditional_returns: Vec<(String, Gate, TypeId)>,
    pub conditional_const_returns: Vec<(String, Gate, TypeId)>,
    pub establishes_consts: Vec<(String, TypeId)>,
    pub const_establishments: Vec<(String, TypeId)>,
    pub delegates_to_instance: bool,
    pub runs_block: bool,
}

fn insert<T: PartialEq>(set: &mut Vec<T>, item: T) {
    if !set.contains(&item) {
        set.push(item);
    }
}

/// `hash[key] = value`: the key keeps its first position.
fn store<K: PartialEq, V>(hash: &mut Vec<(K, V)>, key: K, value: V) {
    match hash.iter_mut().find(|(k, _)| *k == key) {
        Some(slot) => slot.1 = value,
        None => hash.push((key, value)),
    }
}

fn has_key<K: PartialEq, V>(hash: &[(K, V)], key: &K) -> bool {
    hash.iter().any(|(k, _)| k == key)
}

fn sym(child: Option<&Child>) -> Option<String> {
    match child {
        Some(Child::Sym(name)) => Some(String::from_utf8_lossy(name).into_owned()),
        _ => None,
    }
}

fn nodes(node: &Tree) -> impl Iterator<Item = &Tree> {
    node.children.iter().filter_map(|child| match child {
        Child::Node(tree) => Some(tree),
        _ => None,
    })
}

/// `walk_nodes`: the node and its descendants, in preorder.
fn walk<'t>(node: &'t Tree, out: &mut Vec<&'t Tree>) {
    out.push(node);
    for child in nodes(node) {
        walk(child, out);
    }
}

fn preorder(node: &Tree) -> Vec<&Tree> {
    let mut out = Vec::new();
    walk(node, &mut out);
    out
}

fn any_node(node: &Tree, test: impl Fn(&Tree) -> bool) -> bool {
    preorder(node).into_iter().any(test)
}

fn contains_return(node: &Tree) -> bool {
    any_node(node, |n| n.kind == "return")
}

/// `each_statement`: a `begin`'s statements, or the node itself, each with
/// whether it is the last.
fn statements(body: &Tree) -> Vec<(&Tree, bool)> {
    if body.kind == "begin" {
        let list: Vec<&Tree> = nodes(body).collect();
        let count = list.len();
        list.into_iter()
            .enumerate()
            .map(|(index, stmt)| (stmt, index + 1 == count))
            .collect()
    } else {
        vec![(body, true)]
    }
}

fn last_statement(node: &Tree) -> Option<&Tree> {
    statements(node)
        .into_iter()
        .find(|(_, last)| *last)
        .map(|(stmt, _)| stmt)
}

/// `last_expression`.
fn last_expression(node: &Tree) -> Option<&Tree> {
    match node.kind {
        "begin" | "kwbegin" => match node.children.iter().rev().find(|c| **c != Child::Nil) {
            Some(Child::Node(last)) => last_expression(last),
            Some(_) => None,
            None => None,
        },
        _ => Some(node),
    }
}

fn self_receiver(receiver: Option<&Tree>) -> bool {
    receiver.is_none_or(|r| r.kind == "self")
}

/// A `send`'s arguments.
fn arguments(node: &Tree) -> &[Child] {
    node.children.get(2..).unwrap_or(&[])
}

/// `truthy_only_clause`: the one clause of a body's last statement, an
/// `if` with a single branch.
fn truthy_only_clause(body: &Tree) -> Option<&Tree> {
    let last = last_statement(body)?;
    if last.kind != "if" {
        return None;
    }
    match (last.node(1), last.node(2)) {
        (Some(clause), None) | (None, Some(clause)) => Some(clause),
        _ => None,
    }
}

fn unconditional_send(stmt: &Tree) -> Option<&Tree> {
    let node = match stmt.kind {
        "send" => Some(stmt),
        "lvasgn" | "ivasgn" | "gvasgn" | "cvasgn" => stmt.node(1),
        "casgn" => stmt.node(2),
        _ => None,
    }?;
    (node.kind == "send").then_some(node)
}

fn clause_returns(clause: &Tree, terminal: bool) -> bool {
    terminal || contains_return(clause)
}

/// `halting_gate`.
fn halting_gate(clause: &Tree) -> Option<Gate> {
    let all = preorder(clause);
    if let Some(ivasgn) = all.iter().find(|n| n.kind == "ivasgn") {
        return sym(ivasgn.children.first()).map(Gate::Ivar);
    }
    let mut candidates: Vec<String> = Vec::new();
    for n in all {
        if n.kind == "send" && self_receiver(n.node(0)) {
            if let Some(name) = sym(n.children.get(1)) {
                insert(&mut candidates, name);
            }
        }
    }
    (!candidates.is_empty()).then_some(Gate::Via(candidates))
}

/// `method_halt_gate`.
fn method_halt_gate(body: &Tree) -> Option<Gate> {
    for (stmt, terminal) in statements(body) {
        if stmt.kind != "if" {
            continue;
        }
        let abort = match (stmt.node(1), stmt.node(2)) {
            (Some(clause), None) | (None, Some(clause)) => clause,
            _ => continue,
        };
        if !clause_returns(abort, terminal) {
            continue;
        }
        if let Some(gate) = halting_gate(abort) {
            return Some(gate);
        }
    }
    None
}

fn flatten_disjunction(node: &Tree) -> Vec<&Tree> {
    if node.kind != "or" {
        return vec![node];
    }
    let mut out = Vec::new();
    for child in nodes(node) {
        out.extend(flatten_disjunction(child));
    }
    out
}

fn block_param_name(args: Option<&Tree>) -> Option<String> {
    nodes(args?)
        .find(|arg| arg.kind == "blockarg")
        .and_then(|arg| sym(arg.children.first()))
}

fn reads_block(node: Option<&Tree>, block_name: Option<&str>) -> bool {
    match (node, block_name) {
        (Some(node), Some(name)) => {
            node.kind == "lvar" && sym(node.children.first()).as_deref() == Some(name)
        }
        _ => false,
    }
}

fn block_value(node: &Tree, block_name: Option<&str>) -> bool {
    if node.kind == "yield" {
        return true;
    }
    node.kind == "send"
        && sym(node.children.get(1)).as_deref() == Some("call")
        && reads_block(node.node(0), block_name)
}

fn forwards_block(node: &Tree, block_name: Option<&str>) -> bool {
    node.kind == "send"
        && nodes(node)
            .any(|child| child.kind == "block_pass" && reads_block(child.node(0), block_name))
}

/// `returned_value`.
fn returned_value(body: &Tree) -> Option<&Tree> {
    let last = last_statement(body)?;
    if last.kind == "if" {
        if let Some(clause) = truthy_only_clause(body) {
            return last_statement(clause);
        }
    }
    Some(last)
}

fn param_lvar(node: Option<&Tree>, param: &str) -> bool {
    node.is_some_and(|n| n.kind == "lvar" && sym(n.children.first()).as_deref() == Some(param))
}

/// `self_attr_write`: `self.attr = rhs`.
fn self_attr_write(node: &Tree) -> Option<(String, &Tree)> {
    if node.kind != "send" {
        return None;
    }
    let method = sym(node.children.get(1))?;
    if !method.ends_with('=') || method == "==" {
        return None;
    }
    if node.node(0)?.kind != "self" {
        return None;
    }
    let rhs = node.node(2)?;
    Some((method[..method.len() - 1].to_string(), rhs))
}

fn own_attr_read(node: Option<&Tree>, own_attr: &str) -> bool {
    let Some(node) = node else { return false };
    match node.kind {
        "send" => {
            sym(node.children.get(1)).as_deref() == Some(own_attr)
                && arguments(node).is_empty()
                && self_receiver(node.node(0))
        }
        "ivar" => sym(node.children.first()) == Some(format!("@{own_attr}")),
        _ => false,
    }
}

/// `negation_operand`.
fn negation_operand(node: &Tree) -> Option<&Tree> {
    if node.kind == "begin" {
        return match node.children.last() {
            Some(Child::Node(last)) => negation_operand(last),
            _ => None,
        };
    }
    if node.kind == "send" && sym(node.children.get(1)).as_deref() == Some("!") {
        return node.node(0);
    }
    None
}

/// The `def` an `Inferrer` walks: a `def`, or a `defs` on `self` read as one.
#[derive(Clone, Copy)]
struct Def<'t> {
    name: &'t [u8],
    args: Option<&'t Tree>,
    body: Option<&'t Tree>,
}

impl<'t> Def<'t> {
    fn of(node: &'t Tree) -> Option<Def<'t>> {
        let skip = if node.kind == "defs" { 1 } else { 0 };
        let name = match node.children.get(skip) {
            Some(Child::Sym(name)) => name,
            _ => return None,
        };
        Some(Def {
            name,
            args: node.node(skip + 1),
            body: node.node(skip + 2),
        })
    }

    fn name(&self) -> String {
        String::from_utf8_lossy(self.name).into_owned()
    }

    fn arg_nodes(&self) -> Vec<&'t Tree> {
        self.args
            .map(|args| nodes(args).collect())
            .unwrap_or_default()
    }
}

fn const_name(node: Option<&Tree>) -> Option<String> {
    let node = node?;
    if node.kind != "const" {
        return None;
    }
    let name = sym(node.children.get(1))?;
    Some(match const_name(node.node(0)) {
        Some(parent) => format!("{parent}::{name}"),
        None => name,
    })
}

/// `walk_classes`.
fn walk_classes<'t>(node: &'t Tree, nesting: &[String], out: &mut Vec<(Def<'t>, String, bool)>) {
    match node.kind {
        "class" | "module" => {
            let body = if node.kind == "class" {
                node.node(2)
            } else {
                node.node(1)
            };
            let mut nesting = nesting.to_vec();
            if let Some(name) = const_name(node.node(0)) {
                nesting.push(name);
            }
            if let Some(body) = body {
                walk_classes(body, &nesting, out);
            }
        }
        "def" => {
            if !nesting.is_empty() {
                if let Some(def) = Def::of(node) {
                    out.push((def, nesting.join("::"), false));
                }
            }
        }
        "defs" => {
            if node.node(0).is_some_and(|r| r.kind == "self") && !nesting.is_empty() {
                if let Some(def) = Def::of(node) {
                    out.push((def, nesting.join("::"), true));
                }
            }
        }
        "begin" | "kwbegin" => {
            for child in nodes(node) {
                walk_classes(child, nesting, out);
            }
        }
        "sclass" => {
            if let Some(body) = node.node(1) {
                walk_singleton_body(body, nesting, out);
            }
        }
        _ => {
            for child in nodes(node) {
                walk_classes(child, nesting, out);
            }
        }
    }
}

fn walk_singleton_body<'t>(
    node: &'t Tree,
    nesting: &[String],
    out: &mut Vec<(Def<'t>, String, bool)>,
) {
    match node.kind {
        "def" => {
            if !nesting.is_empty() {
                if let Some(def) = Def::of(node) {
                    out.push((def, nesting.join("::"), true));
                }
            }
        }
        "begin" | "kwbegin" => {
            for child in nodes(node) {
                walk_singleton_body(child, nesting, out);
            }
        }
        _ => {}
    }
}

/// `AttrWriterInferrer#each_opened_class`.
fn opened_classes(node: &Tree, nesting: &[String], out: &mut Vec<String>) {
    match node.kind {
        "class" | "module" => {
            let mut nesting = nesting.to_vec();
            if let Some(name) = const_name(node.node(0)) {
                nesting.push(name);
                insert(out, nesting.join("::"));
            }
            if let Some(Child::Node(body)) = node.children.last() {
                opened_classes(body, &nesting, out);
            }
        }
        _ => {
            for child in nodes(node) {
                opened_classes(child, nesting, out);
            }
        }
    }
}

/// `MarkerNaming.pascal_case`.
fn pascal_case(method_name: &str) -> String {
    let sanitized = method_name
        .strip_suffix(['?', '!', '='])
        .unwrap_or(method_name);
    sanitized
        .split('_')
        .map(|part| {
            let mut chars = part.chars();
            match chars.next() {
                Some(first) => first.to_uppercase().chain(chars).collect(),
                None => String::new(),
            }
        })
        .collect()
}

/// `RunsBlock`'s count of the times a body yields: `None` where it cannot
/// tell, `Some(None)` where the body never ends normally.
type Yields = Option<Option<usize>>;

const NEVER: Yields = Some(None);

fn counted(node: &Tree) -> bool {
    matches!(
        node.kind,
        "yield" | "break" | "next" | "redo" | "retry" | "return"
    ) || nodes(node).any(counted)
}

fn counted_children(children: &[Child]) -> bool {
    children
        .iter()
        .any(|child| matches!(child, Child::Node(tree) if counted(tree)))
}

pub struct Inferrer<'i, 'a> {
    pub builder: &'i mut Builder<'a>,
    pub typing: &'i Typing,
    pub underscore_casts: bool,
    /// The file's nodes by kind and range, for the copies a `TypeEnv` keeps
    /// of the nodes it was told about.
    pub originals: HashMap<(&'static str, u32, u32), &'i Tree>,
}

impl<'i, 'a> Inferrer<'i, 'a> {
    pub fn new(
        builder: &'i mut Builder<'a>,
        typing: &'i Typing,
        root: &'i Tree,
        underscore_casts: bool,
    ) -> Self {
        let mut originals = HashMap::default();
        for node in preorder(root) {
            if let Some(range) = node.loc.as_ref().and_then(|loc| loc.expression) {
                originals
                    .entry((node.kind, range.begin, range.end))
                    .or_insert(node);
            }
        }
        Inferrer {
            builder,
            typing,
            underscore_casts,
            originals,
        }
    }

    /// `Inferrer.infer`.
    pub fn infer(&mut self, root: &Tree) -> Vec<InferredEntry> {
        let mut defs = Vec::new();
        walk_classes(root, &[], &mut defs);
        let mut results = Vec::new();
        for (def, class_name, singleton) in defs {
            if let Some(entry) = self.entry(def, &class_name, singleton) {
                results.push(entry);
            }
        }
        results.extend(self.attr_writer_entries(root));
        results
    }

    fn entry(&mut self, def: Def<'_>, class_name: &str, singleton: bool) -> Option<InferredEntry> {
        let ivars = self.ivar_refinements(def, class_name, singleton);
        let (when_true_ivars, when_true_methods) =
            self.when_true_refinements(def, class_name, singleton);
        let returns_establishes = self.return_establishments(def);
        let may_write_ivars = self.ivar_writes(def, class_name, singleton);
        let self_call_deps = self.self_call_deps(def);
        let unconditional_call_deps = self.unconditional_call_deps(def);
        let (when_true_consts, when_true_call_deps) = self.when_true_facts(def.body);
        let disjunction_chains = self.disjunction_operands(def);
        let (when_true_block_truthy, block_forward_deps) = self.block_truthy(def);
        let block_disjunction = self.block_disjunction(def);
        let block_call_establishments = self.block_call_establishments(def);
        let param_call_deps = self.param_call_deps(def);
        let param_establishments = self.param_establishments(def);
        let self_arg_calls = self.self_arg_calls(def);
        let returns_ivar = self.returns_ivar(def, class_name, singleton);
        let conditional_returns = self.conditional_returns(def, class_name, singleton);
        let conditional_const_returns = self.conditional_const_returns(def);
        let const_establishments = self.const_establishments(def);
        let establishes_consts = self.establishes_consts(def, singleton);
        let delegates_to_instance = self.delegates_to_instance(def, class_name, singleton);
        let runs_block = self.runs_block_once(def);
        if !runs_block
            && ivars.is_empty()
            && when_true_ivars.is_empty()
            && when_true_methods.is_empty()
            && returns_establishes.is_empty()
            && may_write_ivars.is_empty()
            && self_call_deps.is_empty()
            && returns_ivar.is_none()
            && conditional_returns.is_empty()
            && conditional_const_returns.is_empty()
            && establishes_consts.is_empty()
            && const_establishments.is_empty()
            && !delegates_to_instance
            && !when_true_block_truthy
            && block_forward_deps.is_empty()
            && block_disjunction.is_empty()
            && block_call_establishments.is_empty()
            && param_call_deps.is_empty()
            && self_arg_calls.is_empty()
            && param_establishments.is_empty()
        {
            return None;
        }
        let method_name = def.name();
        let marker = || {
            (!singleton && !pascal_case(&method_name).is_empty()).then(|| {
                let class_name = class_name.strip_prefix("::").unwrap_or(class_name);
                format!(
                    "::{class_name} & ::{class_name}::After{}",
                    pascal_case(&method_name)
                )
            })
        };
        let self_type_string = if ivars.is_empty() { None } else { marker() };
        let when_true_self_type_string =
            if when_true_ivars.is_empty() && when_true_methods.is_empty() {
                None
            } else {
                marker()
            };
        Some(InferredEntry {
            class_name: class_name.to_string(),
            method_name: method_name.clone(),
            singleton,
            ivars,
            self_type_string,
            when_true_ivars,
            when_true_methods,
            when_true_self_type_string,
            returns_establishes,
            may_write_ivars,
            self_call_deps,
            unconditional_call_deps,
            when_true_consts,
            when_true_call_deps,
            disjunction_chains,
            when_true_block_truthy,
            block_forward_deps,
            block_disjunction,
            block_call_establishments,
            param_call_deps,
            param_establishments,
            self_arg_calls,
            returns_ivar,
            conditional_returns,
            conditional_const_returns,
            establishes_consts,
            const_establishments,
            delegates_to_instance,
            runs_block,
        })
    }

    // ---- types

    fn steep(&mut self) -> &mut crate::types::Steep {
        &mut self.builder.factory.steep
    }

    fn is(&self, ty: TypeId, kind: fn(&crate::types::Kinds) -> steep_types::Symbol) -> bool {
        let steep = &self.builder.factory.steep;
        steep.kind(ty) == kind(&steep.k)
    }

    fn kids(&self, ty: TypeId) -> Vec<TypeId> {
        self.builder.factory.steep.kids(ty).to_vec()
    }

    fn instance(&mut self, name: &str) -> TypeId {
        let k = self.builder.factory.steep.k.name_instance;
        self.steep().intern(k, name, &[])
    }

    fn singleton_of(&mut self, name: &str) -> TypeId {
        let k = self.builder.factory.steep.k.singleton;
        self.steep().intern(k, name, &[])
    }

    fn nil_type(&mut self) -> TypeId {
        let k = self.builder.factory.steep.k.nil;
        self.steep().base(k)
    }

    fn same(&mut self, a: TypeId, b: TypeId) -> bool {
        self.steep().same(a, b)
    }

    fn type_of(&self, node: &Tree) -> Option<TypeId> {
        self.typing.type_of(node)
    }

    fn call_of(&self, node: &Tree) -> Option<&'i CallRecord> {
        self.typing.call_of(node)
    }

    /// `intrinsic_type_of`.
    fn intrinsic_type_of(&mut self, node: &Tree) -> Option<TypeId> {
        Some(match node.kind {
            "nil" => self.nil_type(),
            "str" | "dstr" => self.instance("::String"),
            "int" => self.instance("::Integer"),
            "float" => self.instance("::Float"),
            "sym" | "dsym" => self.instance("::Symbol"),
            "true" | "false" => {
                let k = self.builder.factory.steep.k.literal;
                let atom = if node.kind == "true" {
                    "b:true"
                } else {
                    "b:false"
                };
                self.steep().intern(k, atom, &[])
            }
            "regexp" => self.instance("::Regexp"),
            _ => return self.type_of(node),
        })
    }

    /// `Union.used_as_untyped?`.
    fn used_as_untyped(&self, ty: TypeId) -> bool {
        let any = |t: TypeId| self.is(t, |k| k.any);
        any(ty) || (self.is(ty, |k| k.union) && self.kids(ty).into_iter().any(any))
    }

    fn has_free_variables(&self, ty: TypeId) -> bool {
        self.is(ty, |k| k.var)
            || self.is(ty, |k| k.self_type)
            || self.is(ty, |k| k.instance)
            || self.is(ty, |k| k.class)
            || self
                .kids(ty)
                .into_iter()
                .any(|kid| self.has_free_variables(kid))
    }

    fn nilable(&self, ty: TypeId) -> bool {
        self.is(ty, |k| k.nil)
            || (self.is(ty, |k| k.union)
                && self.kids(ty).into_iter().any(|t| self.is(t, |k| k.nil)))
    }

    /// `subtract_nil`.
    fn subtract_nil(&mut self, ty: TypeId) -> TypeId {
        if !self.is(ty, |k| k.union) {
            return ty;
        }
        let members = self.kids(ty);
        let remaining: Vec<TypeId> = members
            .iter()
            .copied()
            .filter(|&t| !self.is(t, |k| k.nil))
            .collect();
        if remaining.len() == members.len() {
            return ty;
        }
        if remaining.is_empty() {
            return self.nil_type();
        }
        self.steep().union(&remaining)
    }

    fn nil_free(&mut self, ty: TypeId) -> bool {
        let subtracted = self.subtract_nil(ty);
        self.same(subtracted, ty)
    }

    /// `strict_subtype?`.
    fn strict_subtype(&mut self, sub: TypeId, sup: TypeId) -> bool {
        if self.same(sub, sup) {
            return false;
        }
        let object = self.instance("::Object");
        let class = self.singleton_of("::Object");
        let constraints = Rc::new(RefCell::new(Constraints::default()));
        self.builder
            .push_variable_bounds(0, Vec::new(), |b| {
                b.check(0, sub, sup, constraints, object, object, class)
            })
            .is_ok_and(|r| r.success())
    }

    fn is_boolean(&self, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        if self.is(ty, |k| k.boolean) || steep.is_logic(ty) {
            return true;
        }
        if self.is(ty, |k| k.literal) {
            let atom = steep.types.text(steep.atom(ty));
            return atom == "b:true" || atom == "b:false";
        }
        if self.is(ty, |k| k.union) {
            let members = self.kids(ty);
            return members.iter().any(|&m| self.is_boolean(m))
                && members
                    .iter()
                    .all(|&m| self.is(m, |k| k.any) || self.is_boolean(m));
        }
        false
    }

    // ---- definitions

    fn definition(
        &mut self,
        class_name: &str,
        singleton: bool,
    ) -> Option<Rc<steep_rbs::definition::Definition>> {
        if class_name.is_empty() {
            return None;
        }
        let name: Rc<str> = Rc::from(format!("::{class_name}").as_str());
        let builder = &mut self.builder.factory.builder;
        if singleton {
            builder.build_singleton(&name).ok()
        } else {
            builder.build_instance(&name).ok()
        }
    }

    /// `declared_ivar_types`.
    fn declared_ivars(&mut self, class_name: &str, singleton: bool) -> Vec<(String, TypeId)> {
        let Some(definition) = self.definition(class_name, singleton) else {
            return Vec::new();
        };
        definition
            .variable_types()
            .into_iter()
            .filter(|(tag, _, _)| *tag == "IV")
            .map(|(_, name, ty)| (name.to_string(), ty))
            .collect::<Vec<_>>()
            .into_iter()
            .map(|(name, ty)| (name, self.builder.factory.ty(ty)))
            .collect()
    }

    /// The return types of each method type a method is defined with.
    fn return_types(
        &mut self,
        definition: &steep_rbs::definition::Definition,
        method: &str,
    ) -> Option<Vec<TypeId>> {
        let rbs: Vec<TypeId> = definition
            .method(method)?
            .defs()
            .iter()
            .map(|def| def.ty())
            .collect();
        Some(
            rbs.into_iter()
                .map(|ty| {
                    let method_type = self.builder.factory.method_type(ty);
                    let steep = &self.builder.factory.steep;
                    crate::logic::return_of(steep, crate::logic::function_of(steep, method_type))
                })
                .collect(),
        )
    }

    /// `declared_method_return_type`.
    fn declared_method_return_type(
        &mut self,
        class_name: &str,
        method: &str,
        singleton: bool,
    ) -> Option<TypeId> {
        let definition = self.definition(class_name, singleton)?;
        if definition.method(method)?.is_private() {
            return None;
        }
        match self.return_types(&definition, method)?[..] {
            [only] => Some(only),
            _ => None,
        }
    }

    /// `nonnil_return_of_self_method`.
    fn nonnil_return_of_self_method(
        &mut self,
        method: &str,
        class_name: &str,
        singleton: bool,
    ) -> Option<TypeId> {
        let definition = self.definition(class_name, singleton)?;
        let returns = self.return_types(&definition, method)?;
        if returns.is_empty() {
            return None;
        }
        let ret = self.steep().union(&returns);
        let nonnil = self.subtract_nil(ret);
        (!self.same(nonnil, ret)).then_some(nonnil)
    }

    /// The first method type's return type of `type`'s `attr`, for an
    /// instance type (`declared_attr_read_type`, `declared_reader_type`).
    fn first_return_of(&mut self, ty: TypeId, attr: &str) -> Option<TypeId> {
        if !self.is(ty, |k| k.name_instance) {
            return None;
        }
        let name = {
            let steep = &self.builder.factory.steep;
            steep.types.text(steep.atom(ty)).to_string()
        };
        let definition = self
            .builder
            .factory
            .builder
            .build_instance(&name.as_str().into())
            .ok()?;
        self.return_types(&definition, attr)?.first().copied()
    }

    fn instance_type_names(&self, ty: TypeId, out: &mut Vec<String>) {
        if self.is(ty, |k| k.name_instance) {
            let steep = &self.builder.factory.steep;
            out.push(steep.types.text(steep.atom(ty)).to_string());
        } else if self.is(ty, |k| k.union) || self.is(ty, |k| k.intersection) {
            for kid in self.kids(ty) {
                self.instance_type_names(kid, out);
            }
        }
    }

    /// `resolve_method_return`.
    fn resolve_method_return(&mut self, ty: TypeId, method: &str) -> Option<TypeId> {
        let mut names = Vec::new();
        self.instance_type_names(ty, &mut names);
        let mut candidates = Vec::new();
        for name in names {
            let Ok(definition) = self
                .builder
                .factory
                .builder
                .build_instance(&name.as_str().into())
            else {
                continue;
            };
            let Some(returns) = self.return_types(&definition, method) else {
                continue;
            };
            if returns.is_empty() {
                continue;
            }
            candidates.push(self.steep().union(&returns));
        }
        let mut best = *candidates.first()?;
        for candidate in candidates.into_iter().skip(1) {
            if self.strict_subtype(candidate, best) {
                best = candidate;
            }
        }
        Some(best)
    }

    // ---- calls

    /// The `Type#method` keys of a typed call's decls (`collect_call_keys`).
    fn call_keys(&self, node: &Tree, keys: &mut Vec<String>) {
        let Some(call) = self.call_of(node) else {
            return;
        };
        if call.kind != CallKind::Typed {
            return;
        }
        for name in &call.decl_names {
            let Some(at) = name.rfind(['#', '.']) else {
                continue;
            };
            let owner = name[..at].strip_prefix("::").unwrap_or(&name[..at]);
            insert(keys, format!("{owner}#{}", &name[at + 1..]));
        }
    }

    /// `call_entry_keys`: the decls' names as they are written.
    fn call_entry_keys(&self, node: &Tree) -> Vec<String> {
        match self.call_of(node) {
            Some(call) if matches!(call.kind, CallKind::Typed | CallKind::Error) => call
                .decl_names
                .iter()
                .map(|name| name.strip_prefix("::").unwrap_or(name).to_string())
                .collect(),
            _ => Vec::new(),
        }
    }

    fn attr_call(&self, node: &Tree) -> bool {
        self.call_of(node).is_some_and(|call| {
            matches!(call.kind, CallKind::Typed | CallKind::Error) && call.attrs
        })
    }

    // ---- collectors

    fn ivar_refinements(
        &mut self,
        def: Def<'_>,
        class_name: &str,
        singleton: bool,
    ) -> Vec<(String, TypeId)> {
        let Some(body) = def.body else {
            return Vec::new();
        };
        let mut last_writes: Vec<(String, TypeId)> = Vec::new();
        for node in preorder(body) {
            if node.kind != "ivasgn" {
                continue;
            }
            let (Some(name), Some(rhs)) = (sym(node.children.first()), node.node(1)) else {
                continue;
            };
            if let Some(ty) = self.intrinsic_type_of(rhs) {
                store(&mut last_writes, name, ty);
            }
        }
        if last_writes.is_empty() {
            return Vec::new();
        }
        let declared = self.declared_ivars(class_name, singleton);
        let mut result = Vec::new();
        for (name, rhs) in last_writes {
            let Some(&(_, declared)) = declared.iter().find(|(n, _)| *n == name) else {
                continue;
            };
            if self.strict_subtype(rhs, declared) {
                result.push((name, rhs));
            }
        }
        result
    }

    /// `collect_when_true_nonnil_refinements`.
    fn when_true_refinements(
        &mut self,
        def: Def<'_>,
        class_name: &str,
        singleton: bool,
    ) -> (Typed, Typed) {
        let Some(last) = def.body.and_then(last_expression) else {
            return Default::default();
        };
        let seeds = self.pure_call_seeds(last, class_name, singleton);
        if !self.predicate_body(last)
            && !self.boolean_slot_predicate(last, &seeds, class_name, &def.name(), singleton)
        {
            return Default::default();
        }
        let ivars = self.declared_ivars(class_name, singleton);
        if ivars.is_empty() && seeds.is_empty() {
            return Default::default();
        }
        let mut env = TypeEnv::default().refine_types(&[], &ivars, &[]);
        for (node, call, ty) in &seeds {
            env = env.merge_pure_call(PureCall {
                node: Rc::new((*node).clone()),
                return_type: call.return_type,
                ty: Some(*ty),
                receiver_type: Some(call.receiver_type),
                reach: None,
            });
        }
        let Some(truthy) = self.evaluate_truthy(class_name, singleton, Rc::new(env), last) else {
            return Default::default();
        };
        if truthy.unreachable {
            return Default::default();
        }
        let mut narrowed_ivars = Vec::new();
        for (name, refined) in truthy.env.ivars.clone() {
            let Some(&(_, declared)) = ivars.iter().find(|(n, _)| *n == name) else {
                continue;
            };
            if !self.same(refined, declared) && self.strict_subtype(refined, declared) {
                narrowed_ivars.push((name, refined));
            }
        }
        let mut narrowed_methods = Vec::new();
        if !seeds.is_empty() {
            for call in truthy.env.pure_calls.clone() {
                if !seeds.iter().any(|(node, _, _)| node.same_shape(&call.node)) {
                    continue;
                }
                let refined = call.current_type();
                let Some(method_name) = sym(call.node.children.get(1)) else {
                    continue;
                };
                let Some(declared) =
                    self.declared_method_return_type(class_name, &method_name, singleton)
                else {
                    continue;
                };
                if !self.same(refined, declared) && self.strict_subtype(refined, declared) {
                    store(&mut narrowed_methods, method_name, refined);
                }
            }
        }
        (narrowed_ivars, narrowed_methods)
    }

    /// `pure_call_seeds`: the last seed of each shape, at the place the
    /// shape was first seen.
    fn pure_call_seeds<'t>(
        &mut self,
        node: &'t Tree,
        class_name: &str,
        singleton: bool,
    ) -> Vec<(&'t Tree, &'i CallRecord, TypeId)> {
        let mut seeds: Vec<(&'t Tree, &'i CallRecord, TypeId)> = Vec::new();
        for descendant in preorder(node) {
            if descendant.kind != "send"
                || !arguments(descendant).is_empty()
                || !self_receiver(descendant.node(0))
            {
                continue;
            }
            let Some(call) = self.call_of(descendant) else {
                continue;
            };
            if call.kind != CallKind::Typed || !call.pure {
                continue;
            }
            let Some(method_name) = sym(descendant.children.get(1)) else {
                continue;
            };
            let declared = self.declared_method_return_type(class_name, &method_name, singleton);
            let Some(ty) = declared.or_else(|| self.type_of(descendant)) else {
                continue;
            };
            if self.builder.factory.steep.is_logic(ty) {
                continue;
            }
            match seeds
                .iter_mut()
                .find(|(seen, _, _)| seen.same_shape(descendant))
            {
                Some(slot) => *slot = (slot.0, call, ty),
                None => seeds.push((descendant, call, ty)),
            }
        }
        seeds
    }

    fn predicate_body(&self, node: &Tree) -> bool {
        match node.kind {
            "and" | "or" => nodes(node).take(2).any(|side| self.predicate_body(side)),
            _ => self
                .type_of(node)
                .is_some_and(|ty| self.builder.factory.steep.is_logic(ty)),
        }
    }

    fn boolean_slot_predicate(
        &mut self,
        node: &Tree,
        seeds: &[(&Tree, &CallRecord, TypeId)],
        class_name: &str,
        method_name: &str,
        singleton: bool,
    ) -> bool {
        if seeds.is_empty() {
            return false;
        }
        let returns = self.declared_method_return_type(class_name, method_name, singleton);
        if !returns.is_some_and(|ty| self.is_boolean(ty)) {
            return false;
        }
        preorder(node).into_iter().any(|descendant| {
            descendant.kind == "send"
                && descendant.node(0).is_some_and(|receiver| {
                    seeds
                        .iter()
                        .find(|(seed, _, _)| seed.same_shape(receiver))
                        .is_some_and(|&(_, _, ty)| self.nilable(ty))
                })
        })
    }

    /// `evaluate_truthy`.
    fn evaluate_truthy(
        &mut self,
        class_name: &str,
        singleton: bool,
        env: crate::type_env::Env,
        node: &Tree,
    ) -> Option<crate::logic::Outcome> {
        if node.kind == "and" {
            let left = self.evaluate_truthy(class_name, singleton, env, node.node(0)?)?;
            if left.unreachable {
                return Some(left);
            }
            return self.evaluate_truthy(class_name, singleton, left.env, node.node(1)?);
        }
        let name = format!("::{class_name}");
        let instance_type = if singleton {
            self.singleton_of(&name)
        } else {
            self.instance(&name)
        };
        let class_type = self.singleton_of(&name);
        let config = Config {
            self_type: Some(instance_type),
            class_type: Some(class_type),
            instance_type: Some(instance_type),
            variable_bounds: HashMap::default(),
        };
        let postconditions = crate::postconditions::Store::default();
        let mut interpreter = Interpreter {
            builder: &mut *self.builder,
            typing: self.typing,
            config: &config,
            underscore_casts: self.underscore_casts,
            self_type: Some(instance_type),
            logic_envs: &self.typing.logic_envs,
            postconditions: &postconditions,
        };
        interpreter.eval(&env, node).ok().map(|(truthy, _)| truthy)
    }

    /// `ReturnEstablishmentInferrer#establishments`.
    fn return_establishments(&mut self, def: Def<'_>) -> Vec<String> {
        let Some(body) = def.body else {
            return Vec::new();
        };
        let Some(last) = last_expression(body) else {
            return Vec::new();
        };
        if last.kind != "lvar" {
            return Vec::new();
        }
        let Some(returned_name) = sym(last.children.first()) else {
            return Vec::new();
        };
        let Some(returned_type) = self.type_of(last) else {
            return Vec::new();
        };
        let mut last_writes: Vec<(String, TypeId)> = Vec::new();
        for descendant in preorder(body).into_iter().skip(1) {
            if descendant.kind != "send" {
                continue;
            }
            if !descendant.node(0).is_some_and(|r| {
                r.kind == "lvar" && sym(r.children.first()).as_deref() == Some(&returned_name)
            }) {
                continue;
            }
            let Some(name) = sym(descendant.children.get(1)) else {
                continue;
            };
            if !name.ends_with('=') || name == "==" || name == "[]=" {
                continue;
            }
            let Some(Child::Node(rhs)) = arguments(descendant).last() else {
                continue;
            };
            let attr = &name[..name.len() - 1];
            if attr.is_empty() {
                continue;
            }
            if let Some(ty) = self.intrinsic_type_of(rhs) {
                store(&mut last_writes, attr.to_string(), ty);
            }
        }
        let mut result = Vec::new();
        for (attr, rhs) in last_writes {
            let Some(declared) = self.first_return_of(returned_type, &attr) else {
                continue;
            };
            if self.strict_subtype(rhs, declared) {
                result.push(attr);
            }
        }
        result
    }

    fn ivar_writes(&mut self, def: Def<'_>, class_name: &str, singleton: bool) -> Vec<String> {
        let Some(body) = def.body else {
            return Vec::new();
        };
        let declared = self.declared_ivars(class_name, singleton);
        let mut writes = Vec::new();
        for node in preorder(body) {
            if node.kind == "ivasgn" {
                if let Some(name) = sym(node.children.first()) {
                    if declared.iter().any(|(n, _)| *n == name) {
                        insert(&mut writes, name);
                    }
                }
            }
        }
        writes
    }

    fn self_call_deps(&self, def: Def<'_>) -> Vec<String> {
        let Some(body) = def.body else {
            return Vec::new();
        };
        let mut deps = Vec::new();
        for node in preorder(body) {
            if matches!(node.kind, "send" | "csend") && self_receiver(node.node(0)) {
                self.call_keys(node, &mut deps);
            }
        }
        deps
    }

    fn unconditional_call_deps(&self, def: Def<'_>) -> Vec<String> {
        let Some(body) = def.body else {
            return Vec::new();
        };
        if method_halt_gate(body).is_some() {
            return Vec::new();
        }
        let mut deps = Vec::new();
        for (stmt, _) in statements(body) {
            if let Some(send) = unconditional_send(stmt) {
                self.call_keys(send, &mut deps);
            }
        }
        deps
    }

    fn positional_param_names(def: Def<'_>) -> Vec<String> {
        def.arg_nodes()
            .into_iter()
            .filter(|arg| matches!(arg.kind, "arg" | "optarg"))
            .filter_map(|arg| sym(arg.children.first()))
            .collect()
    }

    fn param_call_deps(&self, def: Def<'_>) -> Vec<(usize, Vec<Vec<String>>)> {
        let Some(body) = def.body else {
            return Vec::new();
        };
        if method_halt_gate(body).is_some() {
            return Vec::new();
        }
        let names = Self::positional_param_names(def);
        if names.is_empty() {
            return Vec::new();
        }
        let mut result: Vec<(usize, Vec<Vec<String>>)> = Vec::new();
        for (stmt, _) in statements(body) {
            let Some(send) = unconditional_send(stmt) else {
                continue;
            };
            let Some(receiver) = send.node(0) else {
                continue;
            };
            if receiver.kind != "lvar" {
                continue;
            }
            let Some(index) =
                sym(receiver.children.first()).and_then(|n| names.iter().position(|p| *p == n))
            else {
                continue;
            };
            let mut keys = Vec::new();
            for key in self.call_entry_keys(send) {
                insert(&mut keys, key);
            }
            if keys.is_empty() {
                continue;
            }
            match result.iter_mut().find(|(i, _)| *i == index) {
                Some(slot) => slot.1.push(keys),
                None => result.push((index, vec![keys])),
            }
        }
        result
    }

    fn leading_positional_param_names(def: Def<'_>) -> Vec<String> {
        let mut leading: Vec<&Tree> = def
            .args
            .map(|args| {
                args.children
                    .iter()
                    .map_while(|arg| match arg {
                        Child::Node(arg) if matches!(arg.kind, "arg" | "optarg") => Some(arg),
                        _ => None,
                    })
                    .collect()
            })
            .unwrap_or_default();
        if let Some(first_optional) = leading.iter().position(|arg| arg.kind == "optarg") {
            if leading[first_optional..]
                .iter()
                .any(|arg| arg.kind == "arg")
            {
                leading.truncate(first_optional);
            }
        }
        leading
            .into_iter()
            .filter_map(|arg| sym(arg.children.first()))
            .collect()
    }

    /// `param_attr_write`: `param.attr = value`, through an attribute
    /// writer: the param, the attribute, the value and the send.
    fn param_attr_write<'t>(
        &self,
        stmt: &'t Tree,
        names: &[String],
    ) -> Option<(String, String, &'t Tree, &'t Tree)> {
        if stmt.kind != "send" {
            return None;
        }
        let receiver = stmt.node(0)?;
        if receiver.kind != "lvar" {
            return None;
        }
        let param = sym(receiver.children.first())?;
        if !names.contains(&param) || arguments(stmt).len() != 1 {
            return None;
        }
        let setter = sym(stmt.children.get(1))?;
        let attr = setter.strip_suffix('=')?;
        if attr.is_empty() || !attr.chars().all(|c| c.is_alphanumeric() || c == '_') {
            return None;
        }
        if !self.attr_call(stmt) {
            return None;
        }
        let value = stmt.node(2)?;
        Some((param, attr.to_string(), value, stmt))
    }

    fn inert(&self, node: &Tree) -> bool {
        const INERT: &[&str] = &[
            "int", "float", "rational", "complex", "str", "sym", "nil", "true", "false", "self",
            "lvar", "ivar", "const", "cbase", "begin", "array", "lvasgn", "ivasgn",
        ];
        let inert_node = INERT.contains(&node.kind)
            || (node.kind == "send" && node.children.len() == 2 && self.attr_call(node));
        inert_node && nodes(node).all(|child| self.inert(child))
    }

    fn param_establishments(&mut self, def: Def<'_>) -> Vec<(usize, Vec<(String, TypeId)>)> {
        let Some(body) = def.body else {
            return Vec::new();
        };
        if method_halt_gate(body).is_some() || contains_return(body) {
            return Vec::new();
        }
        let names = Self::leading_positional_param_names(def);
        if names.is_empty() {
            return Vec::new();
        }
        let mut live = names.clone();
        let mut writes: Vec<(String, Vec<(String, &Tree)>)> = Vec::new();
        for (stmt, _) in statements(body) {
            let write = self.param_attr_write(stmt, &live);
            let evaluated = write.as_ref().map_or(stmt, |w| w.2);
            if !self.inert(evaluated) {
                writes.clear();
            }
            live.retain(|name| {
                !any_node(evaluated, |n| {
                    n.kind == "lvasgn" && sym(n.children.first()).as_ref() == Some(name)
                })
            });
            writes.retain(|(name, _)| live.contains(name));
            let Some((param, attr, _, node)) = write else {
                continue;
            };
            for (_, attrs) in writes.iter_mut() {
                attrs.retain(|(a, _)| *a != attr);
            }
            match writes.iter_mut().find(|(p, _)| *p == param) {
                Some((_, attrs)) => store(attrs, attr, node),
                None => writes.push((param, vec![(attr, node)])),
            }
        }
        let mut result = Vec::new();
        for (name, attrs) in writes {
            let mut established = Vec::new();
            for (attr, node) in attrs {
                let Some(ty) = node.node(2).and_then(|value| self.type_of(value)) else {
                    continue;
                };
                if self.used_as_untyped(ty) || self.has_free_variables(ty) {
                    continue;
                }
                let Some(receiver_type) = node.node(0).and_then(|r| self.type_of(r)) else {
                    continue;
                };
                let Some(declared) = self.first_return_of(receiver_type, &attr) else {
                    continue;
                };
                if self.strict_subtype(ty, declared) {
                    established.push((attr, ty));
                }
            }
            if !established.is_empty() {
                let index = names.iter().position(|n| *n == name).expect("a live param");
                result.push((index, established));
            }
        }
        result
    }

    fn self_arg_calls(&self, def: Def<'_>) -> Vec<(String, Vec<usize>)> {
        let Some(body) = def.body else {
            return Vec::new();
        };
        if method_halt_gate(body).is_some() {
            return Vec::new();
        }
        let mut result: Vec<(String, Vec<usize>)> = Vec::new();
        for (stmt, _) in statements(body) {
            let Some(send) = unconditional_send(stmt) else {
                continue;
            };
            let indices: Vec<usize> = arguments(send)
                .iter()
                .enumerate()
                .filter(|(_, arg)| matches!(arg, Child::Node(n) if n.kind == "self"))
                .map(|(index, _)| index)
                .collect();
            if indices.is_empty() {
                continue;
            }
            for key in self.call_entry_keys(send) {
                let slot = match result.iter().position(|(k, _)| *k == key) {
                    Some(at) => &mut result[at].1,
                    None => {
                        result.push((key, Vec::new()));
                        &mut result.last_mut().expect("pushed").1
                    }
                };
                for &index in &indices {
                    insert(slot, index);
                }
            }
        }
        result
    }

    /// `resolved_const_name`.
    fn resolved_const_name(&self, node: &Tree) -> Option<String> {
        if let Some(ty) = self.type_of(node) {
            if self.is(ty, |k| k.singleton) {
                let steep = &self.builder.factory.steep;
                let name = steep.types.text(steep.atom(ty));
                return Some(name.strip_prefix("::").unwrap_or(name).to_string());
            }
        }
        fn lexical(node: &Tree) -> Option<String> {
            if node.kind != "const" {
                return None;
            }
            let name = sym(node.children.get(1))?;
            Some(match node.node(0) {
                Some(parent) => format!("{}::{name}", lexical(parent).unwrap_or_default()),
                None => name,
            })
        }
        lexical(node).map(|name| name.strip_prefix("::").map(str::to_string).unwrap_or(name))
    }

    /// `const_attr_write`: `Const.attr = rhs`, as `Const.attr`.
    fn const_attr_write<'t>(&self, node: &'t Tree) -> Option<(String, &'t Tree)> {
        if node.kind != "send" {
            return None;
        }
        let method = sym(node.children.get(1))?;
        if !method.ends_with('=') || method == "==" || method == "[]=" {
            return None;
        }
        let receiver = node.node(0)?;
        if receiver.kind != "const" {
            return None;
        }
        let const_name = self.resolved_const_name(receiver)?;
        let rhs = node.node(2)?;
        Some((format!("{const_name}.{}", &method[..method.len() - 1]), rhs))
    }

    /// `nonnil_value_type`.
    fn nonnil_value_type(&mut self, rhs: &Tree) -> Option<TypeId> {
        let ty = self.type_of(rhs)?;
        if self.used_as_untyped(ty) || !self.nil_free(ty) {
            return None;
        }
        Some(ty)
    }

    /// `when_true_facts`.
    fn when_true_facts(&mut self, body: Option<&Tree>) -> (Vec<(String, TypeId)>, Vec<String>) {
        let Some(body) = body else {
            return Default::default();
        };
        if contains_return(body) {
            return Default::default();
        }
        let Some(clause) = truthy_only_clause(body) else {
            return Default::default();
        };
        let mut writes = Vec::new();
        let mut deps = Vec::new();
        for (stmt, _) in statements(clause) {
            if let Some((path, rhs)) = self.const_attr_write(stmt) {
                if has_key(&writes, &path) {
                    continue;
                }
                if let Some(ty) = self.nonnil_value_type(rhs) {
                    writes.push((path, ty));
                }
            } else if let Some(send) = unconditional_send(stmt) {
                self.call_keys(send, &mut deps);
            }
        }
        (writes, deps)
    }

    fn block_truthy(&self, def: Def<'_>) -> (bool, Vec<String>) {
        let Some(body) = def.body else {
            return Default::default();
        };
        if contains_return(body) {
            return Default::default();
        }
        let Some(value) = returned_value(body) else {
            return Default::default();
        };
        let block_name = block_param_name(def.args);
        if block_value(value, block_name.as_deref()) {
            return (true, Vec::new());
        }
        let mut deps = Vec::new();
        if forwards_block(value, block_name.as_deref()) {
            self.call_keys(value, &mut deps);
        }
        (false, deps)
    }

    fn block_call_establishments(&mut self, def: Def<'_>) -> Vec<BlockCallEstablishment> {
        let Some(body) = def.body else {
            return Vec::new();
        };
        if contains_return(body) {
            return Vec::new();
        }
        let Some((value, halt_keys)) = self.block_value_with_gate(body, Vec::new()) else {
            return Vec::new();
        };
        if !value.node(0).is_some_and(|send| send.kind == "send") {
            return Vec::new();
        }
        let (consts, _) = self.when_true_facts(value.node(2));
        if consts.is_empty() {
            return Vec::new();
        }
        let mut keys = Vec::new();
        self.call_keys(value, &mut keys);
        if keys.is_empty() {
            return Vec::new();
        }
        vec![BlockCallEstablishment {
            keys,
            consts,
            halt_keys,
        }]
    }

    fn block_value_with_gate<'t>(
        &self,
        node: &'t Tree,
        halt_keys: Vec<String>,
    ) -> Option<(&'t Tree, Vec<String>)> {
        let last = last_statement(node)?;
        if last.kind == "block" {
            return Some((last, halt_keys));
        }
        if last.kind != "if" {
            return None;
        }
        match (last.node(1), last.node(2)) {
            (Some(clause), None) | (None, Some(clause)) => {
                self.block_value_with_gate(clause, halt_keys)
            }
            (Some(true_clause), Some(false_clause)) => {
                for (carrier, alternative) in
                    [(true_clause, false_clause), (false_clause, true_clause)]
                {
                    let keys = self.halting_candidate_keys(alternative);
                    if keys.is_empty() {
                        continue;
                    }
                    let mut union = halt_keys.clone();
                    for key in keys {
                        insert(&mut union, key);
                    }
                    if let Some(found) = self.block_value_with_gate(carrier, union) {
                        return Some(found);
                    }
                }
                None
            }
            (None, None) => None,
        }
    }

    fn halting_candidate_keys(&self, node: &Tree) -> Vec<String> {
        let mut keys = Vec::new();
        for (stmt, _) in statements(node) {
            if let Some(send) = unconditional_send(stmt) {
                self.call_keys(send, &mut keys);
            }
        }
        keys
    }

    fn block_disjunction(&self, def: Def<'_>) -> Vec<Vec<String>> {
        let Some(body) = def.body else {
            return Vec::new();
        };
        if contains_return(body) {
            return Vec::new();
        }
        let Some(value) = returned_value(body) else {
            return Vec::new();
        };
        if value.kind != "or" {
            return Vec::new();
        }
        let Some(block_name) = block_param_name(def.args) else {
            return Vec::new();
        };
        let mut operands = Vec::new();
        for operand in flatten_disjunction(value) {
            if operand.kind != "send" {
                return Vec::new();
            }
            let mut keys = Vec::new();
            self.call_keys(operand, &mut keys);
            if keys.is_empty() {
                return Vec::new();
            }
            operands.push((keys, forwards_block(operand, Some(&block_name))));
        }
        if operands.len() < 2 {
            return Vec::new();
        }
        let (last, earlier) = operands.split_last().expect("two operands");
        if !earlier.iter().all(|(_, forwards)| *forwards) {
            return Vec::new();
        }
        earlier
            .iter()
            .map(|(keys, _)| keys.clone())
            .chain([last.0.clone()])
            .collect()
    }

    fn returns_ivar(&mut self, def: Def<'_>, class_name: &str, singleton: bool) -> Option<String> {
        let last = last_expression(def.body?)?;
        if last.kind != "ivar" {
            return None;
        }
        let name = sym(last.children.first())?;
        self.declared_ivars(class_name, singleton)
            .iter()
            .any(|(n, _)| *n == name)
            .then_some(name)
    }

    /// `slot_facts`: the `self_method` or `const_path` a nil-free read
    /// shows.
    fn slot_facts(&self, node: &Tree) -> Vec<Fact> {
        match node.kind {
            "csend" => node.node(0).map(|n| self.slot_facts(n)).unwrap_or_default(),
            "send" if arguments(node).is_empty() => {
                let Some(method) = sym(node.children.get(1)) else {
                    return Vec::new();
                };
                match node.node(0) {
                    None => vec![Fact::SelfMethod(method)],
                    Some(receiver) if receiver.kind == "self" => vec![Fact::SelfMethod(method)],
                    Some(receiver) if receiver.kind == "const" => {
                        match self.resolved_const_name(receiver) {
                            Some(base) => vec![Fact::ConstPath(format!("{base}.{method}"))],
                            None => Vec::new(),
                        }
                    }
                    _ => Vec::new(),
                }
            }
            _ => Vec::new(),
        }
    }

    fn truthy_facts(&self, node: &Tree) -> Vec<Fact> {
        match node.kind {
            "begin" => match node.children.last() {
                Some(Child::Node(last)) => self.truthy_facts(last),
                _ => Vec::new(),
            },
            "and" => nodes(node)
                .flat_map(|child| self.truthy_facts(child))
                .collect(),
            "csend" => node.node(0).map(|n| self.slot_facts(n)).unwrap_or_default(),
            "send" if arguments(node).is_empty() => self.slot_facts(node),
            _ => Vec::new(),
        }
    }

    /// The node of the file a `TypeEnv` copy stands for.
    fn original<'t>(&self, node: &'t Tree) -> &'t Tree
    where
        'i: 't,
    {
        node.loc
            .as_ref()
            .and_then(|loc| loc.expression)
            .and_then(|range| {
                self.originals
                    .get(&(node.kind, range.begin, range.end))
                    .copied()
            })
            .filter(|original| original.same_shape(node))
            .unwrap_or(node)
    }

    fn env_guard_facts(&self, if_node: &Tree, aborts_on_truthy: bool) -> Vec<Fact> {
        let Some(record) = self.typing.branch_envs_of(if_node) else {
            return Vec::new();
        };
        let surviving = if aborts_on_truthy {
            &record.falsy
        } else {
            &record.truthy
        };
        let mut facts = Vec::new();
        for call in &surviving.pure_calls {
            let (Some(before), Some(after)) =
                (record.entry.node(&call.node), surviving.node(&call.node))
            else {
                continue;
            };
            if self.nilable(before) && !self.nilable(after) {
                facts.extend(self.slot_facts(self.original(&call.node)));
            }
        }
        facts
    }

    /// `negative_presence_guard`.
    fn negative_presence_guard(&self, node: &Tree, terminal: bool) -> Option<(Vec<Fact>, Gate)> {
        if node.kind != "if" {
            return None;
        }
        let cond = node.node(0)?;
        let (abort, aborts_on_truthy) = match (node.node(1), node.node(2)) {
            (Some(clause), None) => (clause, true),
            (None, Some(clause)) => (clause, false),
            _ => return None,
        };
        if !clause_returns(abort, terminal) {
            return None;
        }
        let mut facts = self.env_guard_facts(node, aborts_on_truthy);
        let syntactic = if aborts_on_truthy {
            negation_operand(cond)
                .map(|inner| self.truthy_facts(inner))
                .unwrap_or_default()
        } else {
            self.truthy_facts(cond)
        };
        facts.extend(syntactic);
        let mut unique = Vec::new();
        for fact in facts {
            insert(&mut unique, fact);
        }
        if unique.is_empty() {
            return None;
        }
        Some((unique, halting_gate(abort)?))
    }

    fn guard_facts(&self, body: &Tree) -> Vec<(Fact, Gate)> {
        let mut out = Vec::new();
        for (stmt, terminal) in statements(body) {
            if let Some((facts, gate)) = self.negative_presence_guard(stmt, terminal) {
                out.extend(facts.into_iter().map(|fact| (fact, gate.clone())));
            }
        }
        out
    }

    fn conditional_returns(
        &mut self,
        def: Def<'_>,
        class_name: &str,
        singleton: bool,
    ) -> Vec<(String, Gate, TypeId)> {
        let Some(body) = def.body else {
            return Vec::new();
        };
        let mut result: Vec<(String, Gate, TypeId)> = Vec::new();
        for (fact, gate) in self.guard_facts(body) {
            let Fact::SelfMethod(method) = fact else {
                continue;
            };
            if result.iter().any(|(m, _, _)| *m == method) {
                continue;
            }
            if let Some(nonnil) = self.nonnil_return_of_self_method(&method, class_name, singleton)
            {
                result.push((method, gate, nonnil));
            }
        }
        result
    }

    fn const_writes(&mut self, body: &Tree, gate: &Gate, result: &mut Vec<(String, Gate, TypeId)>) {
        for (stmt, _) in statements(body) {
            let Some((path, rhs)) = self.const_attr_write(stmt) else {
                continue;
            };
            if result.iter().any(|(p, _, _)| *p == path) {
                continue;
            }
            if let Some(ty) = self.nonnil_value_type(rhs) {
                result.push((path, gate.clone(), ty));
            }
        }
    }

    fn conditional_const_returns(&mut self, def: Def<'_>) -> Vec<(String, Gate, TypeId)> {
        let Some(body) = def.body else {
            return Vec::new();
        };
        let mut result = Vec::new();
        if let Some(gate) = method_halt_gate(body) {
            self.const_writes(body, &gate, &mut result);
        }
        for (stmt, _) in statements(body) {
            if stmt.kind != "if" {
                continue;
            }
            let (Some(true_clause), Some(false_clause)) = (stmt.node(1), stmt.node(2)) else {
                continue;
            };
            if let Some(gate) = halting_gate(false_clause) {
                self.const_writes(true_clause, &gate, &mut result);
            }
            if let Some(gate) = halting_gate(true_clause) {
                self.const_writes(false_clause, &gate, &mut result);
            }
        }
        for (fact, gate) in self.guard_facts(body) {
            let Fact::ConstPath(path) = fact else {
                continue;
            };
            if result.iter().any(|(p, _, _)| *p == path) {
                continue;
            }
            let Some((const_name, attr)) = path.split_once('.') else {
                continue;
            };
            let (const_name, attr) = (const_name.to_string(), attr.to_string());
            if let Some(nonnil) = self.nonnil_return_of_self_method(&attr, &const_name, true) {
                result.push((path, gate, nonnil));
            }
        }
        result
    }

    fn const_establishments(&mut self, def: Def<'_>) -> Vec<(String, TypeId)> {
        let Some(body) = def.body else {
            return Vec::new();
        };
        if method_halt_gate(body).is_some() {
            return Vec::new();
        }
        let mut result = Vec::new();
        for (stmt, _) in statements(body) {
            let Some((path, rhs)) = self.const_attr_write(stmt) else {
                continue;
            };
            if has_key(&result, &path) {
                continue;
            }
            if let Some(ty) = self.nonnil_value_type(rhs) {
                result.push((path, ty));
            }
        }
        result
    }

    fn establishes_consts(&mut self, def: Def<'_>, singleton: bool) -> Vec<(String, TypeId)> {
        let name = def.name();
        if !name.ends_with('=') || name == "==" {
            return Vec::new();
        }
        let Some(param) = def
            .arg_nodes()
            .into_iter()
            .find(|arg| arg.kind == "arg")
            .and_then(|arg| sym(arg.children.first()))
        else {
            return Vec::new();
        };
        let Some(body) = def.body else {
            return Vec::new();
        };
        let own_attr = name[..name.len() - 1].to_string();
        let own_type = self.own_attribute_establishment_type(body, &param, &own_attr);
        let mut result = Vec::new();
        if !singleton {
            for node in preorder(body) {
                let Some((attr, rhs)) = self_attr_write(node) else {
                    continue;
                };
                let ty = match self.param_guarded_nonnil_type(rhs, &param) {
                    Some(ty) => Some(ty),
                    None => self.own_attr_guarded_nonnil_type(rhs, &own_attr, own_type),
                };
                if let Some(ty) = ty {
                    store(&mut result, attr, ty);
                }
            }
        }
        if let Some(own_type) = own_type {
            if !has_key(&result, &own_attr) {
                result.push((own_attr, own_type));
            }
        }
        result
    }

    fn own_attribute_establishment_type(
        &mut self,
        body: &Tree,
        param: &str,
        own_attr: &str,
    ) -> Option<TypeId> {
        let ivar = format!("@{own_attr}");
        let mut param_node: Option<&Tree> = None;
        for n in preorder(body) {
            if param_node.is_some() {
                break;
            }
            match n.kind {
                "super" => {
                    if param_lvar(n.node(0), param)
                        && matches!(n.children.first(), Some(Child::Node(_)))
                    {
                        param_node = n.node(0);
                    }
                }
                "ivasgn" => {
                    if sym(n.children.first()).as_deref() == Some(&ivar)
                        && param_lvar(n.node(1), param)
                    {
                        param_node = n.node(1);
                    }
                }
                "send" => {
                    if let Some((attr, rhs)) = self_attr_write(n) {
                        if attr == own_attr && param_lvar(Some(rhs), param) {
                            param_node = Some(rhs);
                        }
                    }
                }
                _ => {}
            }
        }
        let ty = self.type_of(param_node?)?;
        if self.used_as_untyped(ty) {
            return None;
        }
        Some(self.subtract_nil(ty))
    }

    fn param_guarded_nonnil_type(&mut self, rhs: &Tree, param: &str) -> Option<TypeId> {
        if !matches!(rhs.kind, "send" | "csend") {
            return None;
        }
        let recv = rhs.node(0)?;
        if !param_lvar(Some(recv), param) {
            return None;
        }
        if let Some(typed) = self.type_of(rhs) {
            if self.nil_free(typed) {
                return Some(typed);
            }
        }
        let recv_type = self.type_of(recv)?;
        let recv_type = self.subtract_nil(recv_type);
        let method = sym(rhs.children.get(1))?;
        let ret = self.resolve_method_return(recv_type, &method)?;
        self.nil_free(ret).then_some(ret)
    }

    fn own_attr_guarded_nonnil_type(
        &mut self,
        rhs: &Tree,
        own_attr: &str,
        own_type: Option<TypeId>,
    ) -> Option<TypeId> {
        let own_type = own_type?;
        if !matches!(rhs.kind, "send" | "csend") || !own_attr_read(rhs.node(0), own_attr) {
            return None;
        }
        let method = sym(rhs.children.get(1))?;
        let ret = self.resolve_method_return(own_type, &method)?;
        self.nil_free(ret).then_some(ret)
    }

    fn delegates_to_instance(&mut self, def: Def<'_>, class_name: &str, singleton: bool) -> bool {
        if !singleton {
            return false;
        }
        let attr = def.name();
        if !attr.ends_with('=') {
            return false;
        }
        let Some(body) = def.body else { return false };
        let target = format!("::{class_name}");
        let mut found = false;
        for n in preorder(body) {
            if n.kind != "send" || sym(n.children.get(1)).as_deref() != Some(&attr) {
                continue;
            }
            let Some(recv) = n.node(0) else { continue };
            if recv.kind != "send" || recv.node(0).is_some() {
                continue;
            }
            let Some(recv_type) = self.type_of(recv) else {
                continue;
            };
            let recv_type = self.subtract_nil(recv_type);
            let mut names = Vec::new();
            self.instance_type_names(recv_type, &mut names);
            if names.contains(&target) {
                found = true;
            }
        }
        found
    }

    fn disjunction_operands(&self, def: Def<'_>) -> Vec<Vec<Vec<String>>> {
        let Some(body) = def.body else {
            return Vec::new();
        };
        let mut chains = Vec::new();
        for (stmt, _) in statements(body) {
            if stmt.kind != "or" {
                continue;
            }
            let mut operands = Vec::new();
            let mut complete = true;
            for operand in flatten_disjunction(stmt) {
                let mut keys = Vec::new();
                if operand.kind == "send" {
                    self.call_keys(operand, &mut keys);
                }
                if keys.is_empty() {
                    complete = false;
                    break;
                }
                operands.push(keys);
            }
            if complete && operands.len() >= 2 {
                chains.push(operands);
            }
        }
        chains
    }

    // ---- RunsBlock

    fn runs_block_once(&self, def: Def<'_>) -> bool {
        if def.arg_nodes().iter().any(|param| param.kind == "blockarg") {
            return false;
        }
        self.yields(def.body) == Some(Some(1))
    }

    fn yields(&self, node: Option<&Tree>) -> Yields {
        let Some(node) = node else {
            return Some(Some(0));
        };
        if !counted(node) && self.type_of(node).is_some_and(|ty| self.is(ty, |k| k.bot)) {
            return NEVER;
        }
        match node.kind {
            "yield" => (!counted_children(&node.children)).then_some(Some(1)),
            "begin" | "kwbegin" | "ensure" => self.sequence(&node.children),
            "if" => {
                let branches: Vec<Option<&Tree>> =
                    node.children.iter().skip(1).map(child_node).collect();
                self.conditional(node.node(0), &branches)
            }
            "case" => {
                let branches = case_branches(node);
                self.conditional(node.node(0), &branches)
            }
            _ => (!counted(node)).then_some(Some(0)),
        }
    }

    fn sequence(&self, children: &[Child]) -> Yields {
        let mut sum = 0;
        for child in children {
            match self.yields(child_node(child)) {
                Some(Some(count)) => sum += count,
                other => return other,
            }
        }
        Some(Some(sum))
    }

    fn conditional(&self, predicate: Option<&Tree>, branches: &[Option<&Tree>]) -> Yields {
        if self.yields(predicate) != Some(Some(0)) {
            return None;
        }
        let mut counts: Vec<usize> = Vec::new();
        for &branch in branches {
            match self.yields(branch) {
                None => return None,
                Some(None) => {}
                Some(Some(count)) => insert(&mut counts, count),
            }
        }
        match counts[..] {
            [] => NEVER,
            [only] => Some(Some(only)),
            _ => None,
        }
    }

    // ---- AttrWriterInferrer

    fn attr_writer_entries(&mut self, root: &Tree) -> Vec<InferredEntry> {
        let mut class_names = Vec::new();
        opened_classes(root, &[], &mut class_names);
        let mut entries = Vec::new();
        for class_name in class_names {
            for singleton in [false, true] {
                for (method_name, ivar) in self.writer_ivars(&class_name, singleton) {
                    entries.push(InferredEntry {
                        class_name: class_name.clone(),
                        method_name,
                        singleton,
                        may_write_ivars: vec![ivar],
                        ..InferredEntry::default()
                    });
                }
            }
        }
        entries
    }

    fn writer_ivars(&mut self, class_name: &str, singleton: bool) -> Vec<(String, String)> {
        let Some(definition) = self.definition(class_name, singleton) else {
            return Vec::new();
        };
        let type_name = format!("::{class_name}");
        let mut writers: Vec<(String, String)> = Vec::new();
        for (method_name, method) in definition.methods() {
            if !method_name.ends_with('=') {
                continue;
            }
            for def in method.defs() {
                if def.implemented_in().map(|n| &**n) != Some(type_name.as_str()) {
                    continue;
                }
                if let Some(Some(ivar)) = def.attr_ivar() {
                    store(&mut writers, method_name.to_string(), ivar.to_string());
                }
            }
        }
        writers
    }
}

fn child_node(child: &Child) -> Option<&Tree> {
    match child {
        Child::Node(tree) => Some(tree),
        _ => None,
    }
}

/// `RunsBlock.case_branches`: each `when`'s body and the `else`, or one
/// unknown branch where a `when`'s conditions count.
fn case_branches(node: &Tree) -> Vec<Option<&Tree>> {
    let rest = node.children.get(1..).unwrap_or(&[]);
    let Some((otherwise, whens)) = rest.split_last() else {
        return Vec::new();
    };
    let whens: Vec<&Tree> = whens.iter().filter_map(child_node).collect();
    if whens.iter().any(|clause| {
        let conditions = &clause.children[..clause.children.len().saturating_sub(1)];
        counted_children(conditions)
    }) {
        return vec![None];
    }
    let mut branches: Vec<Option<&Tree>> = whens
        .iter()
        .map(|clause| clause.children.last().and_then(child_node))
        .collect();
    branches.push(child_node(otherwise));
    branches
}

#[derive(Clone, Debug, PartialEq)]
enum Fact {
    SelfMethod(String),
    ConstPath(String),
}

/// The text `rust/scripts/steep_postcondition_entries.rb` writes of an entry.
pub fn canon(steep: &crate::types::Steep, entry: &InferredEntry) -> String {
    let q = |text: &str| {
        format!(
            "\"{}\"",
            text.replace('\\', "\\\\")
                .replace('"', "\\\"")
                .replace('\n', "\\n")
        )
    };
    let ty = |t: TypeId| q(&crate::type_text::to_s(steep, t));
    let set = |items: Vec<String>| {
        let mut items = items;
        items.sort();
        format!("[{}]", items.join(","))
    };
    let hash = |pairs: Vec<(String, String)>| {
        let mut items: Vec<String> = pairs.into_iter().map(|(k, v)| format!("{k}:{v}")).collect();
        items.sort();
        format!("{{{}}}", items.join(","))
    };
    let names = |items: &[String]| set(items.iter().map(|i| q(i)).collect());
    let typed =
        |pairs: &[(String, TypeId)]| hash(pairs.iter().map(|(k, t)| (q(k), ty(*t))).collect());
    let gated = |pairs: &[(String, Gate, TypeId)]| {
        hash(
            pairs
                .iter()
                .map(|(k, gate, t)| {
                    let gate = match gate {
                        Gate::Ivar(ivar) => (q("gate_ivar"), q(ivar)),
                        Gate::Via(via) => (
                            q("gate_via"),
                            format!(
                                "[{}]",
                                via.iter().map(|v| q(v)).collect::<Vec<_>>().join(",")
                            ),
                        ),
                    };
                    (q(k), hash(vec![gate, (q("type"), ty(*t))]))
                })
                .collect(),
        )
    };
    let string = |s: &Option<String>| s.as_deref().map_or("-".to_string(), q);
    let fields: Vec<(&str, String)> = vec![
        ("ivars", typed(&entry.ivars)),
        ("self_type_string", string(&entry.self_type_string)),
        ("when_true_ivars", typed(&entry.when_true_ivars)),
        ("when_true_methods", typed(&entry.when_true_methods)),
        (
            "when_true_self_type_string",
            string(&entry.when_true_self_type_string),
        ),
        (
            "returns_establishes",
            format!(
                "[{}]",
                entry
                    .returns_establishes
                    .iter()
                    .map(|a| q(a))
                    .collect::<Vec<_>>()
                    .join(",")
            ),
        ),
        ("may_write_ivars", names(&entry.may_write_ivars)),
        ("self_call_deps", names(&entry.self_call_deps)),
        (
            "unconditional_call_deps",
            names(&entry.unconditional_call_deps),
        ),
        ("when_true_consts", typed(&entry.when_true_consts)),
        ("when_true_call_deps", names(&entry.when_true_call_deps)),
        (
            "disjunction_chains",
            format!(
                "[{}]",
                entry
                    .disjunction_chains
                    .iter()
                    .map(|chain| format!(
                        "[{}]",
                        chain
                            .iter()
                            .map(|keys| names(keys))
                            .collect::<Vec<_>>()
                            .join(",")
                    ))
                    .collect::<Vec<_>>()
                    .join(",")
            ),
        ),
        (
            "when_true_block_truthy",
            entry.when_true_block_truthy.to_string(),
        ),
        ("block_forward_deps", names(&entry.block_forward_deps)),
        (
            "block_disjunction",
            format!(
                "[{}]",
                entry
                    .block_disjunction
                    .iter()
                    .map(|keys| names(keys))
                    .collect::<Vec<_>>()
                    .join(",")
            ),
        ),
        (
            "block_call_establishments",
            format!(
                "[{}]",
                entry
                    .block_call_establishments
                    .iter()
                    .map(|e| hash(vec![
                        (q("keys"), names(&e.keys)),
                        (q("consts"), typed(&e.consts)),
                        (q("halt_keys"), names(&e.halt_keys)),
                    ]))
                    .collect::<Vec<_>>()
                    .join(",")
            ),
        ),
        (
            "param_call_deps",
            hash(
                entry
                    .param_call_deps
                    .iter()
                    .map(|(index, sets)| {
                        (
                            index.to_string(),
                            format!(
                                "[{}]",
                                sets.iter()
                                    .map(|keys| names(keys))
                                    .collect::<Vec<_>>()
                                    .join(",")
                            ),
                        )
                    })
                    .collect(),
            ),
        ),
        (
            "param_establishments",
            hash(
                entry
                    .param_establishments
                    .iter()
                    .map(|(index, attrs)| (index.to_string(), typed(attrs)))
                    .collect(),
            ),
        ),
        (
            "self_arg_calls",
            hash(
                entry
                    .self_arg_calls
                    .iter()
                    .map(|(key, indices)| {
                        (q(key), set(indices.iter().map(usize::to_string).collect()))
                    })
                    .collect(),
            ),
        ),
        ("returns_ivar", string(&entry.returns_ivar)),
        ("conditional_returns", gated(&entry.conditional_returns)),
        (
            "conditional_const_returns",
            gated(&entry.conditional_const_returns),
        ),
        ("establishes_consts", typed(&entry.establishes_consts)),
        ("const_establishments", typed(&entry.const_establishments)),
        (
            "delegates_to_instance",
            entry.delegates_to_instance.to_string(),
        ),
        ("runs_block", entry.runs_block.to_string()),
    ];
    let fields: Vec<String> = fields
        .into_iter()
        .map(|(name, value)| format!("{name}={value}"))
        .collect();
    format!(
        "E {} {} {} {}",
        q(&entry.class_name),
        q(&entry.method_name),
        entry.singleton,
        fields.join(" ")
    )
}

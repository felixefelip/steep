//! What the postconditions Runner reads of a file beside `Inferrer.infer`:
//! `MethodEntryInferrer`'s sequences of the calls and writes each method
//! makes, the methods the file defines and their positional parameters,
//! and the state `UnreachedDefinitions` gives each definition.

use std::collections::HashMap;

use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::annotation::Annotation;
use crate::construction::{CallKind, Typing};
use crate::types::Steep;

type Id = *const Tree;

/// `MethodEntryInferrer`'s events.
#[derive(Clone, Debug, PartialEq)]
pub enum Event {
    Call {
        class_name: String,
        method_name: String,
        same_self: bool,
        arg_keys: Vec<(usize, String)>,
    },
    ConstWrite {
        base: String,
        attr: String,
        nonnil: bool,
    },
    IvarWrite {
        name: String,
        ty: String,
        nonnil: bool,
    },
    Halt,
}

/// `MethodEntryInferrer::RunnerSequence`.
#[derive(Clone, Debug)]
pub struct Sequence {
    pub events: Vec<Event>,
    pub owner: Option<String>,
}

/// `UnreachedDefinitions`' state of a definition.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum State {
    Certain,
    Unknown,
    Dead,
}

impl State {
    pub fn as_str(self) -> &'static str {
        match self {
            State::Certain => "certain",
            State::Unknown => "unknown",
            State::Dead => "dead",
        }
    }

    fn combine(self, inner: State) -> State {
        if self == State::Dead || inner == State::Dead {
            State::Dead
        } else if self == State::Unknown || inner == State::Unknown {
            State::Unknown
        } else {
            State::Certain
        }
    }
}

/// What the Runner reads of one file.
#[derive(Default)]
pub struct FileFlows {
    pub definitions: Vec<(String, State)>,
    pub sequences: Vec<Sequence>,
    pub defined_method_keys: Vec<String>,
    pub method_param_names: Vec<(String, Vec<String>)>,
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

/// `TypedNodeUtils#lexical_const_name`.
fn lexical_const_name(node: Option<&Tree>) -> Option<String> {
    let node = node?;
    if node.kind != "const" {
        return None;
    }
    let name = sym(node.children.get(1))?;
    Some(match node.node(0) {
        Some(parent) => format!(
            "{}::{name}",
            lexical_const_name(Some(parent)).unwrap_or_default()
        ),
        None => name,
    })
}

pub struct Reader<'i> {
    pub typing: &'i Typing,
    pub steep: &'i Steep,
    pub annotations: &'i HashMap<Id, Vec<Annotation>>,
}

impl Reader<'_> {
    pub fn read(&self, root: &Tree) -> FileFlows {
        FileFlows {
            definitions: self.definitions(root),
            sequences: self.sequences(root),
            defined_method_keys: self.defined_method_keys(root),
            method_param_names: self.method_param_names(root),
        }
    }

    fn is(&self, ty: TypeId, kind: fn(&crate::types::Kinds) -> steep_types::Symbol) -> bool {
        self.steep.kind(ty) == kind(&self.steep.k)
    }

    fn atom(&self, ty: TypeId) -> &str {
        self.steep.types.text(self.steep.atom(ty))
    }

    // ---- MethodEntryInferrer

    fn defined_method_keys(&self, root: &Tree) -> Vec<String> {
        let mut keys = Vec::new();
        walk_defs(root, &[], &mut |class_path, method_name, _| {
            keys.push(format!("{class_path}#{method_name}"));
        });
        keys.extend(self.self_method_def_keys(root));
        keys
    }

    fn method_param_names(&self, root: &Tree) -> Vec<(String, Vec<String>)> {
        let mut result: Vec<(String, Vec<String>)> = Vec::new();
        walk_defs(root, &[], &mut |class_path, method_name, def_node| {
            let key = format!("{class_path}#{method_name}");
            let names = positional_param_names(def_node);
            match result.iter_mut().find(|(k, _)| *k == key) {
                Some(slot) => slot.1 = names,
                None => result.push((key, names)),
            }
        });
        result
    }

    fn self_method_def_keys(&self, root: &Tree) -> Vec<String> {
        self.annotations
            .get(&(root as Id))
            .into_iter()
            .flatten()
            .filter_map(|annotation| match annotation {
                Annotation::SelfMethod { ty, method } if self.is(*ty, |k| k.name_instance) => {
                    let name = self.atom(*ty);
                    Some(format!(
                        "{}#{method}",
                        name.strip_prefix("::").unwrap_or(name)
                    ))
                }
                _ => None,
            })
            .collect()
    }

    fn sequences(&self, root: &Tree) -> Vec<Sequence> {
        let mut result = Vec::new();
        each_method_def(root, &[], &mut |def_node, owner| {
            let events = self.body_events(def_node.node(2));
            if !events.is_empty() {
                result.push(Sequence { events, owner });
            }
        });
        let owners = self.self_method_def_keys(root);
        if !owners.is_empty() {
            let events = self.body_events(Some(root));
            if !events.is_empty() {
                for owner in owners {
                    result.push(Sequence {
                        events: events.clone(),
                        owner: Some(owner),
                    });
                }
            }
        }
        result
    }

    fn body_events(&self, body: Option<&Tree>) -> Vec<Event> {
        let Some(body) = body else { return Vec::new() };
        let statements: Vec<&Tree> = if body.kind == "begin" {
            nodes(body).collect()
        } else {
            vec![body]
        };
        let mut events = Vec::new();
        for stmt in statements {
            if let Some(write) = self.const_write_event(stmt) {
                self.record_calls(&mut events, last_node(stmt));
                events.push(write);
            } else if let Some(write) = self.ivar_write_event(stmt) {
                self.record_calls(&mut events, last_node(stmt));
                events.push(write);
            } else if halt_statement(stmt) {
                events.push(Event::Halt);
            } else {
                for target in call_targets(stmt) {
                    self.record_calls(&mut events, Some(target));
                }
            }
        }
        events
    }

    fn record_calls(&self, events: &mut Vec<Event>, node: Option<&Tree>) {
        let mut sends = Vec::new();
        each_call_send(node, &mut sends);
        for send in sends {
            if sym(send.children.get(1)).is_some_and(|name| name.ends_with('=')) {
                continue;
            }
            if let Some(event) = self.call_event(send) {
                events.push(event);
            }
        }
    }

    /// `TypedNodeUtils#resolved_const_name`.
    fn resolved_const_name(&self, node: &Tree) -> Option<String> {
        if let Some(ty) = self.typing.type_of(node) {
            if self.is(ty, |k| k.singleton) {
                let name = self.atom(ty);
                return Some(name.strip_prefix("::").unwrap_or(name).to_string());
            }
        }
        lexical_const_name(Some(node))
            .map(|name| name.strip_prefix("::").map(str::to_string).unwrap_or(name))
    }

    fn const_write_event(&self, stmt: &Tree) -> Option<Event> {
        if stmt.kind != "send" {
            return None;
        }
        let method = sym(stmt.children.get(1))?;
        if !method.ends_with('=') || method == "==" {
            return None;
        }
        let receiver = stmt.node(0)?;
        if receiver.kind != "const" {
            return None;
        }
        let base = self.resolved_const_name(receiver)?;
        let rhs = match stmt.children.get(2..).and_then(<[Child]>::last) {
            Some(Child::Node(rhs)) => rhs,
            _ => return None,
        };
        Some(Event::ConstWrite {
            base,
            attr: method[..method.len() - 1].to_string(),
            nonnil: self.nonnil_rhs(rhs),
        })
    }

    fn ivar_write_event(&self, stmt: &Tree) -> Option<Event> {
        if stmt.kind != "ivasgn" {
            return None;
        }
        let name = sym(stmt.children.first())?;
        let rhs = stmt.node(1)?;
        let ty = self.typing.type_of(rhs)?;
        Some(Event::IvarWrite {
            name,
            ty: crate::type_text::to_s(self.steep, ty),
            nonnil: self.nonnil_rhs(rhs),
        })
    }

    fn call_event(&self, send: &Tree) -> Option<Event> {
        let call = self.typing.call_of(send)?;
        if call.kind != CallKind::Typed {
            return None;
        }
        let decl = call.decl_names.first()?;
        let at = decl.rfind(['#', '.'])?;
        let class_name = decl[..at]
            .strip_prefix("::")
            .unwrap_or(&decl[..at])
            .to_string();
        let receiver = send.node(0);
        Some(Event::Call {
            class_name,
            method_name: sym(send.children.get(1))?,
            same_self: receiver.is_none_or(|r| r.kind == "self"),
            arg_keys: literal_arg_keys(send),
        })
    }

    fn used_as_untyped(&self, ty: TypeId) -> bool {
        let any = |t: TypeId| self.is(t, |k| k.any);
        any(ty) || (self.is(ty, |k| k.union) && self.steep.kids(ty).iter().any(|&t| any(t)))
    }

    /// `nonnil_rhs?`.
    fn nonnil_rhs(&self, rhs: &Tree) -> bool {
        let Some(ty) = self.typing.type_of(rhs) else {
            return false;
        };
        if self.used_as_untyped(ty) || self.is(ty, |k| k.nil) {
            return false;
        }
        if self.is(ty, |k| k.union) {
            return !self
                .steep
                .kids(ty)
                .iter()
                .any(|&t| self.is(t, |k| k.nil) || self.used_as_untyped(t));
        }
        true
    }

    // ---- UnreachedDefinitions

    fn definitions(&self, root: &Tree) -> Vec<(String, State)> {
        let dead = self.typing.dead_nodes();
        let mut states: HashMap<Id, State> = HashMap::new();
        self.mark(Some(root), State::Certain, &dead, &mut states);
        let mut out = Vec::new();
        crate::collector::each_definition(root, self.annotations, &mut |key, node| {
            out.push((key, states.get(&node).copied().unwrap_or(State::Certain)));
        });
        out
    }

    fn mark(
        &self,
        node: Option<&Tree>,
        state: State,
        dead: &[Id],
        states: &mut HashMap<Id, State>,
    ) {
        let Some(node) = node else { return };
        if matches!(node.kind, "def" | "defs") {
            let state = if crate::op_assignments::is_dead(dead, node) {
                State::Dead
            } else {
                state
            };
            states.insert(node as Id, state);
            return;
        }
        match self.branches(node, dead) {
            Some(branches) => {
                for (child, branch) in branches {
                    self.mark(child, state.combine(branch), dead, states);
                }
            }
            None => {
                for child in nodes(node) {
                    self.mark(Some(child), state, dead, states);
                }
            }
        }
    }

    fn flow_dead(dead: &[Id], node: Option<&Tree>) -> bool {
        node.is_some_and(|node| crate::op_assignments::is_dead(dead, node))
    }

    /// `Specializations::Evals::Flow#branches`.
    fn branches<'t>(&self, node: &'t Tree, dead: &[Id]) -> Option<Vec<(Option<&'t Tree>, State)>> {
        let child = |index: usize| node.node(index);
        Some(match node.kind {
            "if" => {
                let (predicate, then_clause, else_clause) = (child(0), child(1), child(2));
                let taken = self.decide(predicate, then_clause, else_clause, dead);
                let state_for = |branch: bool, clause: Option<&Tree>| {
                    if Self::flow_dead(dead, clause) {
                        State::Dead
                    } else {
                        match taken {
                            None => State::Unknown,
                            Some(taken) if taken == branch => State::Certain,
                            Some(_) => State::Dead,
                        }
                    }
                };
                vec![
                    (predicate, State::Certain),
                    (then_clause, state_for(true, then_clause)),
                    (else_clause, state_for(false, else_clause)),
                ]
            }
            "or_asgn" => {
                let arm = match self.typing.arm_of(node) {
                    Some(crate::contents::Arm::Then) => State::Certain,
                    Some(crate::contents::Arm::Else) => State::Dead,
                    None => State::Unknown,
                };
                vec![(child(0), State::Certain), (child(1), arm)]
            }
            "case" => {
                let rest = node.children.get(1..).unwrap_or(&[]);
                let (else_clause, whens) = rest.split_last()?;
                let whens: Vec<&Tree> = whens.iter().filter_map(child_node).collect();
                let mut bodies: Vec<Option<&Tree>> = whens
                    .iter()
                    .map(|clause| clause.children.last().and_then(child_node))
                    .collect();
                bodies.push(child_node(else_clause));
                let live = bodies
                    .iter()
                    .filter(|body| body.is_some() && !Self::flow_dead(dead, **body))
                    .count();
                let mut entries = vec![(child(0), State::Certain)];
                for clause in &whens {
                    let conditions = &clause.children[..clause.children.len().saturating_sub(1)];
                    entries.extend(conditions.iter().map(|c| (child_node(c), State::Certain)));
                }
                for body in bodies.into_iter().flatten() {
                    let state = if Self::flow_dead(dead, Some(body)) {
                        State::Dead
                    } else if live == 1 {
                        State::Certain
                    } else {
                        State::Unknown
                    };
                    entries.push((Some(body), state));
                }
                entries
            }
            "case_match" => deferred_children(node, 1),
            "and" | "or" | "while" | "until" | "while_post" | "until_post" => {
                vec![(child(0), State::Certain), (child(1), State::Unknown)]
            }
            "for" => vec![(child(1), State::Certain), (child(2), State::Unknown)],
            "rescue" | "ensure" => deferred_children(node, 1),
            _ => return None,
        })
    }

    /// `Flow#decide`: the branch an `if` takes, `true` for `then`.
    fn decide(
        &self,
        predicate: Option<&Tree>,
        then_clause: Option<&Tree>,
        else_clause: Option<&Tree>,
        dead: &[Id],
    ) -> Option<bool> {
        if Self::flow_dead(dead, else_clause) {
            return Some(true);
        }
        if Self::flow_dead(dead, then_clause) {
            return Some(false);
        }
        let ty = self.typing.type_of(predicate?)?;
        if self.is(ty, |k| k.literal) {
            return Some(self.atom(ty) != "b:false");
        }
        if self.is(ty, |k| k.nil) {
            return Some(false);
        }
        None
    }
}

fn child_node(child: &Child) -> Option<&Tree> {
    match child {
        Child::Node(tree) => Some(tree),
        _ => None,
    }
}

fn deferred_children(node: &Tree, first: usize) -> Vec<(Option<&Tree>, State)> {
    node.children
        .iter()
        .enumerate()
        .map(|(index, child)| {
            let state = if index < first {
                State::Certain
            } else {
                State::Unknown
            };
            (child_node(child), state)
        })
        .collect()
}

fn last_node(node: &Tree) -> Option<&Tree> {
    node.children.last().and_then(child_node)
}

/// `halt_statement?`: an `if` whose one clause is a `return`.
fn halt_statement(stmt: &Tree) -> bool {
    if stmt.kind != "if" {
        return false;
    }
    match (stmt.node(1), stmt.node(2)) {
        (Some(clause), None) | (None, Some(clause)) => clause.kind == "return",
        _ => false,
    }
}

fn call_targets(stmt: &Tree) -> Vec<&Tree> {
    match stmt.kind {
        "if" => [stmt.node(1), stmt.node(2)].into_iter().flatten().collect(),
        "case" => {
            let rest = stmt.children.get(1..).unwrap_or(&[]);
            let Some((else_clause, whens)) = rest.split_last() else {
                return Vec::new();
            };
            let mut bodies: Vec<&Tree> = whens
                .iter()
                .filter_map(child_node)
                .filter_map(|clause| clause.children.last().and_then(child_node))
                .collect();
            bodies.extend(child_node(else_clause));
            bodies
        }
        _ => vec![stmt],
    }
}

/// `each_call_send`: the sends under `node`, each after its receiver's and
/// arguments', outside nested definitions.
fn each_call_send<'t>(node: Option<&'t Tree>, out: &mut Vec<&'t Tree>) {
    let Some(node) = node else { return };
    if matches!(node.kind, "def" | "defs" | "class" | "module" | "sclass") {
        return;
    }
    if node.kind == "send" {
        each_call_send(node.node(0), out);
        for argument in node.children.iter().skip(2) {
            each_call_send(child_node(argument), out);
        }
        out.push(node);
    } else {
        for child in nodes(node) {
            each_call_send(Some(child), out);
        }
    }
}

fn literal_arg_keys(send: &Tree) -> Vec<(usize, String)> {
    let mut keys = Vec::new();
    for (index, argument) in send.children.iter().skip(2).enumerate() {
        if let Child::Node(argument) = argument {
            if matches!(
                argument.kind,
                "splat" | "forwarded_args" | "forwarded_restarg" | "forwarded_kwrestarg"
            ) {
                break;
            }
            if let Some(key) = crate::postcondition_calls::literal_key(argument) {
                keys.push((index, key));
            }
        }
    }
    keys
}

fn positional_param_names(def_node: &Tree) -> Vec<String> {
    let args = def_node.node(if def_node.kind == "defs" { 2 } else { 1 });
    let Some(args) = args else { return Vec::new() };
    let mut names = Vec::new();
    for param in &args.children {
        match param {
            Child::Node(param) if matches!(param.kind, "arg" | "optarg") => {
                names.extend(sym(param.children.first()));
            }
            _ => break,
        }
    }
    names
}

/// `MethodEntryInferrer#each_method_def`: each `def`, with its
/// `Class#method` owner where it has a class.
fn each_method_def<'t>(
    node: &'t Tree,
    nesting: &[String],
    found: &mut dyn FnMut(&'t Tree, Option<String>),
) {
    match node.kind {
        "class" | "module" => {
            let mut inner = nesting.to_vec();
            inner.extend(lexical_const_name(node.node(0)));
            let body = node.node(if node.kind == "class" { 2 } else { 1 });
            if let Some(body) = body {
                each_method_def(body, &inner, found);
            }
        }
        "def" => {
            let owner = (!nesting.is_empty())
                .then(|| {
                    sym(node.children.first()).map(|name| format!("{}#{name}", nesting.join("::")))
                })
                .flatten();
            found(node, owner);
        }
        "sclass" => {
            if let Some(body) = node.node(1) {
                each_method_def(body, nesting, found);
            }
        }
        _ => {
            for child in nodes(node) {
                each_method_def(child, nesting, found);
            }
        }
    }
}

/// `MethodEntryInferrer#walk_defs`.
fn walk_defs<'t>(node: &'t Tree, nesting: &[String], found: &mut dyn FnMut(&str, &str, &'t Tree)) {
    match node.kind {
        "class" | "module" => {
            let mut inner = nesting.to_vec();
            inner.extend(lexical_const_name(node.node(0)));
            let body = node.node(if node.kind == "class" { 2 } else { 1 });
            if let Some(body) = body {
                walk_defs(body, &inner, found);
            }
        }
        "def" | "defs" => {
            let index = if node.kind == "defs" { 1 } else { 0 };
            if let (false, Some(name)) = (nesting.is_empty(), sym(node.children.get(index))) {
                found(&nesting.join("::"), &name, node);
            }
        }
        "sclass" => {
            if let Some(body) = node.node(1) {
                walk_defs(body, nesting, found);
            }
        }
        _ => {
            for child in nodes(node) {
                walk_defs(child, nesting, found);
            }
        }
    }
}

/// The lines `rust/scripts/steep_postcondition_entries.rb` writes of a file
/// beside its entries: `D` before them, `Q`, `K` and `P` after.
pub fn canon(flows: &FileFlows) -> (Vec<String>, Vec<String>) {
    let q = |text: &str| {
        format!(
            "\"{}\"",
            text.replace('\\', "\\\\")
                .replace('"', "\\\"")
                .replace('\n', "\\n")
        )
    };
    let before = flows
        .definitions
        .iter()
        .map(|(key, state)| format!("D {} {}", q(key), state.as_str()))
        .collect();
    let mut after = Vec::new();
    for sequence in &flows.sequences {
        let events: Vec<String> = sequence
            .events
            .iter()
            .map(|event| match event {
                Event::Call {
                    class_name,
                    method_name,
                    same_self,
                    arg_keys,
                } => {
                    let keys: Vec<String> = arg_keys
                        .iter()
                        .map(|(index, key)| format!("{index}:{}", q(key)))
                        .collect();
                    format!(
                        "call({},{},{same_self},[{}])",
                        q(class_name),
                        q(method_name),
                        keys.join(",")
                    )
                }
                Event::ConstWrite { base, attr, nonnil } => {
                    format!("cw({},{},{nonnil})", q(base), q(attr))
                }
                Event::IvarWrite { name, ty, nonnil } => {
                    format!("iw({},{},{nonnil})", q(name), q(ty))
                }
                Event::Halt => "halt".to_string(),
            })
            .collect();
        let owner = sequence.owner.as_deref().map_or("-".to_string(), q);
        after.push(format!("Q {owner} {}", events.join(" ")));
    }
    after.extend(
        flows
            .defined_method_keys
            .iter()
            .map(|key| format!("K {}", q(key))),
    );
    after.extend(flows.method_param_names.iter().map(|(key, names)| {
        let names: Vec<String> = names.iter().map(|n| q(n)).collect();
        format!("P {} [{}]", q(key), names.join(","))
    }));
    (before, after)
}

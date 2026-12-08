//! `Specializations::Evals`' walk of a body for what it does that writes
//! code: a string eval, a `const_set`, an `include`, a `define_method`, or a
//! call to a method that does one of them. The walk follows the body's
//! control flow as the check of it decided it (`Flow`), so a write in a
//! branch the call site kills is not reached and one in a branch it leaves
//! open is not certain.

use std::collections::BTreeSet;

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};

use crate::construction::{CallKind, Construction, Id};
use crate::flow::State;

/// Bodies the call does not run: a lambda it returns, a block it stores, a
/// method it defines.
const DEFERRED: &[&str] = &["def", "defs", "sclass", "block", "numblock"];

const SUPERS: &[&str] = &["super", "zsuper"];
const CALLS: &[&str] = &["send", "super", "zsuper"];

/// `ITERATIONS`: the names of `IterationIntrinsics::ENTRIES`.
const ITERATIONS: &[&str] = &[
    "each",
    "map",
    "collect",
    "map!",
    "collect!",
    "any?",
    "filter_map",
    "flat_map",
    "scan",
];

const FORWARDED_ARGUMENTS: &[&str] = &["block_pass", "splat"];

/// What one write is.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Kind {
    Eval,
    ConstSet,
    Include,
    Define,
    /// A call to a method that writes code, by its key.
    Frame(String),
}

/// `Effect`: one thing a body does that writes code, and whether the call
/// site's arguments decide that it runs.
pub(crate) struct Effect<'t> {
    pub kind: Kind,
    pub node: &'t Tree,
    pub certain: bool,
}

/// `Walk`: the writers known, the method walked, and whether the walk is for
/// `define_method` too.
pub(crate) struct Walk<'w> {
    pub writers: &'w BTreeSet<String>,
    pub method_name: String,
    pub defines: bool,
}

/// `Evals.writers`: the methods of `definitions` that write code, directly
/// or through one another.
pub(crate) fn writers(definitions: &[(String, &Tree)], defines: bool) -> BTreeSet<String> {
    let mut writers = BTreeSet::new();
    loop {
        let grown: Vec<String> = definitions
            .iter()
            .filter(|(key, def_node)| {
                !writers.contains(key) && writes_code(def_node, &writers, defines)
            })
            .map(|(key, _)| key.clone())
            .collect();
        if grown.is_empty() {
            return writers;
        }
        writers.extend(grown);
    }
}

/// `Evals.writes_code?`: whether the method writes code, read off its tree
/// alone.
pub(crate) fn writes_code(def_node: &Tree, writers: &BTreeSet<String>, defines: bool) -> bool {
    let walk = Walk {
        writers,
        method_name: method_name(def_node).unwrap_or_default(),
        defines,
    };
    let mut found = false;
    untyped_effects(
        crate::accumulators::body_of(def_node),
        true,
        &walk,
        &mut |_| {
            found = true;
        },
    );
    found
}

/// `Evals.method_name`.
pub(crate) fn method_name(def_node: &Tree) -> Option<String> {
    let at = if def_node.kind == "defs" { 1 } else { 0 };
    crate::construction::sym(def_node.children.get(at))
}

/// `Evals.on_self?`.
pub(crate) fn on_self(node: &Tree) -> bool {
    if SUPERS.contains(&node.kind) {
        return true;
    }
    node.node(0).is_none_or(|receiver| receiver.kind == "self")
}

/// `DefinedMethods.define_call?`: a `define_method` with its block written
/// there or handed on with `&`.
pub(crate) fn define_call(node: &Tree) -> bool {
    let block = node.kind == "block";
    let send = if block { node.node(0) } else { Some(node) };
    let Some(send) = send else { return false };
    if send.kind != "send" || name_of(send).as_deref() != Some("define_method") {
        return false;
    }
    block || matches!(send.children.last(), Some(Child::Node(last)) if last.kind == "block_pass")
}

fn name_of(send: &Tree) -> Option<String> {
    crate::construction::sym(send.children.get(1))
}

fn arguments(send: &Tree) -> Vec<&Tree> {
    send.children
        .iter()
        .skip(2)
        .filter_map(|child| match child {
            Child::Node(node) => Some(node),
            _ => None,
        })
        .collect()
}

fn children(node: &Tree) -> impl Iterator<Item = &Tree> {
    node.children.iter().filter_map(|child| match child {
        Child::Node(node) => Some(node),
        _ => None,
    })
}

/// `jumps?`: a pass that may stop early does not reach every statement
/// after the jump.
fn jumps(node: &Tree) -> bool {
    matches!(node.kind, "break" | "next" | "return")
        || (!DEFERRED.contains(&node.kind) && children(node).any(jumps))
}

/// `WRITES` and `written_kind` for a walk without a typing, which takes any
/// receiver on the syntax alone.
fn written_kind_syntax(node: &Tree, receiver_named: bool) -> Option<Kind> {
    if node.kind != "send" {
        return None;
    }
    let kind = match name_of(node)?.as_str() {
        "class_eval" | "module_eval" => Kind::Eval,
        "const_set" => Kind::ConstSet,
        "include" => Kind::Include,
        _ => return None,
    };
    if !receiver_named {
        return None;
    }
    let arguments = arguments(node);
    let accepted = match kind {
        Kind::Eval => arguments
            .first()
            .is_some_and(|argument| !FORWARDED_ARGUMENTS.contains(&argument.kind)),
        Kind::ConstSet => arguments.len() == 2,
        Kind::Include => {
            !arguments.is_empty()
                && arguments
                    .iter()
                    .all(|argument| !FORWARDED_ARGUMENTS.contains(&argument.kind))
        }
        _ => false,
    };
    accepted.then_some(kind)
}

/// `named_writers(...).first`: any writer of the method's name.
fn named_writer(send: &Tree, walk: &Walk) -> Option<String> {
    let name = if SUPERS.contains(&send.kind) {
        walk.method_name.clone()
    } else {
        name_of(send)?
    };
    let instance = format!("#{name}");
    let singleton = format!(".{name}");
    walk.writers
        .iter()
        .find(|key| key.ends_with(&instance) || key.ends_with(&singleton))
        .cloned()
}

fn untyped_write_at(node: &Tree, walk: &Walk) -> Option<Kind> {
    if walk.defines && define_call(node) {
        return Some(Kind::Define);
    }
    if let Some(kind) = written_kind_syntax(node, true) {
        return Some(kind);
    }
    let send = if node.kind == "block" {
        node.node(0)?
    } else {
        node
    };
    if walk.writers.is_empty() || !CALLS.contains(&send.kind) {
        return None;
    }
    named_writer(send, walk).map(Kind::Frame)
}

/// `each_effect` with no flow and no typing.
fn untyped_effects<'t>(
    node: Option<&'t Tree>,
    certain: bool,
    walk: &Walk,
    yield_effect: &mut dyn FnMut(Effect<'t>),
) {
    let Some(node) = node else { return };
    if walk.defines && node.kind == "block" {
        if let Some(kind) = untyped_write_at(node, walk) {
            if let Some(send) = node.node(0) {
                for child in children(send) {
                    untyped_effects(Some(child), certain, walk, yield_effect);
                }
            }
            yield_effect(Effect {
                kind,
                node,
                certain,
            });
            return;
        }
    }
    if let Some(body) = node.node(2).filter(|_| node.kind == "block") {
        let send = node.node(0);
        let iterates = send
            .and_then(name_of)
            .is_some_and(|name| ITERATIONS.contains(&name.as_str()));
        if iterates {
            untyped_effects(send, certain, walk, yield_effect);
            untyped_effects(Some(body), certain && !jumps(body), walk, yield_effect);
            return;
        }
    }
    if DEFERRED.contains(&node.kind) {
        return;
    }
    if let Some(kind) = untyped_write_at(node, walk) {
        for child in children(node) {
            untyped_effects(Some(child), certain, walk, yield_effect);
        }
        yield_effect(Effect {
            kind,
            node,
            certain,
        });
        return;
    }
    for child in children(node) {
        untyped_effects(Some(child), certain, walk, yield_effect);
    }
}

impl Construction<'_, '_> {
    /// `Evals.effects`: every write of `def_node`'s body, in source order,
    /// each with the flow's verdict, resolved by `resolve` in the typing
    /// that typed it (a pass of an unrolled loop has its own).
    pub(crate) fn effects<R>(
        &mut self,
        def_node: &Tree,
        writers: &BTreeSet<String>,
        defines: bool,
        resolve: &mut dyn FnMut(&mut Self, &Effect) -> Res<R>,
    ) -> Res<Vec<R>> {
        let walk = Walk {
            writers,
            method_name: method_name(def_node).unwrap_or_default(),
            defines,
        };
        let mut out = Vec::new();
        let dead = self.typing.borrow().dead_nodes();
        self.each_effect(
            crate::accumulators::body_of(def_node),
            &dead,
            true,
            &walk,
            resolve,
            &mut out,
        )?;
        Ok(out)
    }

    fn each_effect<R>(
        &mut self,
        node: Option<&Tree>,
        dead: &[Id],
        certain: bool,
        walk: &Walk,
        resolve: &mut dyn FnMut(&mut Self, &Effect) -> Res<R>,
        out: &mut Vec<R>,
    ) -> Res<()> {
        let Some(node) = node else { return Ok(()) };
        if walk.defines && node.kind == "block" {
            if let Some(kind) = self.write_at(node, walk)? {
                if let Some(send) = node.node(0) {
                    for child in children(send) {
                        self.each_effect(Some(child), dead, certain, walk, resolve, out)?;
                    }
                }
                out.push(resolve(
                    self,
                    &Effect {
                        kind,
                        node,
                        certain,
                    },
                )?);
                return Ok(());
            }
        }
        if self.iterated(node, dead, certain, walk, resolve, out)? || DEFERRED.contains(&node.kind)
        {
            return Ok(());
        }
        if let Some(kind) = self.write_at(node, walk)? {
            for child in children(node) {
                self.each_effect(Some(child), dead, certain, walk, resolve, out)?;
            }
            out.push(resolve(
                self,
                &Effect {
                    kind,
                    node,
                    certain,
                },
            )?);
            return Ok(());
        }
        let branches = {
            let typing = self.typing.borrow();
            crate::flow::branches(&typing, &self.builder.factory.steep, node, dead)
        };
        match branches {
            Some(branches) => {
                for (child, state) in branches {
                    if state == State::Dead {
                        continue;
                    }
                    let certain = certain && state == State::Certain;
                    self.each_effect(child, dead, certain, walk, resolve, out)?;
                }
            }
            None => {
                for child in children(node) {
                    self.each_effect(Some(child), dead, certain, walk, resolve, out)?;
                }
            }
        }
        Ok(())
    }

    /// `iterated`: a block of an iteration the checker knows runs in place,
    /// each pass read under the typing it was checked in.
    fn iterated<R>(
        &mut self,
        node: &Tree,
        dead: &[Id],
        certain: bool,
        walk: &Walk,
        resolve: &mut dyn FnMut(&mut Self, &Effect) -> Res<R>,
        out: &mut Vec<R>,
    ) -> Res<bool> {
        if node.kind != "block" {
            return Ok(false);
        }
        let Some(body) = node.node(2) else {
            return Ok(false);
        };
        let Some(passes) = self.typing.borrow_mut().take_passes_of(node) else {
            return Ok(false);
        };
        if let Err(error) = self.each_effect(node.node(0), dead, certain, walk, resolve, out) {
            self.typing.borrow_mut().restore_passes_of(node, passes);
            return Err(error);
        }
        let certain = certain && !jumps(body);
        let mut back = Vec::with_capacity(passes.len());
        let mut failed = None;
        for layer in passes {
            if failed.is_some() {
                back.push(layer);
                continue;
            }
            self.typing.borrow_mut().enter_layer(layer);
            let pass_dead = self.typing.borrow().dead_nodes();
            if let Err(error) =
                self.each_effect(Some(body), &pass_dead, certain, walk, resolve, out)
            {
                failed = Some(error);
            }
            back.push(self.typing.borrow_mut().take_child());
        }
        self.typing.borrow_mut().restore_passes_of(node, back);
        match failed {
            Some(error) => Err(error),
            None => Ok(true),
        }
    }

    /// `write_at`.
    fn write_at(&mut self, node: &Tree, walk: &Walk) -> Res<Option<Kind>> {
        if node.kind == "zsuper" && !walk.writers.is_empty() {
            return Err(format!(
                "{} `Typing#explicit_super_of` in a writer's walk",
                crate::construction::UNSUPPORTED
            ));
        }
        if walk.defines && define_call(node) {
            return Ok(Some(Kind::Define));
        }
        if let Some(kind) = written_kind_syntax(node, self.accepted_receiver(node)) {
            return Ok(Some(kind));
        }
        Ok(self.called_writer(node, walk)?.map(Kind::Frame))
    }

    /// `accepted_receiver?`: `self`, or a receiver whose type names a class.
    fn accepted_receiver(&self, node: &Tree) -> bool {
        if node.kind != "send" {
            return false;
        }
        on_self(node) || self.eval_target(node).is_some()
    }

    /// `Evals.eval_target`: the class a call's receiver names exactly.
    pub(crate) fn eval_target(&self, node: &Tree) -> Option<String> {
        let receiver = node.node(0).filter(|r| r.kind != "self")?;
        let ty = self.typing.borrow().type_of(receiver)?;
        let steep = &self.builder.factory.steep;
        (steep.kind(ty) == steep.k.singleton).then(|| steep.types.text(steep.atom(ty)).to_string())
    }

    /// `called_writer`: the writer a call runs, keyed by its declaration.
    fn called_writer(&mut self, node: &Tree, walk: &Walk) -> Res<Option<String>> {
        let send = if node.kind == "block" {
            match node.node(0) {
                Some(send) => send,
                None => return Ok(None),
            }
        } else {
            node
        };
        if walk.writers.is_empty() || !CALLS.contains(&send.kind) {
            return Ok(None);
        }
        let key = if send.kind == "send" {
            self.resolved_send_key(node, send)?
        } else {
            self.super_key(node)
        };
        Ok(key.filter(|key| walk.writers.contains(key)))
    }

    /// `resolved_send_key`: `Overrides#defining_key` under the `self` facts
    /// the call recorded.
    fn resolved_send_key(&mut self, node: &Tree, send: &Tree) -> Res<Option<String>> {
        let (call, facts) = {
            let typing = self.typing.borrow();
            let call = typing
                .call_of(node)
                .or_else(|| typing.call_of(send))
                .cloned();
            let facts = typing
                .facts_of(node)
                .or_else(|| typing.facts_of(send))
                .cloned();
            (call, facts)
        };
        let Some(call) = call else { return Ok(None) };
        if !matches!(call.kind, CallKind::Typed | CallKind::Error) {
            return Ok(None);
        }
        let (exact_self, self_type) = match &facts {
            Some(facts) => (facts.exact_self, facts.self_type),
            None => return Ok(None),
        };
        self.defining_key(
            exact_self,
            self_type,
            send.node(0),
            call.receiver_type,
            &call.decl_names,
        )
    }

    /// `super_key`: a `super` runs the one body its declaration names.
    fn super_key(&self, node: &Tree) -> Option<String> {
        let typing = self.typing.borrow();
        let call = typing.call_of(node)?;
        (call.kind == CallKind::Typed)
            .then(|| crate::overrides::specialization_key(&call.decl_names))
            .flatten()
    }
}

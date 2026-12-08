//! `IterationIntrinsics`: a block call over a collection the checker knows,
//! checked once per element (`record_iterations`, `iterated_value`).

use std::rc::Rc;

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::blocks::{BlockCall, BlockParamKind, BlockParams};
use crate::construction::{Construction, Context};
use crate::local_assignments::SCOPES;

/// `LiteralIntrinsics::MAX_COLLECTION_SIZE`.
const MAX_COLLECTION_SIZE: usize = 64;

/// `Accumulators::JUMPS`.
const JUMPS: &[&str] = &["break", "next", "redo", "retry", "return"];

#[derive(Clone, Copy, PartialEq, Eq)]
enum Collect {
    Each,
    Map,
    FilterMap,
    Any,
    FlatMap,
}

/// `IterationIntrinsics::SYMBOL_TO_PROC`.
pub(crate) const SYMBOL_TO_PROC: &str = "::Symbol#to_proc";

/// `IterationIntrinsics::Entry`.
#[derive(Clone, Copy)]
pub(crate) struct Intrinsic {
    collect: Collect,
    writes_elements: bool,
    over_matches: bool,
}

impl Intrinsic {
    /// `Entry#writes_elements`.
    pub(crate) fn writes_elements(&self) -> bool {
        self.writes_elements
    }
}

/// `IterationIntrinsics::ENTRIES`, for a key the registry leaves open.
pub(crate) fn intrinsic(key: &str) -> Option<Intrinsic> {
    let (collect, writes_elements, over_matches) = match key {
        "::Array#each" => (Collect::Each, false, false),
        "::Array#map" | "::Array#collect" => (Collect::Map, false, false),
        "::Array#map!" | "::Array#collect!" => (Collect::Map, true, false),
        "::Array#any?" => (Collect::Any, false, false),
        "::Enumerable#filter_map" => (Collect::FilterMap, false, false),
        "::Enumerable#flat_map" => (Collect::FlatMap, false, false),
        "::String#scan" => (Collect::Each, false, true),
        _ => return None,
    };
    Some(Intrinsic {
        collect,
        writes_elements,
        over_matches,
    })
}

/// A pass's env: the block's, its parameters bound to the element and the
/// globals the pass sets over the ones before it.
fn entered_pass(
    env: &crate::type_env::TypeEnv,
    bindings: &[(String, TypeId)],
    globals: Vec<(String, TypeId)>,
) -> crate::type_env::TypeEnv {
    let mut entered = env.refine_types(bindings, &[], &[]);
    entered.globals.extend(globals);
    entered
}

/// `jumps_out?`.
fn jumps_out(node: &Tree) -> bool {
    JUMPS.contains(&node.kind) || children(node).any(jumps_out)
}

fn children(node: &Tree) -> impl Iterator<Item = &Tree> {
    node.children.iter().filter_map(|c| match c {
        Child::Node(t) => Some(t),
        _ => None,
    })
}

/// A `break` or `return` of a loop, with the conditions that lead to it,
/// outermost first, `true` for the truthy arm.
type Jump<'t> = (&'t Tree, Vec<(&'t Tree, bool)>);

/// What `UnrolledEach.run` leaves: the env the passes end with, the jump
/// that ended them, and the typing of the pass that took it.
type Ran<'t> = (
    crate::type_env::TypeEnv,
    Option<&'t Tree>,
    Option<crate::construction::Layer>,
);

/// What a pass did with the jumps of its body.
/// `IterationIntrinsics::Pass`: what one pass hands the block, and the
/// globals the call sets before handing it.
struct Pass {
    element: TypeId,
    globals: Vec<(String, TypeId)>,
}

enum Taken<'t> {
    None,
    At(&'t Tree),
    Open,
}

/// `UnrolledEach::NESTED`: `LocalReach::SCOPES`, `CLOSURES`, `REPEATS` and
/// `for`.
const NESTED: &[&str] = &[
    "def",
    "defs",
    "class",
    "module",
    "sclass",
    "block",
    "numblock",
    "while",
    "until",
    "while_post",
    "until_post",
    "for",
];

/// `UnrolledEach.jumps_other_than_break?`: a `next`, `redo` or `retry`.
fn jumps_other_than_break(node: &Tree) -> bool {
    matches!(node.kind, "next" | "redo" | "retry") || children(node).any(jumps_other_than_break)
}

/// `UnrolledEach.breaks_in`: each `break` and `return` of this loop with
/// the conditions that lead to it, outermost first, `true` for the truthy
/// arm; none for one reached through anything but `if` and a list of
/// statements.
fn breaks_in<'t>(node: &'t Tree, conditions: &[(&'t Tree, bool)]) -> Option<Vec<Jump<'t>>> {
    let mut found = Vec::new();
    breaks_into(node, conditions, &mut found)?;
    Some(found)
}

fn breaks_into<'t>(
    node: &'t Tree,
    conditions: &[(&'t Tree, bool)],
    found: &mut Vec<Jump<'t>>,
) -> Option<()> {
    if NESTED.contains(&node.kind) {
        let mut returns = Vec::new();
        each_return(node, &mut returns);
        return returns.is_empty().then_some(());
    }
    if node.kind == "break" || node.kind == "return" {
        found.push((node, conditions.to_vec()));
        return Some(());
    }
    for (index, child) in node.children.iter().enumerate() {
        let Child::Node(child) = child else { continue };
        let mut inner = conditions.to_vec();
        if node.kind == "if" {
            if index == 0 {
                if breaks_in(child, &[]).is_some_and(|jumps| !jumps.is_empty()) {
                    return None;
                }
            } else {
                let condition = node.node(0)?;
                inner.push((condition, index == 1));
            }
        } else if node.kind != "begin"
            && breaks_in(child, &[]).is_some_and(|jumps| !jumps.is_empty())
        {
            return None;
        }
        breaks_into(child, &inner, found)?;
    }
    Some(())
}

/// `UnrolledEach.returns_in`: the `return`s of a body, scopes nested in it
/// left out.
fn each_return<'t>(node: &'t Tree, found: &mut Vec<&'t Tree>) {
    if SCOPES.contains(&node.kind) {
        return;
    }
    if node.kind == "return" {
        found.push(node);
    }
    for child in children(node) {
        each_return(child, found);
    }
}

/// `UnrolledEach.returns_in?`.
fn returns_in(node: &Tree) -> bool {
    if SCOPES.contains(&node.kind) {
        return false;
    }
    node.kind == "return" || children(node).any(returns_in)
}

impl Intrinsic {
    pub(crate) fn is_each(&self) -> bool {
        self.collect == Collect::Each
    }

    /// `IterationIntrinsics.rewritten?`.
    pub(crate) fn rewritten(&self, node: &Tree, errors: &[crate::construction::Pending]) -> bool {
        self.writes_elements
            && errors.iter().all(|(class, at, _)| {
                *class == "Ruby::BlockBodyTypeMismatch" && std::ptr::eq(*at, node)
            })
    }
}

#[derive(PartialEq, Eq)]
enum Truthiness {
    Truthy,
    Falsy,
}

impl Construction<'_, '_> {
    /// `iterated_collection`: the receiver of a block call as a collection
    /// the checker knows.
    pub(crate) fn iterated_collection(
        &mut self,
        ctx: &Context,
        send_node: &Tree,
        receiver_type: TypeId,
    ) -> Res<Option<Vec<TypeId>>> {
        let collection = match self.accumulated_type(ctx, send_node)? {
            Some(tuple) => tuple,
            None => self.literal_operand_type(ctx, send_node.node(0), receiver_type)?,
        };
        if !self.is_kind(collection, |k| k.tuple) {
            return Ok(None);
        }
        let elements = self.builder.factory.steep.kids(collection).to_vec();
        Ok((elements.len() <= MAX_COLLECTION_SIZE).then_some(elements))
    }

    /// `IterationIntrinsics.element_bindings`: the parameters bound to one
    /// element as `yield element` binds them.
    fn element_bindings(
        &mut self,
        params: &BlockParams,
        element: TypeId,
    ) -> Option<Vec<(String, TypeId)>> {
        let declines = params.params.iter().any(|p| {
            matches!(
                p.kind,
                BlockParamKind::Rest | BlockParamKind::Block | BlockParamKind::Optional
            )
        });
        if declines {
            return None;
        }
        let positional = &params.params;
        if positional.is_empty() {
            return Some(Vec::new());
        }
        // SAFETY: a parameter's node is a node of the tree being checked.
        let node = |p: &crate::blocks::BlockParam| unsafe { &*p.node };
        if positional.len() == 1 && node(&positional[0]).kind == "procarg0" {
            match &positional[0].inner {
                None => {
                    let var = positional[0].var.as_ref()?;
                    return Some(vec![(var.to_string(), element)]);
                }
                Some(inner) => return self.destructured_bindings(inner, element),
            }
        }
        self.destructured_bindings(positional, element)
    }

    /// `IterationIntrinsics.destructured_bindings`.
    fn destructured_bindings(
        &mut self,
        params: &[crate::blocks::BlockParam],
        element: TypeId,
    ) -> Option<Vec<(String, TypeId)>> {
        if !self.is_kind(element, |k| k.tuple) {
            return None;
        }
        let nil = self.base_of(|k| k.nil);
        let values = self.builder.factory.steep.kids(element).to_vec();
        let mut bindings: Vec<(String, TypeId)> = Vec::new();
        for (index, param) in params.iter().enumerate() {
            let value = values.get(index).copied().unwrap_or(nil);
            let nested = match &param.inner {
                Some(inner) => self.destructured_bindings(inner, value)?,
                None => {
                    // SAFETY: a parameter's node is a node of the tree being checked.
                    if unsafe { &*param.node }.kind != "arg" {
                        return None;
                    }
                    vec![(param.var.as_ref()?.to_string(), value)]
                }
            };
            for (name, ty) in nested {
                match bindings.iter_mut().find(|(n, _)| *n == name) {
                    Some(slot) => slot.1 = ty,
                    None => bindings.push((name, ty)),
                }
            }
        }
        Some(bindings)
    }

    /// `synthesize_block_body`, in a pass the typing keeps apart.
    fn pass_body(
        &mut self,
        pass: &Context,
        body: &Tree,
        hint: Option<TypeId>,
    ) -> Res<(TypeId, Context)> {
        let result = self.synthesize(pass, body, pass.block_body_type.or(hint), false)?;
        self.check_reopened_modules(pass, body, pass.block_body_type.or(hint))?;
        Ok(result)
    }

    /// `record_iterations`, `iterated_value` and `UnrolledEach.apply` after a
    /// block call's body was checked: the env after the call, and the
    /// collection the passes answer exactly, if they do.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn iterate_block(
        &mut self,
        ctx: &Context,
        entry: &Context,
        block: &BlockCall<'_>,
        params: &BlockParams,
        receiver_type: TypeId,
        intrinsic: Option<Intrinsic>,
        block_type_hint: TypeId,
    ) -> Res<(Context, Option<TypeId>)> {
        self.record_iterations(
            ctx,
            entry,
            block,
            params,
            receiver_type,
            intrinsic,
            block_type_hint,
        )?;
        let iterated = self.iterated_value(
            ctx,
            entry,
            block,
            params,
            receiver_type,
            intrinsic,
            block_type_hint,
        )?;
        self.unrolled_each(
            ctx,
            entry,
            block,
            params,
            receiver_type,
            intrinsic,
            block_type_hint,
            iterated,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn record_iterations(
        &mut self,
        ctx: &Context,
        entry: &Context,
        block: &BlockCall<'_>,
        params: &BlockParams,
        receiver_type: TypeId,
        intrinsic: Option<Intrinsic>,
        block_type_hint: TypeId,
    ) -> Res<()> {
        let node = block.node;
        let entries = self
            .source
            .accumulators
            .loops
            .get(&(node as *const Tree))
            .cloned();
        if entries.is_some() {
            self.typing.borrow_mut().add_iterations(node, None);
        }
        let (Some(intrinsic), Some(body)) = (intrinsic, block.body) else {
            return Ok(());
        };
        if intrinsic.collect != Collect::Each {
            return Ok(());
        }
        let send = node.node(0).ok_or("block call")?;
        let Some(runs) = self.passes(ctx, send, receiver_type, intrinsic)? else {
            return Ok(());
        };
        if runs.is_empty() {
            self.typing.borrow_mut().expand(node);
        }

        let mut env = self.starting_env(ctx, entry, body);
        let carried: Vec<String> = env.locals.keys().cloned().collect();
        let mut passes = Vec::new();
        for run in runs {
            let Some(bindings) = self.element_bindings(params, run.element) else {
                return Ok(());
            };
            let pass = entry.with_env(entered_pass(&env, &bindings, run.globals));
            self.typing.borrow_mut().new_child();
            let result =
                self.pass_body(&pass, body, Some(block_type_hint))
                    .and_then(|(ty, after)| {
                        if self.is_kind(ty, |k| k.bot) {
                            return Ok(None);
                        }
                        let record = match &entries {
                            Some(entries) => Some(self.record_pass(&after, entries)?),
                            None => None,
                        };
                        Ok(Some((after, record)))
                    });
            let layer = self.typing.borrow_mut().take_child();
            let Some((after, record)) = result? else {
                return Ok(());
            };
            self.typing.borrow_mut().add_pass_typing(node, layer);
            let mut exit = (*after.env).clone();
            exit.locals.retain(|name, _| carried.contains(name));
            env = exit;
            passes.extend(record);
        }
        if entries.is_some() {
            self.typing
                .borrow_mut()
                .add_iterations(node, Some(Rc::new(passes)));
        }
        Ok(())
    }

    /// `UnrolledEach.starting_env`: the block's env with the method's locals
    /// unpinned, the literals and records the body widened in their place.
    fn starting_env(
        &mut self,
        ctx: &Context,
        entry: &Context,
        body: &Tree,
    ) -> crate::type_env::TypeEnv {
        let overrides = self.typing.borrow().unwidened_of(body).unwrap_or_default();
        let env = &entry.env;
        let mut unpinned: Vec<(String, (TypeId, Option<TypeId>))> = Vec::new();
        for (name, &(ty, enforced)) in &ctx.env.locals {
            if enforced.is_none() && env.locals.get(name) == Some(&(ty, Some(ty))) {
                let ty = overrides
                    .iter()
                    .find(|(n, _)| n == name)
                    .map_or(ty, |(_, t)| *t);
                unpinned.push((name.clone(), (ty, None)));
            }
        }
        let ivars: Vec<(String, TypeId)> = overrides
            .into_iter()
            .filter(|(name, _)| name.starts_with('@'))
            .collect();
        env.merge_locals(&unpinned).refine_types(&[], &ivars, &[])
    }

    #[allow(clippy::too_many_arguments)]
    fn iterated_value(
        &mut self,
        ctx: &Context,
        entry: &Context,
        block: &BlockCall<'_>,
        params: &BlockParams,
        receiver_type: TypeId,
        intrinsic: Option<Intrinsic>,
        block_type_hint: TypeId,
    ) -> Res<Option<TypeId>> {
        let (Some(body), Some(intrinsic)) = (block.body, intrinsic) else {
            return Ok(None);
        };
        if intrinsic.collect == Collect::Each || jumps_out(body) {
            return Ok(None);
        }
        let send = block.node.node(0).ok_or("block call")?;
        let Some(elements) = self.iterated_collection(ctx, send, receiver_type)? else {
            return Ok(None);
        };
        if elements.is_empty() {
            self.typing.borrow_mut().expand(block.node);
        }
        let mut results = Vec::new();
        for element in elements {
            let Some(bindings) = self.element_bindings(params, element) else {
                return Ok(None);
            };
            let pass = entry.with_env(entry.env.refine_types(&bindings, &[], &[]));
            self.typing.borrow_mut().new_child();
            let result = self
                .pass_body(&pass, body, Some(block_type_hint))
                .and_then(|(ty, _)| {
                    if body.kind == "array" {
                        self.literal_operand_type(&pass, Some(body), ty)
                    } else {
                        Ok(ty)
                    }
                });
            let layer = self.typing.borrow_mut().take_child();
            let result = result?;
            self.typing.borrow_mut().add_pass_typing(block.node, layer);
            results.push(result);
        }
        Ok(self.collect(intrinsic, &results))
    }

    /// `UnrolledEach.apply`: where the body may change a local's literal or
    /// a record, follows objects held under other names, or may return from
    /// the method, the passes run in order, each from what the one before it
    /// left, and the first `break` or `return` taken ends the call. A
    /// `return` taken makes the call `bot`; one no pass takes never runs.
    #[allow(clippy::too_many_arguments)]
    fn unrolled_each(
        &mut self,
        ctx: &Context,
        entry: &Context,
        block: &BlockCall<'_>,
        params: &BlockParams,
        receiver_type: TypeId,
        intrinsic: Option<Intrinsic>,
        block_type_hint: TypeId,
        iterated: Option<TypeId>,
    ) -> Res<(Context, Option<TypeId>)> {
        let unwidened = block
            .body
            .and_then(|body| self.typing.borrow().unwidened_of(body));
        let steep = &self.builder.factory.steep;
        let followed = steep.kind(receiver_type) == steep.k.tuple
            && crate::aliases::labeled(steep, receiver_type);
        if unwidened.is_none() && !followed && !block.body.is_some_and(returns_in) {
            return Ok((ctx.clone(), iterated));
        }
        let ran = self.unrolled_run(
            ctx,
            entry,
            block,
            params,
            receiver_type,
            intrinsic,
            block_type_hint,
        )?;
        let Some((env, taken, pass)) = ran else {
            if followed {
                let origins =
                    crate::aliases::each_origin(&self.builder.factory.steep, receiver_type);
                return Ok((self.settled_elsewhere(ctx.clone(), &origins)?, iterated));
            }
            return Ok((ctx.clone(), iterated));
        };
        self.typing
            .borrow_mut()
            .add_block_exit(block.node, Rc::new(env.clone()));
        let mut locals = Vec::new();
        let mut ivars = Vec::new();
        for (name, _) in unwidened.unwrap_or_default() {
            if name.starts_with('@') {
                let ty = *env.ivars.get(&name).ok_or("an unwidened ivar")?;
                ivars.push((name, ty));
            } else {
                let (ty, _) = *env.locals.get(&name).ok_or("an unwidened local")?;
                locals.push((name, ty));
            }
        }
        let refined = ctx.with_env(ctx.env.refine_types(&locals, &ivars, &[]));
        let constr = self.unrolled_moved(refined, &env);
        let returned = taken.filter(|node| node.kind == "return");
        let mut found = Vec::new();
        if let Some(body) = block.body {
            each_return(body, &mut found);
        }
        for left in found {
            if returned.is_some_and(|taken| std::ptr::eq(taken, left)) {
                self.taken_return(left, pass.as_ref())?;
            } else {
                self.typing.borrow_mut().add_dead_clause(left);
            }
        }
        let iterated = if returned.is_some() {
            Some(self.base_of(|k| k.bot))
        } else {
            iterated
        };
        Ok((constr, iterated))
    }

    /// `UnrolledEach.run`: the env the passes end with, the jump that ended
    /// them, and the typing of the pass that took it; none where a pass
    /// cannot say whether it stops.
    #[allow(clippy::too_many_arguments)]
    fn unrolled_run<'t>(
        &mut self,
        ctx: &Context,
        entry: &Context,
        block: &BlockCall<'t>,
        params: &BlockParams,
        receiver_type: TypeId,
        intrinsic: Option<Intrinsic>,
        block_type_hint: TypeId,
    ) -> Res<Option<Ran<'t>>> {
        let (Some(intrinsic), Some(body)) = (intrinsic, block.body) else {
            return Ok(None);
        };
        if intrinsic.collect != Collect::Each || jumps_other_than_break(body) {
            return Ok(None);
        }
        let Some(jumps) = breaks_in(body, &[]) else {
            return Ok(None);
        };
        let send = block.node.node(0).ok_or("block call")?;
        let Some(runs) = self.passes(ctx, send, receiver_type, intrinsic)? else {
            return Ok(None);
        };
        let mut env = self.starting_env(ctx, entry, body);
        let carried: Vec<String> = env.locals.keys().cloned().collect();
        for run in runs {
            let Some(bindings) = self.element_bindings(params, run.element) else {
                return Ok(None);
            };
            let pass = entry.with_env(entered_pass(&env, &bindings, run.globals));
            self.typing.borrow_mut().new_child();
            let result =
                self.pass_body(&pass, body, Some(block_type_hint))
                    .map(|(body_type, after)| {
                        let taken = self.taken_break(&jumps);
                        let exit = match taken {
                            Taken::Open => None,
                            Taken::At(node) => self.typing.borrow().jump_env_of(node),
                            Taken::None => Some(after.env.clone()),
                        };
                        (body_type, taken, exit)
                    });
            let layer = self.typing.borrow_mut().take_child();
            let (body_type, taken, exit) = result?;
            let taken = match taken {
                Taken::Open => return Ok(None),
                Taken::At(node) => Some(node),
                Taken::None => None,
            };
            let Some(exit) = exit else {
                return Ok(None);
            };
            if taken.is_none() && self.is_kind(body_type, |k| k.bot) {
                return Ok(None);
            }
            let mut next = (*exit).clone();
            next.locals.retain(|name, _| carried.contains(name));
            env = next;
            if taken.is_some() {
                return Ok(Some((env, taken, Some(layer))));
            }
        }
        Ok(Some((env, None, None)))
    }

    /// `UnrolledEach.taken_break`: the first `break` or `return` the pass
    /// reached, or `Open` where a condition on the way to one was left
    /// undecided.
    fn taken_break<'t>(&self, jumps: &[Jump<'t>]) -> Taken<'t> {
        for (jump, conditions) in jumps {
            let mut reached = true;
            for &(condition, truthy) in conditions {
                let ty = self.typing.borrow().type_of(condition);
                let Some(truthiness) = ty.and_then(|ty| self.truthiness(ty)) else {
                    return Taken::Open;
                };
                if (truthiness == Truthiness::Truthy) != truthy {
                    reached = false;
                    break;
                }
            }
            if reached {
                return Taken::At(jump);
            }
        }
        Taken::None
    }

    /// `UnrolledEach.taken_return`: the `return` the pass took, as it ran it.
    fn taken_return(&mut self, node: &Tree, pass: Option<&crate::construction::Layer>) -> Res<()> {
        let pass = pass.ok_or("the pass that took the return")?;
        let mut typing = self.typing.borrow_mut();
        if let Some(value) = node.node(0) {
            let ty = pass
                .type_of(value)
                .or_else(|| typing.type_of(value))
                .ok_or("the type of a returned value")?;
            typing.add_typing(value, ty);
        }
        let env = pass
            .jump_env_of(node)
            .or_else(|| typing.jump_env_of(node))
            .ok_or("the env of a taken return")?;
        typing.add_jump_env(node, env);
        Ok(())
    }

    /// `IterationIntrinsics.passes`: the receiver's elements, or, for an
    /// entry over matches, the matches of a literal pattern in a literal
    /// string, each setting the globals a match sets.
    fn passes(
        &mut self,
        ctx: &Context,
        send: &Tree,
        receiver_type: TypeId,
        intrinsic: Intrinsic,
    ) -> Res<Option<Vec<Pass>>> {
        if intrinsic.over_matches {
            return self.matches(ctx, send, receiver_type);
        }
        Ok(self
            .iterated_collection(ctx, send, receiver_type)?
            .map(|elements| {
                elements
                    .into_iter()
                    .map(|element| Pass {
                        element,
                        globals: Vec::new(),
                    })
                    .collect()
            }))
    }

    /// `IterationIntrinsics.matches`: the passes of a literal pattern over a
    /// literal string, as Ruby's `scan` finds them.
    fn matches(
        &mut self,
        ctx: &Context,
        send: &Tree,
        receiver_type: TypeId,
    ) -> Res<Option<Vec<Pass>>> {
        let mut arguments = children(send).skip(1);
        let (Some(receiver), Some(pattern), None) =
            (send.node(0), arguments.next(), arguments.next())
        else {
            return Ok(None);
        };
        let Some(pattern_type) = self.typing.borrow().type_of(pattern) else {
            return Ok(None);
        };
        let recorded = self
            .typing
            .borrow()
            .type_of(receiver)
            .unwrap_or(receiver_type);
        let string = self.literal_operand_type(ctx, Some(receiver), recorded)?;
        let pattern_type = self.literal_operand_type(ctx, Some(pattern), pattern_type)?;
        let literal_string =
            self.is_kind(string, |k| k.literal) && self.atom_text(string).starts_with("s:");
        let literal_pattern = self.is_kind(pattern_type, |k| k.regexp_literal)
            || (self.is_kind(pattern_type, |k| k.literal)
                && self.atom_text(pattern_type).starts_with("s:"));
        if !literal_string || !literal_pattern {
            return Ok(None);
        }
        let steep = &self.builder.factory.steep;
        let (Some(string), Some(pattern)) = (
            crate::literal::operand_value(steep, string),
            crate::literal::operand_value(steep, pattern_type),
        ) else {
            return Ok(None);
        };
        let Some(found) = self.folder.borrow_mut().scan_matches(&string, &pattern) else {
            return Ok(None);
        };
        found
            .iter()
            .map(|matched| self.match_pass(matched))
            .collect::<Option<Vec<_>>>()
            .map_or(Err("a match `scan` handed back".to_string()), |passes| {
                Ok(Some(passes))
            })
    }

    /// `IterationIntrinsics.match_pass`: what one match hands the block, and
    /// the globals it sets.
    fn match_pass(&mut self, matched: &crate::literal::Value) -> Option<Pass> {
        let crate::literal::Value::Array(parts) = matched else {
            return None;
        };
        let steep = &mut self.builder.factory.steep;
        let types = parts
            .iter()
            .map(|part| crate::literal::folded_type(steep, part))
            .collect::<Option<Vec<_>>>()?;
        let [pre, post, whole, captures @ ..] = types.as_slice() else {
            return None;
        };
        let mut globals = vec![
            ("$`".to_string(), *pre),
            ("$'".to_string(), *post),
            ("$&".to_string(), *whole),
        ];
        for (index, &capture) in captures.iter().enumerate() {
            globals.push((format!("${}", index + 1), capture));
        }
        let element = if captures.is_empty() {
            *whole
        } else {
            steep.intern(steep.k.tuple, "", captures)
        };
        Some(Pass { element, globals })
    }

    fn truthiness(&self, ty: TypeId) -> Option<Truthiness> {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind == steep.k.nil {
            Some(Truthiness::Falsy)
        } else if kind == steep.k.literal {
            Some(if steep.types.text(steep.atom(ty)) == "b:false" {
                Truthiness::Falsy
            } else {
                Truthiness::Truthy
            })
        } else if kind == steep.k.tuple
            || kind == steep.k.object_state
            || kind == steep.k.finite_set
            || kind == steep.k.regexp_literal
        {
            Some(Truthiness::Truthy)
        } else {
            None
        }
    }

    fn exact(&self, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        kind == steep.k.literal
            || kind == steep.k.nil
            || kind == steep.k.regexp_literal
            || ((kind == steep.k.tuple || kind == steep.k.finite_set)
                && steep.kids(ty).iter().all(|&t| self.exact(t)))
    }

    /// `IterationIntrinsics.collect`.
    pub(crate) fn collect(&mut self, intrinsic: Intrinsic, results: &[TypeId]) -> Option<TypeId> {
        let types = match intrinsic.collect {
            Collect::Each => return None,
            Collect::Any => {
                for &ty in results {
                    match self.truthiness(ty)? {
                        Truthiness::Truthy => return Some(self.literal_bool(true)),
                        Truthiness::Falsy => {}
                    }
                }
                return Some(self.literal_bool(false));
            }
            Collect::Map => {
                if !results.iter().all(|&t| self.exact(t)) {
                    return None;
                }
                results.to_vec()
            }
            Collect::FlatMap => {
                let mut flat = Vec::new();
                for &ty in results {
                    if !self.exact(ty) {
                        return None;
                    }
                    if self.is_kind(ty, |k| k.tuple) {
                        flat.extend_from_slice(self.builder.factory.steep.kids(ty));
                    } else {
                        flat.push(ty);
                    }
                }
                flat
            }
            Collect::FilterMap => {
                let mut kept = Vec::new();
                for &ty in results {
                    match self.truthiness(ty)? {
                        Truthiness::Truthy => {
                            if !self.exact(ty) {
                                return None;
                            }
                            kept.push(ty);
                        }
                        Truthiness::Falsy => {}
                    }
                }
                kept
            }
        };
        let k = self.builder.factory.steep.k.tuple;
        Some(self.builder.factory.steep.intern(k, "", &types))
    }

    fn literal_bool(&mut self, value: bool) -> TypeId {
        let k = self.builder.factory.steep.k.literal;
        let atom = if value { "b:true" } else { "b:false" };
        self.builder.factory.steep.intern(k, atom, &[])
    }
}

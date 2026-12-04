//! `IterationIntrinsics`: a block call over a collection the checker knows,
//! checked once per element (`record_iterations`, `iterated_value`).

use std::rc::Rc;

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::blocks::{BlockCall, BlockParamKind, BlockParams};
use crate::construction::{Construction, Context, UNSUPPORTED};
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
    pub(crate) fn rewritten(&self, node: &Tree, errors: &[(&'static str, *const Tree)]) -> bool {
        self.writes_elements
            && errors.iter().all(|(class, at)| {
                *class == "Ruby::BlockBodyTypeMismatch" && std::ptr::eq(*at, node)
            })
    }
}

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
        self.synthesize(pass, body, pass.block_body_type.or(hint), false)
    }

    /// `record_iterations`, `iterated_value` and `UnrolledEach.apply` after a
    /// block call's body was checked: the collection the passes answer
    /// exactly, if they do.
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
    ) -> Res<Option<TypeId>> {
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
        self.unrolled_each_gate(ctx, block, receiver_type, intrinsic)?;
        Ok(iterated)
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
        if intrinsic.over_matches {
            return self.matches_gate(ctx, send, receiver_type);
        }
        let Some(elements) = self.iterated_collection(ctx, send, receiver_type)? else {
            return Ok(());
        };

        let mut env = self.starting_env(ctx, entry, body);
        let carried: Vec<String> = env.locals.keys().cloned().collect();
        let mut passes = Vec::new();
        for element in elements {
            let Some(bindings) = self.element_bindings(params, element) else {
                return Ok(());
            };
            let pass = entry.with_env(env.refine_types(&bindings, &[], &[]));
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
            self.typing.borrow_mut().take_child();
            let Some((after, record)) = result? else {
                return Ok(());
            };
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
    /// unpinned, the literals the body widened in their place.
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
        env.merge_locals(&unpinned)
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
            self.typing.borrow_mut().take_child();
            results.push(result?);
        }
        Ok(self.collect(intrinsic, &results))
    }

    /// `UnrolledEach.apply` runs the passes in order where the body may
    /// change a local's literal or return from the method.
    fn unrolled_each_gate(
        &mut self,
        ctx: &Context,
        block: &BlockCall<'_>,
        receiver_type: TypeId,
        intrinsic: Option<Intrinsic>,
    ) -> Res<()> {
        let Some(body) = block.body else {
            return Ok(());
        };
        let engaged = self.typing.borrow().unwidened_of(body).is_some() || returns_in(body);
        let each = intrinsic.is_some_and(|i| i.collect == Collect::Each && !i.over_matches);
        if !engaged || !each {
            return Ok(());
        }
        let send = block.node.node(0).ok_or("block call")?;
        if self
            .iterated_collection(ctx, send, receiver_type)?
            .is_some()
        {
            return Err(format!("{UNSUPPORTED} `UnrolledEach.run`"));
        }
        Ok(())
    }

    /// `IterationIntrinsics.matches`: the passes of a literal pattern over a
    /// literal string, which the port does not run yet.
    fn matches_gate(&mut self, ctx: &Context, send: &Tree, receiver_type: TypeId) -> Res<()> {
        let mut arguments = children(send).skip(1);
        let (Some(receiver), Some(pattern), None) =
            (send.node(0), arguments.next(), arguments.next())
        else {
            return Ok(());
        };
        let Some(pattern_type) = self.typing.borrow().type_of(pattern) else {
            return Ok(());
        };
        let recorded = self
            .typing
            .borrow()
            .type_of(receiver)
            .unwrap_or(receiver_type);
        let string = self.literal_operand_type(ctx, Some(receiver), recorded)?;
        let literal_string =
            self.is_kind(string, |k| k.literal) && self.atom_text(string).starts_with("s:");
        let pattern_type = self.literal_operand_type(ctx, Some(pattern), pattern_type)?;
        let literal_pattern = self.is_kind(pattern_type, |k| k.regexp_literal)
            || (self.is_kind(pattern_type, |k| k.literal)
                && self.atom_text(pattern_type).starts_with("s:"));
        if literal_string && literal_pattern {
            return Err(format!("{UNSUPPORTED} `IterationIntrinsics.matches`"));
        }
        Ok(())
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

//! `Steep::Accumulators::Contents`: what the checker makes of the entries
//! `Accumulators` leaves, and the construction's readers of them
//! (`accumulated_type`, `with_accumulated_finals`).

use std::rc::Rc;
use steep_types::collections::HashMap;

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use crate::accumulators::{Entries, Entry};
use crate::construction::{Construction, Context};

type Id = *const Tree;

/// What one pass of a loop kept of one entry (`Contents.record`).
#[derive(Clone, Debug)]
pub enum PassFact {
    /// A pushed value's type, or of the array a `Spliced` copies in.
    Type(Option<TypeId>),
    /// The arm a conditional took.
    Arm(Option<Arm>),
    /// The passes an inner loop made.
    Passes(Option<Rc<Vec<PassRecord>>>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arm {
    Then,
    Else,
}

impl Arm {
    pub fn parse(text: &str) -> Option<Arm> {
        match text {
            "then" => Some(Arm::Then),
            "else" => Some(Arm::Else),
            _ => None,
        }
    }
}

/// The kind of entry a pass record keys, with its node: a value (`v`), a
/// conditional (`a`), a loop's block (`i`), a spliced array (`s`).
pub type PassKey = (char, Id);

/// One pass of a loop, as `Contents.record` keeps it.
pub type PassRecord = HashMap<PassKey, PassFact>;

/// `Accumulators::FRESH`.
const FRESH: &[&str] = &[
    "::Array#map",
    "::Array#collect",
    "::Array#+",
    "::Array#-",
    "::Array#&",
    "::Array#|",
    "::Array#uniq",
    "::Array#compact",
    "::Array#flatten",
    "::Enumerable#filter_map",
    "::Method#parameters",
    "::UnboundMethod#parameters",
];

impl Construction<'_, '_> {
    /// `Contents.types`: the types of an accumulator's contents, in order, or
    /// `None` where any one of them is not a literal.
    pub(crate) fn contents_types(
        &mut self,
        ctx: &Context,
        elements: &Entries<'_>,
        pass: Option<&PassRecord>,
    ) -> Res<Option<Vec<TypeId>>> {
        let mut types = Vec::new();
        Ok(self
            .contents_into(ctx, elements, pass, &mut types)?
            .then_some(types))
    }

    fn contents_into(
        &mut self,
        ctx: &Context,
        elements: &Entries<'_>,
        pass: Option<&PassRecord>,
        types: &mut Vec<TypeId>,
    ) -> Res<bool> {
        for element in elements {
            if !self.contents_add(ctx, element, pass, types)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `Contents.add`: `types` with what one entry stands for appended, or
    /// `false`.
    fn contents_add(
        &mut self,
        ctx: &Context,
        element: &Rc<Entry<'_>>,
        pass: Option<&PassRecord>,
        types: &mut Vec<TypeId>,
    ) -> Res<bool> {
        match &**element {
            Entry::Loop { block, values } => {
                let passes = match pass {
                    Some(pass) => match pass.get(&('i', *block as Id)) {
                        Some(PassFact::Passes(passes)) => passes.clone(),
                        _ => None,
                    },
                    None => self.typing.borrow().iterations_of(block),
                };
                let Some(passes) = passes else {
                    return Ok(false);
                };
                for each_pass in passes.iter() {
                    if !self.contents_into(ctx, values, Some(each_pass), types)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Entry::Arrived { def_node, name } => {
                let arrived = self.arrived_types(def_node, name);
                Ok(concat(types, arrived))
            }
            Entry::Built { node, exposed } => {
                let built = self.built_types(node, exposed)?;
                Ok(concat(types, built))
            }
            Entry::Spliced { node, key } => {
                let tuple = match pass {
                    Some(pass) => match pass.get(&('s', *node as Id)) {
                        Some(PassFact::Type(ty)) => *ty,
                        _ => None,
                    },
                    None => Some(self.spliced_type(ctx, node)?),
                };
                let spliced = tuple
                    .filter(|_| !self.registry.blocked(key))
                    .and_then(|t| self.fold_values(t));
                Ok(concat(types, spliced))
            }
            Entry::Reshaped {
                key,
                fold_key,
                elements,
            } => {
                let Some(before) = self.contents_types(ctx, elements, pass)? else {
                    return Ok(false);
                };
                let reshaped = if self.registry.blocked(key) {
                    None
                } else {
                    self.reshaped(fold_key, &before)
                };
                Ok(concat(types, reshaped))
            }
            Entry::Mapped { block, .. } => {
                let vouched = self.typing.borrow().vouched_of(block);
                let mapped = vouched.and_then(|t| self.fold_values(t));
                Ok(concat(types, mapped))
            }
            Entry::Branch {
                node,
                then_values,
                else_values,
            } => {
                let arm = match pass {
                    Some(pass) => match pass.get(&('a', *node as Id)) {
                        Some(PassFact::Arm(arm)) => *arm,
                        _ => None,
                    },
                    None => self.typing.borrow().arm_of(node),
                };
                match arm {
                    Some(Arm::Then) => self.contents_into(ctx, then_values, pass, types),
                    Some(Arm::Else) => self.contents_into(ctx, else_values, pass, types),
                    None => Ok(false),
                }
            }
            Entry::Prepended { values } => {
                let Some(front) = self.contents_types(ctx, values, pass)? else {
                    return Ok(false);
                };
                types.splice(0..0, front);
                Ok(true)
            }
            Entry::Taken { .. } => Ok(false),
            Entry::Value(node) => {
                let ty = match pass {
                    Some(pass) => match pass.get(&('v', *node as Id)) {
                        Some(PassFact::Type(ty)) => *ty,
                        _ => None,
                    },
                    None => self.element_type(ctx, node)?,
                };
                match ty.filter(|&t| self.contents_value(t)) {
                    Some(ty) => {
                        types.push(ty);
                        Ok(true)
                    }
                    None => Ok(false),
                }
            }
        }
    }

    /// `Contents.element_type`: a pushed element, read from the node.
    fn element_type(&mut self, ctx: &Context, node: &Tree) -> Res<Option<TypeId>> {
        let ty = self.contents_operand_type(ctx, node)?;
        let ty = if self.is_kind(ty, |k| k.object_state) {
            self.aliases_current(ctx, ty)?
        } else {
            ty
        };
        Ok(self.contents_value(ty).then_some(ty))
    }

    /// `Contents.value?`: a literal, `nil`, or an object this body follows.
    fn contents_value(&self, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        self.is_kind(ty, |k| k.literal)
            || self.is_kind(ty, |k| k.nil)
            || (self.is_kind(ty, |k| k.object_state)
                && crate::types::state_origin(steep, ty).is_some())
    }

    /// `Contents.operand_type`.
    fn contents_operand_type(&mut self, ctx: &Context, node: &Tree) -> Res<TypeId> {
        self.typing.borrow().representable(node)?;
        let inferred = self.typing.borrow().type_of(node).unwrap_or_else(|| {
            self.builder
                .factory
                .steep
                .base(self.builder.factory.steep.k.any)
        });
        self.literal_operand_type(ctx, Some(node), inferred)
    }

    /// `Contents.spliced_type`: a tuple, or what a splatted reader answers.
    fn spliced_type(&mut self, ctx: &Context, node: &Tree) -> Res<TypeId> {
        let ty = self.contents_operand_type(ctx, node)?;
        if self.is_kind(ty, |k| k.tuple) || node.kind != "send" {
            return Ok(ty);
        }
        Ok(self.splatted_reader(ctx, node)?.unwrap_or(ty))
    }

    /// `Contents.splatted_reader`: the tuple a reader answers from the
    /// state its receiver holds.
    fn splatted_reader(&mut self, ctx: &Context, node: &Tree) -> Res<Option<TypeId>> {
        let call = self.typing.borrow().call_of(node).cloned();
        let Some(call) = call.filter(|call| call.kind == crate::construction::CallKind::Typed)
        else {
            return Ok(None);
        };
        let arguments: Vec<&Tree> = node
            .children
            .iter()
            .skip(2)
            .filter_map(|child| match child {
                steep_syntax::Child::Node(node) => Some(node),
                _ => None,
            })
            .collect();
        let value = self.held_ivar_value(
            ctx,
            call.receiver_type,
            &call.method_name,
            call.backing_ivar.as_deref(),
            &arguments,
        )?;
        Ok(value.filter(|&value| self.is_kind(value, |k| k.tuple)))
    }

    /// `Construction#arrived_types`: what a parameter was handed by the call
    /// this body is being checked for, `None` in an ordinary check.
    fn arrived_types(&mut self, def_node: &Tree, name: &str) -> Option<Vec<TypeId>> {
        let arguments = self.specialization_arguments(def_node)?;
        let tuple = arguments.arrived(&mut self.builder.factory.steep, def_node, name)?;
        self.fold_values(tuple)
    }

    /// `Construction#built_types`: what a local born from a call holds.
    fn built_types(&mut self, node: &Tree, exposed: &[&Tree]) -> Res<Option<Vec<TypeId>>> {
        self.typing.borrow().representable(node)?;
        let Some(tuple) = self.typing.borrow().vouched_of(node) else {
            return Ok(None);
        };
        if !self.is_kind(tuple, |k| k.tuple) {
            return Ok(None);
        }
        let fresh = self
            .typing
            .borrow()
            .call_key(node)
            .is_some_and(|key| FRESH.contains(&key.as_str()));
        if !fresh && !self.harmless(exposed) {
            return Ok(None);
        }
        Ok(self.fold_values(tuple))
    }

    /// `Accumulators::Noise.harmless?`: every point that exposed a local is
    /// a call the checker resolved to a core read that runs no code of the
    /// project's (`self.class`).
    fn harmless(&self, points: &[&Tree]) -> bool {
        points.iter().all(|point| {
            let typing = self.typing.borrow();
            let Some(call) = typing.call_of(point) else {
                return false;
            };
            let mut keys: Vec<String> = Vec::new();
            for name in &call.decl_names {
                let key = if name.starts_with("::") {
                    name.clone()
                } else {
                    format!("::{name}")
                };
                if !keys.contains(&key) {
                    keys.push(key);
                }
            }
            call.kind == crate::construction::CallKind::Typed
                && self.only(&keys, crate::object_states::OBJECT_READS)
        })
    }

    /// The elements of `tuple` where every one is a value the fold reads
    /// (`LiteralIntrinsics.fold_value?`).
    fn fold_values(&self, tuple: TypeId) -> Option<Vec<TypeId>> {
        if !self.is_kind(tuple, |k| k.tuple) {
            return None;
        }
        let kids = self.builder.factory.steep.kids(tuple).to_vec();
        kids.iter().all(|&t| self.fold_value(t)).then_some(kids)
    }

    fn fold_value(&self, ty: TypeId) -> bool {
        if self.is_kind(ty, |k| k.literal)
            || self.is_kind(ty, |k| k.nil)
            || self.is_kind(ty, |k| k.regexp_literal)
        {
            return true;
        }
        self.is_kind(ty, |k| k.tuple)
            && self
                .builder
                .factory
                .steep
                .kids(ty)
                .iter()
                .all(|&t| self.fold_value(t))
    }

    /// `Contents.reshaped`: `before` after the method `fold_key` names.
    fn reshaped(&mut self, fold_key: &str, before: &[TypeId]) -> Option<Vec<TypeId>> {
        let steep = &mut self.builder.factory.steep;
        let receiver = steep.intern(steep.k.tuple, "", before);
        let after = {
            let mut folder = self.folder.borrow_mut();
            crate::literal::fold_key(steep, &mut *folder, self.registry, fold_key, receiver, &[])
        }?;
        self.is_kind(after, |k| k.tuple)
            .then(|| self.builder.factory.steep.kids(after).to_vec())
    }

    /// `accumulated_type`: the tuple an array built by `<<` holds where this
    /// call reads it.
    pub(crate) fn accumulated_type(&mut self, ctx: &Context, node: &Tree) -> Res<Option<TypeId>> {
        if node.kind != "send" && node.kind != "lvar" {
            return Ok(None);
        }
        let id = self.typing.borrow().source_id(node);
        let Some(elements) = self.source.accumulators.at_reads.get(&id) else {
            return Ok(None);
        };
        let Some(types) = self.contents_types(ctx, elements, None)? else {
            return Ok(None);
        };
        let steep = &mut self.builder.factory.steep;
        Ok(Some(steep.intern(steep.k.tuple, "", &types)))
    }

    /// `with_accumulated_finals`: the locals this statement completes, each
    /// refined to the tuple it holds from here on.
    pub(crate) fn with_accumulated_finals(&mut self, ctx: &Context, node: &Tree) -> Res<Context> {
        if !matches!(node.kind, "send" | "block" | "if" | "op_asgn") {
            return Ok(ctx.clone());
        }
        let id = self.typing.borrow().source_id(node);
        let Some(entries) = self.source.accumulators.final_.get(&id) else {
            return Ok(ctx.clone());
        };
        let mut finals = Vec::new();
        for (name, elements) in entries {
            let Some(types) = self.contents_types(ctx, elements, None)? else {
                continue;
            };
            let steep = &mut self.builder.factory.steep;
            finals.push((name.clone(), steep.intern(steep.k.tuple, "", &types)));
        }
        if finals.is_empty() {
            return Ok(ctx.clone());
        }
        Ok(ctx.with_env(ctx.env.refine_types(&finals, &[], &[])))
    }
}

fn concat(types: &mut Vec<TypeId>, more: Option<Vec<TypeId>>) -> bool {
    match more {
        Some(more) => {
            types.extend(more);
            true
        }
        None => false,
    }
}

impl Construction<'_, '_> {
    /// `fresh_call?`: a typed call to a method that hands back a new array.
    pub(crate) fn fresh_call(&self, node: &Tree) -> bool {
        self.typing
            .borrow()
            .call_key(node)
            .is_some_and(|key| FRESH.contains(&key.as_str()))
    }

    /// `Contents.record`: what one pass of a loop, checked in `pass`, keeps
    /// of each entry, for `contents_add` to read back.
    pub(crate) fn record_pass(&mut self, pass: &Context, entries: &Entries<'_>) -> Res<PassRecord> {
        let mut all = Vec::new();
        crate::accumulators::each_entry(entries, &mut |entry| all.push(entry.clone()));
        let mut record = PassRecord::default();
        for entry in all {
            match &*entry {
                Entry::Value(node) => {
                    let ty = self.element_type(pass, node)?;
                    record.insert(('v', *node as Id), PassFact::Type(ty));
                }
                Entry::Branch { node, .. } => {
                    let arm = self.typing.borrow().arm_of(node);
                    record.insert(('a', *node as Id), PassFact::Arm(arm));
                }
                Entry::Loop { block, .. } => {
                    let passes = self.typing.borrow().iterations_of(block);
                    record.insert(('i', *block as Id), PassFact::Passes(passes));
                }
                Entry::Spliced { node, .. } => {
                    let ty = self.spliced_type(pass, node)?;
                    record.insert(('s', *node as Id), PassFact::Type(Some(ty)));
                }
                _ => {}
            }
        }
        Ok(record)
    }
}

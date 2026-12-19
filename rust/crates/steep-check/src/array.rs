//! Array literals: a tuple where something asks for one, otherwise
//! `Array[Elem]`.

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::construction::{Construction, Context, Pair};
use crate::logic::{function_of, params_optional, return_of};

fn elements(node: &Tree) -> Vec<&Tree> {
    node.children
        .iter()
        .filter_map(|c| match c {
            Child::Node(t) => Some(t),
            _ => None,
        })
        .collect()
}

impl Construction<'_, '_> {
    /// `try_convert`: what `method` returns where it takes no argument.
    pub(crate) fn try_convert(
        &mut self,
        ctx: &Context,
        ty: TypeId,
        method: &str,
    ) -> Res<Option<TypeId>> {
        let Some(shape) = self.calculate_interface(ctx, ty, false)? else {
            return Ok(None);
        };
        let Some(entry) = self.builder.entry(&shape.methods, method)? else {
            return Ok(None);
        };
        for overload in entry.overloads.iter() {
            let steep = &self.builder.factory.steep;
            let function = function_of(steep, overload.method_type);
            if params_optional(steep, function) {
                return Ok(Some(return_of(steep, function)));
            }
        }
        Ok(None)
    }

    /// `select_flatten_types`.
    fn select_flatten_types(
        &mut self,
        ty: TypeId,
        select: impl Fn(&Self, TypeId) -> bool,
    ) -> Res<Vec<TypeId>> {
        let expanded = self.builder.factory.deep_expand_alias(ty)?.unwrap_or(ty);
        let mut members = Vec::new();
        crate::blocks::flatten_union(&self.builder.factory.steep, expanded, &mut members);
        Ok(members.into_iter().filter(|&m| select(self, m)).collect())
    }

    pub(crate) fn is_array_instance(&self, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        steep.kind(ty) == steep.k.name_instance && steep.types.text(steep.atom(ty)) == "::Array"
    }

    /// `array_literal`: a literal a body hands back is worth its tuple.
    pub(crate) fn synthesize_array(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let pair = self.synthesize_array_literal(ctx, node, hint)?;
        if self.is_kind(pair.0, |k| k.tuple)
            || !self
                .source
                .accumulators
                .returned
                .contains(&self.typing.borrow().source_id(node))
        {
            return Ok(pair);
        }
        let tuple = self.literal_operand_type(&pair.1, Some(node), pair.0)?;
        if !self.is_kind(tuple, |k| k.tuple) {
            return Ok(pair);
        }
        if let Some(hint) = hint {
            if self.check_relation(&pair.1, tuple, hint)?.failure() {
                return Ok(pair);
            }
        }
        self.typing.borrow_mut().add_typing(node, tuple);
        Ok((tuple, pair.1))
    }

    /// `synthesize_array_literal`.
    fn synthesize_array_literal(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let children = elements(node);
        if children.is_empty() {
            let any = self.base_of(|k| k.any);
            let array = self.array_of(any);
            let ty = match hint {
                Some(hint) => {
                    if !self.untyped(hint) && self.check_relation(ctx, array, hint)?.success() {
                        match self.builder.factory.unwrap_optional(hint)? {
                            Some(unwrapped) => unwrapped,
                            None => self.base_of(|k| k.bot),
                        }
                    } else {
                        array
                    }
                }
                None => {
                    self.typing
                        .borrow_mut()
                        .add_error("Ruby::UnannotatedEmptyCollection", node);
                    array
                }
            };
            self.typing.borrow_mut().add_typing(node, ty);
            return Ok((ty, ctx.clone()));
        }
        if let Some(hint) = hint {
            let mut tuples = self.select_flatten_types(hint, |c, t| c.is_kind(t, |k| k.tuple))?;
            if tuples.is_empty() {
                if let Some(converted) = self.try_convert(ctx, hint, "to_ary")? {
                    tuples =
                        self.select_flatten_types(converted, |c, t| c.is_kind(t, |k| k.tuple))?;
                }
            }
            let mut fallback = None;
            for tuple in tuples {
                self.typing.borrow_mut().new_child();
                let result = self.try_tuple_type(ctx, node, Some(tuple));
                let layer = self.typing.borrow_mut().take_child();
                let Some(pair) = result? else { continue };
                if self.check_relation(&pair.1, pair.0, tuple)?.success() {
                    self.typing.borrow_mut().merge(layer);
                    return Ok(pair);
                }
                if fallback.is_none() {
                    self.typing.borrow_mut().merge(layer);
                    fallback = Some(pair);
                }
            }
            if let Some(pair) = fallback {
                return Ok(pair);
            }

            let arrays = self.select_flatten_types(hint, Self::is_array_instance)?;
            for array in arrays {
                self.typing.borrow_mut().new_child();
                let result = self.try_array_type(ctx, node, Some(array));
                let layer = self.typing.borrow_mut().take_child();
                let pair = result?;
                if self.check_relation(&pair.1, pair.0, hint)?.success() {
                    self.typing.borrow_mut().merge(layer);
                    return Ok(pair);
                }
            }
        }
        self.try_array_type(ctx, node, None)
    }

    /// `try_tuple_type`: `None` where a splat spreads a value whose `to_a`
    /// is not a tuple.
    pub(crate) fn try_tuple_type(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Option<Pair>> {
        let hints: Vec<TypeId> = hint
            .map(|h| self.builder.factory.steep.kids(h).to_vec())
            .unwrap_or_default();
        let mut constr = ctx.clone();
        let mut types = Vec::new();
        for (index, child) in elements(node).into_iter().enumerate() {
            if child.kind == "splat" {
                let value = child.node(0).ok_or("a splat's value")?;
                let (ty, next) = self.synthesize(&constr, value, None, false)?;
                constr = next;
                self.typing.borrow_mut().add_typing(child, ty);
                match self.try_convert(&constr, ty, "to_a")? {
                    Some(converted) if self.is_kind(converted, |k| k.tuple) => {
                        types.extend(self.builder.factory.steep.kids(converted).to_vec());
                    }
                    Some(_) => return Ok(None),
                    None => types.push(ty),
                }
                continue;
            }
            let (ty, next) = self.synthesize(&constr, child, hints.get(index).copied(), false)?;
            constr = next;
            types.push(ty);
        }
        let k = self.builder.factory.steep.k.tuple;
        let tuple = self.builder.factory.steep.intern(k, "", &types);
        self.typing.borrow_mut().add_typing(node, tuple);
        Ok(Some((tuple, constr)))
    }

    /// `try_array_type`.
    fn try_array_type(&mut self, ctx: &Context, node: &Tree, hint: Option<TypeId>) -> Res<Pair> {
        let element_hint = hint.and_then(|h| self.builder.factory.steep.kids(h).first().copied());
        let mut constr = ctx.clone();
        let mut types = Vec::new();
        for child in elements(node) {
            if child.kind == "splat" {
                let value = child.node(0).ok_or("a splat's value")?;
                let (ty, next) = self.synthesize(&constr, value, hint, false)?;
                constr = next;
                let ty = self.try_convert(&constr, ty, "to_a")?.unwrap_or(ty);
                if Self::is_array_instance(self, ty) {
                    types.push(self.builder.factory.steep.kids(ty)[0]);
                } else if self.is_kind(ty, |k| k.tuple) {
                    types.extend(self.builder.factory.steep.kids(ty).to_vec());
                } else {
                    let expanded = self.builder.factory.deep_expand_alias(ty)?.unwrap_or(ty);
                    let mut members = Vec::new();
                    crate::blocks::flatten_union(
                        &self.builder.factory.steep,
                        expanded,
                        &mut members,
                    );
                    for member in members {
                        if Self::is_array_instance(self, member) {
                            types.extend(self.builder.factory.steep.kids(member).to_vec());
                        } else {
                            types.push(member);
                        }
                    }
                }
                continue;
            }
            let (ty, next) = self.synthesize(&constr, child, element_hint, false)?;
            constr = next;
            types.push(ty);
        }
        let element = self.builder.factory.steep.union(&types);
        let array = self.array_of(element);
        self.typing.borrow_mut().add_typing(node, array);
        Ok((array, constr))
    }
}

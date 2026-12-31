//! Multiple assignment: `type_masgn`.

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::construction::{Construction, Context, Pair};
use crate::logic::expand_assignments;

fn sym(child: Option<&Child>) -> Option<String> {
    match child {
        Some(Child::Sym(name)) => Some(String::from_utf8_lossy(name).into_owned()),
        _ => None,
    }
}

fn targets(mlhs: &Tree) -> impl Iterator<Item = &Tree> {
    mlhs.children.iter().filter_map(|c| match c {
        Child::Node(t) => Some(t),
        _ => None,
    })
}

impl Construction<'_, '_> {
    /// `when :masgn`.
    pub(crate) fn synthesize_masgn(&mut self, ctx: &Context, node: &Tree) -> Res<Pair> {
        let lhs = node.node(0).ok_or("masgn targets")?;
        let rhs = node.node(1).ok_or("masgn value")?;
        let hint = self.hint_for_mlhs(ctx, lhs);
        let (rhs_type, lhs_ctx) = self.try_tuple_type_of(ctx, rhs, hint)?;
        let rhs_type = self
            .builder
            .factory
            .deep_expand_alias(rhs_type)?
            .unwrap_or(rhs_type);

        let mut members = Vec::new();
        crate::blocks::flatten_union(&self.builder.factory.steep, rhs_type, &mut members);
        let (falsys, truthys): (Vec<TypeId>, Vec<TypeId>) = members.into_iter().partition(|&t| {
            self.is_kind(t, |k| k.nil)
                || (self.is_kind(t, |k| k.literal) && self.atom_text(t) == "b:false")
        });
        let mut truthy = self.union_type_unify(ctx, &truthys)?;
        if self.is_kind(truthy, |k| k.union) {
            if let Some(tuple) = self.union_of_tuple_to_tuple_of_union(ctx, truthy)? {
                truthy = tuple;
            }
        }
        let optional = !falsys.is_empty();

        let arrayish = self.is_kind(truthy, |k| k.tuple)
            || self.is_array_instance(truthy)
            || self.untyped(truthy);
        let assigned_type = if arrayish {
            truthy
        } else {
            match self.try_convert(ctx, truthy, "to_ary")? {
                Some(converted) => converted,
                None => match self.try_convert(ctx, truthy, "to_a")? {
                    Some(converted) => converted,
                    None => {
                        let k = self.builder.factory.steep.k.tuple;
                        self.builder.factory.steep.intern(k, "", &[truthy])
                    }
                },
            }
        };
        let constr = match self.type_masgn_type(&lhs_ctx, lhs, assigned_type, optional)? {
            Some(constr) => constr,
            None => {
                let returned = if arrayish {
                    self.base_of(|k| k.bot)
                } else {
                    assigned_type
                };
                let note = crate::construction::Note::says(format!(
                    "Cannot convert `{}` to Array or tuple (`#to_ary` returns `{}`)",
                    self.type_s(rhs_type),
                    self.type_s(returned)
                ));
                self.typing.borrow_mut().add_noted_error(
                    "Ruby::MultipleAssignmentConversionError",
                    rhs,
                    note,
                );
                self.assign_untyped(&lhs_ctx, lhs)?
            }
        };
        let constr = self.entered_self_assigned_together(constr, node)?;
        self.typing.borrow_mut().add_typing(node, truthy);
        Ok((truthy, constr))
    }

    /// `MultipleAssignment#hint_for_mlhs`.
    fn hint_for_mlhs(&mut self, ctx: &Context, mlhs: &Tree) -> Option<TypeId> {
        match mlhs.kind {
            "mlhs" => {
                let mut types = Vec::new();
                for target in targets(mlhs) {
                    types.push(self.hint_for_mlhs(ctx, target)?);
                }
                let k = self.builder.factory.steep.k.tuple;
                Some(self.builder.factory.steep.intern(k, "", &types))
            }
            "lvasgn" | "ivasgn" | "gvasgn" => {
                let any = self.base_of(|k| k.any);
                let name = sym(mlhs.children.first())?;
                if name == "__any__" || name == "__skip__" {
                    return Some(any);
                }
                let known = match mlhs.kind {
                    "gvasgn" => self.global_type(&name),
                    _ => ctx.env.name(&name),
                };
                Some(known.unwrap_or(any))
            }
            _ => None,
        }
    }

    /// `try_tuple_type!`: an array literal as a tuple where the hint allows
    /// one.
    pub(crate) fn try_tuple_type_of(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        if node.kind == "array" {
            if let [Child::Node(splat)] = node.children.as_slice() {
                if splat.kind == "splat" {
                    let value = splat.node(0).ok_or("a splat's value")?;
                    let (ty, constr) = self.try_tuple_type_of(ctx, value, hint)?;
                    let any = self.base_of(|k| k.any);
                    let mut typing = self.typing.borrow_mut();
                    typing.add_typing(splat, any);
                    typing.add_typing(node, ty);
                    return Ok((ty, constr));
                }
            }
            if hint.is_none_or(|h| self.is_kind(h, |k| k.tuple)) {
                self.typing.borrow_mut().new_child();
                let result = self.try_tuple_type(ctx, node, hint);
                let layer = self.typing.borrow_mut().take_child();
                if let Some(pair) = result? {
                    self.typing.borrow_mut().merge(layer);
                    return Ok(pair);
                }
            }
        }
        self.synthesize(ctx, node, hint, false)
    }

    /// `union_of_tuple_to_tuple_of_union`.
    pub(crate) fn union_of_tuple_to_tuple_of_union(
        &mut self,
        ctx: &Context,
        union: TypeId,
    ) -> Res<Option<TypeId>> {
        let tuples = self.builder.factory.steep.kids(union).to_vec();
        if !tuples.iter().all(|&t| self.is_kind(t, |k| k.tuple)) {
            return Ok(None);
        }
        let rows: Vec<Vec<TypeId>> = tuples
            .iter()
            .map(|&t| self.builder.factory.steep.kids(t).to_vec())
            .collect();
        let width = rows.iter().map(Vec::len).max().unwrap_or(0);
        let nil = self.base_of(|k| k.nil);
        let mut columns = Vec::new();
        for index in 0..width {
            let column: Vec<TypeId> = rows
                .iter()
                .map(|row| row.get(index).copied().unwrap_or(nil))
                .collect();
            columns.push(self.union_type_unify(ctx, &column)?);
        }
        let k = self.builder.factory.steep.k.tuple;
        Ok(Some(self.builder.factory.steep.intern(k, "", &columns)))
    }

    /// `type_masgn_type`: `None` where the value does not spread over the
    /// targets.
    fn type_masgn_type(
        &mut self,
        ctx: &Context,
        mlhs: &Tree,
        rhs_type: TypeId,
        optional: bool,
    ) -> Res<Option<Context>> {
        let Some(assignments) = expand_assignments(&mut self.builder.factory.steep, mlhs, rhs_type)
        else {
            return Ok(None);
        };
        let mut constr = ctx.clone();
        for (node, ty) in assignments {
            let ty = if optional {
                let nil = self.base_of(|k| k.nil);
                self.builder.factory.steep.union(&[ty, nil])
            } else {
                ty
            };
            let target = if node.kind == "splat" {
                match node.node(0) {
                    Some(target) => target,
                    None => continue,
                }
            } else {
                node
            };
            constr = match target.kind {
                "lvasgn" => self.lvasgn_typed(&constr, target, ty)?.1,
                "ivasgn" => {
                    let name = sym(target.children.first()).ok_or("ivar name")?;
                    self.ivasgn(&constr, target, &name, ty)?.1
                }
                "gvasgn" => self.gvasgn(constr, target, ty)?.1,
                "mlhs" => match self.type_masgn_type(&constr, target, ty, optional)? {
                    Some(constr) => constr,
                    None => return Ok(None),
                },
                _ => {
                    let constr = self.synthesize_children(&constr, target)?;
                    let any = self.base_of(|k| k.any);
                    self.typing.borrow_mut().add_typing(target, any);
                    constr
                }
            };
            if node.kind == "splat" {
                self.typing.borrow_mut().add_typing(node, ty);
            }
        }
        Ok(Some(constr))
    }

    /// The targets typed `untyped`, where the value did not spread.
    fn assign_untyped(&mut self, ctx: &Context, lhs: &Tree) -> Res<Context> {
        let mut nodes = Vec::new();
        crate::constructor_bindings::helpers::each_node(lhs, &mut |node| nodes.push(node));
        let any = self.base_of(|k| k.any);
        let mut constr = ctx.clone();
        for target in nodes.into_iter().skip(1) {
            constr = match target.kind {
                "lvasgn" => self.lvasgn_typed(&constr, target, any)?.1,
                "ivasgn" => {
                    let name = sym(target.children.first()).ok_or("ivar name")?;
                    self.ivasgn(&constr, target, &name, any)?.1
                }
                "gvasgn" => self.gvasgn(constr, target, any)?.1,
                _ => {
                    self.typing.borrow_mut().add_typing(target, any);
                    constr
                }
            };
        }
        Ok(constr)
    }

    /// `lvasgn(node, type)`: a target assigned a type, not a value.
    pub(crate) fn lvasgn_typed(&mut self, ctx: &Context, node: &Tree, ty: TypeId) -> Res<Pair> {
        let name = sym(node.children.first()).ok_or("local name")?;
        if self.cast_lvar(&name) {
            let any = self.base_of(|k| k.any);
            self.typing.borrow_mut().add_typing(node, any);
            return Ok((any, ctx.clone()));
        }
        let enforced = ctx.env.locals.get(&name).and_then(|entry| entry.1);
        let mut ty = ty;
        if let Some(enforced) = enforced {
            let result = self.check_relation(ctx, ty, enforced)?;
            if result.failure() {
                let note = self.mismatch(
                    "Ruby::IncompatibleAssignment",
                    node,
                    enforced,
                    ty,
                    None,
                    &result,
                );
                self.typing.borrow_mut().add_noted_error(
                    "Ruby::IncompatibleAssignment",
                    node,
                    note,
                );
                ty = enforced;
            }
        }
        let env = ctx.env.assign_local_variable(&name, ty, enforced);
        self.typing.borrow_mut().add_typing(node, ty);
        Ok((ty, ctx.with_env(env)))
    }
}

//! `ObjectStates::EnteredSelf`: what `self` holds in a body checked for
//! its receiver's contents.

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::construction::{sym, CallRecord, Construction, Context, Pair};
use crate::constructor_bindings::registry::INITIALIZERS;
use crate::constructor_bindings::Sym;
use crate::local_assignments::nodes;

impl Construction<'_, '_> {
    /// The ivars of `self` a call made in this body hands on: those the
    /// body was entered with, as they stand, and the ones whose state the
    /// env knows (`ObjectStates.call_ivars` before the memos).
    pub(crate) fn entered_self_ivars(&mut self, ctx: &Context) -> Vec<(String, TypeId)> {
        let held = self.self_ivars(ctx);
        let entered = ctx
            .method
            .as_ref()
            .and_then(|method| self.specialization_arguments(method.def_node()));
        let Some(entered) = entered else {
            return held;
        };
        let mut ivars = self.exit_left_values(&ctx.env, &entered);
        for (ivar, ty) in held {
            match ivars.iter_mut().find(|(known, _)| *known == ivar) {
                Some(known) => known.1 = ty,
                None => ivars.push((ivar, ty)),
            }
        }
        ivars
    }

    /// `self` as a call made on another object hands it on, with the ivars
    /// that hold whoever else holds it. `None` while it is being built, when
    /// its ivars are yet to be set, and where its class may be a subclass.
    pub(crate) fn handed_self(
        &mut self,
        ctx: &Context,
        call: &CallRecord,
        node: &Tree,
    ) -> Res<Option<TypeId>> {
        let Some(method) = &ctx.method else {
            return Ok(None);
        };
        if !hands_self(node) || self.may_be_building(&method.name) {
            return Ok(None);
        }
        let Some(self_type) = self.instance_handing_itself(node, call, Some(ctx.self_type()))
        else {
            return Ok(None);
        };
        if self.exact_self(ctx).is_none() && self.runs_subclass_bodies(self_type) {
            return Ok(None);
        }
        let ivars = self.entered_self_ivars(ctx);
        let steep = &mut self.builder.factory.steep;
        let state = crate::types::object_state(steep, self_type, None, ivars);
        let held = self.settled_throughout(ctx, state)?;
        Ok((held != self_type).then_some(held))
    }

    /// `settled`, for the objects its ivars hold too.
    fn settled_throughout(&mut self, ctx: &Context, ty: TypeId) -> Res<TypeId> {
        let settled = self.settled(ctx, ty)?;
        let steep = &self.builder.factory.steep;
        if steep.kind(settled) == steep.k.union {
            let mut members = Vec::new();
            for member in steep.kids(settled).to_vec() {
                members.push(self.settled_throughout(ctx, member)?);
            }
            return Ok(self.builder.factory.steep.union(&members));
        }
        if steep.kind(settled) != steep.k.object_state {
            return Ok(settled);
        }
        let back = steep.kids(settled)[0];
        let mut ivars = Vec::new();
        for (ivar, value) in crate::types::state_ivars(steep, settled) {
            ivars.push((ivar, self.settled_throughout(ctx, value)?));
        }
        let steep = &mut self.builder.factory.steep;
        Ok(crate::types::object_state(steep, back, None, ivars))
    }

    fn may_be_building(&self, method: &str) -> bool {
        INITIALIZERS.contains(&method) || self.bindings.borrow().initializing(&Sym::new(method))
    }

    /// `EnteredSelf.assigned`: an ivar of a body checked under its
    /// receiver's contents holds the value assigned as written.
    pub(crate) fn entered_self_assigned(
        &mut self,
        pair: Pair,
        ivar: &str,
        value: &Tree,
    ) -> Res<Pair> {
        let Some(method) = pair.1.method.clone() else {
            return Ok(pair);
        };
        if self.specialization_arguments(method.def_node()).is_none() {
            return Ok(pair);
        }
        let mut value = value;
        if value.kind == "lvasgn" {
            let local = sym(value.children.first()).unwrap_or_default();
            let analyses = self.analyses(&method);
            if analyses.held_locals.linked_ivar(&local) == Some(ivar) {
                value = value.node(1).ok_or("an assigned value")?;
            }
        }
        let def_node = method.def_node();
        let operand = match self.site_written_record(value, None)? {
            Some(record) => record,
            None => match self
                .entered_handed_value(&pair.1, def_node, value)?
                .or_else(|| self.site_written_array(value))
            {
                Some(array) => array,
                None => self.literal_operand_type(&pair.1, Some(value), pair.0)?,
            },
        };
        if !self.state_value(operand) {
            return Ok(pair);
        }
        let env = pair
            .1
            .env
            .refine_types(&[], &[(ivar.to_string(), operand)], &[]);
        Ok((pair.0, pair.1.with_env(env)))
    }

    /// `EnteredSelf.handed_value`: what a local held where a statement of
    /// the method's own straight line assigned it to the ivar, where nothing
    /// names it afterwards.
    fn entered_handed_value(
        &mut self,
        ctx: &Context,
        def_node: &Tree,
        value: &Tree,
    ) -> Res<Option<TypeId>> {
        if value.kind != "lvar" {
            return Ok(None);
        }
        let Some(elements) = self
            .source
            .accumulators
            .at_args
            .get(&(value as *const Tree))
            .cloned()
        else {
            return Ok(None);
        };
        let body = crate::exits::pair_body(def_node);
        let statements: Vec<&Tree> = match body {
            Some(body) if body.kind == "begin" => crate::local_assignments::nodes(body).collect(),
            Some(body) => vec![body],
            None => Vec::new(),
        };
        let assigned = statements.iter().any(|statement| {
            statement.kind == "ivasgn"
                && statement
                    .node(1)
                    .is_some_and(|rhs| std::ptr::eq(rhs, value))
        });
        if !assigned || crate::local_assignments::mentions_after(body, value) {
            return Ok(None);
        }
        let Some(types) = self.contents_types(ctx, &elements, None)? else {
            return Ok(None);
        };
        let steep = &mut self.builder.factory.steep;
        Ok(Some(steep.intern(steep.k.tuple, "", &types)))
    }

    /// `EnteredSelf.assigned_together`: `@a, @b = x, y` leaves each ivar
    /// holding what `@a = x` would.
    pub(crate) fn entered_self_assigned_together(
        &mut self,
        ctx: Context,
        node: &Tree,
    ) -> Res<Context> {
        let (Some(targets), Some(values)) = (node.node(0), node.node(1)) else {
            return Ok(ctx);
        };
        let targets: Vec<&Tree> = crate::local_assignments::nodes(targets).collect();
        if values.kind != "array" {
            return Ok(ctx);
        }
        let values: Vec<&Tree> = crate::local_assignments::nodes(values).collect();
        if values.len() != targets.len() || targets.iter().chain(&values).any(|n| n.kind == "splat")
        {
            return Ok(ctx);
        }
        let mut current = ctx;
        for (target, value) in targets.iter().zip(&values) {
            if target.kind != "ivasgn" {
                continue;
            }
            let Some(ty) = self.typing.borrow().type_of(value) else {
                continue;
            };
            let name = sym(target.children.first()).unwrap_or_default();
            current = self.entered_self_assigned((ty, current), &name, value)?.1;
        }
        Ok(current)
    }
}

/// Whether `self` is written among the arguments of the call at `node`.
fn hands_self(node: &Tree) -> bool {
    let node = if node.kind == "block" {
        node.node(0).unwrap_or(node)
    } else {
        node
    };
    node.children.iter().skip(1).any(|child| {
        matches!(child, Child::Node(argument)
            if argument.kind == "self"
                || (argument.kind == "kwargs"
                    && nodes(argument).any(|pair| pair.node(1).is_some_and(|v| v.kind == "self"))))
    })
}

//! `ObjectStates::LinkedIvar`: one hash under a local and an ivar of
//! `self`, assigned in one statement (`HeldLocals#linked_ivar`), in a body
//! checked for its receiver's contents. A write through either name refines
//! both while they hold the same contents.

use steep_syntax::Tree;
use steep_types::TypeId;

use crate::construction::{sym, Construction, Context};

impl Construction<'_, '_> {
    fn linked_specialized(&self, ctx: &Context) -> bool {
        ctx.method
            .as_ref()
            .is_some_and(|method| self.specialization_arguments(method.def_node()).is_some())
    }

    /// `LinkedIvar.ivar_of`.
    pub(crate) fn linked_ivar_of(&mut self, ctx: &Context, name: &str) -> Option<String> {
        if !self.linked_specialized(ctx) {
            return None;
        }
        let method = ctx.method.clone()?;
        self.analyses(&method)
            .held_locals
            .linked_ivar(name)
            .map(str::to_string)
    }

    /// `LinkedIvar.local_of`.
    pub(crate) fn linked_local_of(&mut self, ctx: &Context, ivar: &str) -> Option<String> {
        if !self.linked_specialized(ctx) {
            return None;
        }
        let method = ctx.method.clone()?;
        self.analyses(&method)
            .held_locals
            .linked_local(ivar)
            .map(str::to_string)
    }

    /// `LinkedIvar.value?`: `node` is the value a linked local is assigned.
    pub(crate) fn linked_value(&mut self, ctx: &Context, node: &Tree) -> bool {
        if !self.linked_specialized(ctx) {
            return false;
        }
        let Some(method) = ctx.method.clone() else {
            return false;
        };
        self.analyses(&method).held_locals.linked_value(node)
    }

    /// `LinkedIvar.refined`: the name linked to `receiver`, which held
    /// `current`, holding `ty` too.
    pub(crate) fn linked_refined(
        &mut self,
        ctx: Context,
        receiver: &Tree,
        current: Option<TypeId>,
        ty: TypeId,
    ) -> Context {
        let Some(name) = sym(receiver.children.first()) else {
            return ctx;
        };
        if receiver.kind == "lvar" {
            let Some(ivar) = self.linked_ivar_of(&ctx, &name) else {
                return ctx;
            };
            if ctx.env.ivars.get(&ivar).copied() != current {
                return ctx;
            }
            let env = ctx.env.refine_types(&[], &[(ivar, ty)], &[]);
            return ctx.with_env(env);
        }
        match self.linked_local_of(&ctx, &name) {
            Some(local) if ctx.env.name(&local) == current => {
                crate::object_states::refine_local(ctx, &local, ty, &mut self.builder.factory.steep)
            }
            _ => ctx,
        }
    }

    /// `LinkedIvar.reconciled`: where the local `name` is read, if the
    /// ivar linked to it no longer holds what it does, both as unknown.
    pub(crate) fn linked_reconciled(&mut self, ctx: Context, name: &str) -> Context {
        let Some(ivar) = self.linked_ivar_of(&ctx, name) else {
            return ctx;
        };
        let Some(local) = ctx.env.name(name) else {
            return ctx;
        };
        if ctx.env.ivars.get(&ivar).copied() == Some(local) || !self.state_value(local) {
            return ctx;
        }
        let unknown = self.untyped_hash();
        let ctx =
            crate::object_states::refine_local(ctx, name, unknown, &mut self.builder.factory.steep);
        let declared = ctx
            .env
            .declared_ivar(&ivar)
            .unwrap_or_else(|| self.base_of(|k| k.any));
        let env = ctx.env.refine_types(&[], &[(ivar, declared)], &[]);
        ctx.with_env(env)
    }
}

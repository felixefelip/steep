//! `HashMutation` on a record a held record keeps under a key: where it may
//! get a second name, what keeps it holds it as its class from there.

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use crate::construction::{Construction, Context, Pair};
use crate::send::Call;

impl Construction<'_, '_> {
    /// `HashMutation.read_ivar`: `@ivar`, one the body was entered with, read
    /// anywhere but as a receiver.
    pub(crate) fn nested_ivar_read(
        &mut self,
        ctx: &Context,
        node: &Tree,
        name: &str,
        ty: TypeId,
    ) -> Pair {
        if !self.nested_in(ty) || !self.entered_ivar(ctx, name) || self.value_received(ctx, node) {
            return self.add_typing(node, ty, ctx.clone());
        }
        let flat = self.flatten(ty);
        let ctx = self.refine_self_ivar(ctx.clone(), name, flat);
        self.add_typing(node, flat, ctx)
    }

    /// `HashMutation.handed_out`: a hash whose record keeps one, read off a
    /// followed holder and taken or returned, comes out with it held as its
    /// class.
    pub(crate) fn nested_handed_out_of_reader(
        &mut self,
        ctx: &Context,
        node: &Tree,
        call: &Call,
        receiver_type: TypeId,
    ) -> Res<TypeId> {
        let ty = call.return_type;
        if !self.is_kind(ty, |k| k.record)
            || !self.nested_in(ty)
            || self.value_received(ctx, node)
            || !self.followed_read(ctx, node, call, receiver_type)?
        {
            return Ok(ty);
        }
        Ok(self.flatten(ty))
    }

    /// `HashMutation.followed_read?`: a reader answering what an object's
    /// state, or an ivar of `self` the body was entered with, holds.
    fn followed_read(
        &mut self,
        ctx: &Context,
        node: &Tree,
        call: &Call,
        receiver_type: TypeId,
    ) -> Res<bool> {
        if node.children.len() != 2 {
            return Ok(false);
        }
        let Some(state) = crate::types::state_in(&self.builder.factory.steep, receiver_type) else {
            return Ok(self
                .self_ivar(ctx, node)?
                .is_some_and(|ivar| self.entered_ivar(ctx, &ivar)));
        };
        let Some(name) = crate::construction::sym(node.children.get(1)) else {
            return Ok(false);
        };
        Ok(self
            .state_reader_ivar(state, call.backing_ivar.clone(), &name)
            .is_some())
    }

    /// `HashMutation.forgotten`: every followed variable here keeping a
    /// record in a record keeping it as its class.
    pub(crate) fn forgotten(&mut self, mut ctx: Context) -> Context {
        let locals: Vec<(String, TypeId)> = ctx
            .env
            .locals
            .iter()
            .map(|(name, (ty, _))| (name.clone(), *ty))
            .collect();
        for (name, ty) in locals {
            let followed = self.followed_local(&ctx, &name);
            let flat = self.forgotten_value(ty, followed);
            ctx = self.refine_local_to(ctx, &name, flat);
        }
        let ivars: Vec<(String, TypeId)> = ctx
            .env
            .ivars
            .iter()
            .map(|(name, ty)| (name.clone(), *ty))
            .collect();
        for (name, ty) in ivars {
            let followed = self.entered_ivar(&ctx, &name);
            let flat = self.forgotten_value(ty, followed);
            if flat != ty {
                ctx = self.refine_self_ivar(ctx, &name, flat);
            }
        }
        ctx
    }

    fn forgotten_value(&mut self, ty: TypeId, followed: bool) -> TypeId {
        if followed {
            self.flatten(ty)
        } else {
            self.flatten_states(ty)
        }
    }

    fn flatten_states(&mut self, ty: TypeId) -> TypeId {
        if self.is_kind(ty, |k| k.object_state) {
            return self.flatten(ty);
        }
        let union = self.is_kind(ty, |k| k.union);
        if !union && !self.is_kind(ty, |k| k.intersection) {
            return ty;
        }
        let members = self.builder.factory.steep.kids(ty).to_vec();
        let flat: Vec<TypeId> = members.iter().map(|&m| self.flatten_states(m)).collect();
        if flat == members {
            ty
        } else if union {
            self.builder.factory.steep.union(&flat)
        } else {
            self.builder.factory.steep.intersection(&flat)
        }
    }

    /// `HashMutation.receiver?`: whether `node`'s value is what a call is
    /// made on.
    fn value_received(&mut self, ctx: &Context, node: &Tree) -> bool {
        ctx.method
            .clone()
            .is_some_and(|method| self.analyses(&method).value_uses.receiver(node))
    }
}

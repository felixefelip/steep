//! `while`, `until` and their `begin … end while` forms.

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use crate::construction::{Construction, Context, Pair};

impl Construction<'_, '_> {
    /// The context a loop's body runs in: every local pinned, and a `break`
    /// handing the loop `hint`.
    fn loop_body_context(
        &mut self,
        ctx: &Context,
        body: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Context> {
        let nil = self.base_of(|k| k.nil);
        let pinned = Context {
            break_context: Some((hint.unwrap_or(nil), None)),
            ..ctx.with_env(ctx.env.pin_locals())
        };
        self.for_branch(&pinned, body)
    }

    /// `when :while, :until`.
    pub(crate) fn synthesize_while(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let cond = node.node(0).ok_or("loop condition")?;
        let widened = self.widen_changed_in_node(ctx, node, &[])?;
        let (_, constr) = self.synthesize(&widened, cond, None, true)?;
        let (truthy, falsy) = self.logic_eval(ctx, &constr.env.clone(), cond, ctx.self_type())?;
        let (body_env, exit_env) = if node.kind == "while" {
            (truthy.env, falsy.env)
        } else {
            (falsy.env, truthy.env)
        };
        let constr = match node.node(1) {
            Some(body) => {
                let entry =
                    self.loop_body_context(&constr.with_env((*body_env).clone()), body, hint)?;
                self.typing.borrow_mut().set_node_cursor(body, &entry);
                let (_, after) = self.synthesize(&entry, body, None, false)?;
                let joined = constr
                    .env
                    .join(&[&exit_env, &after.env], &mut self.builder.factory.steep);
                constr.with_env(joined)
            }
            None => constr.with_env((*exit_env).clone()),
        };
        let nil = self.base_of(|k| k.nil);
        self.typing.borrow_mut().add_typing(node, nil);
        Ok((nil, constr))
    }

    /// `when :while_post, :until_post`.
    pub(crate) fn synthesize_while_post(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let cond = node.node(0).ok_or("loop condition")?;
        let widened = self.widen_changed_in_node(ctx, node, &[])?;
        let (_, cond_ctx) = self.synthesize(&widened, cond, None, false)?;
        let constr = match node.node(1) {
            Some(body) => {
                let entry = self.loop_body_context(&cond_ctx, body, hint)?;
                self.typing.borrow_mut().set_node_cursor(body, &entry);
                let (_, after) = self.synthesize(&entry, body, None, false)?;
                let joined = cond_ctx.env.join(
                    &[&cond_ctx.env, &after.env],
                    &mut self.builder.factory.steep,
                );
                cond_ctx.with_env(joined)
            }
            None => cond_ctx,
        };
        let nil = self.base_of(|k| k.nil);
        self.typing.borrow_mut().add_typing(node, nil);
        Ok((nil, constr))
    }
}

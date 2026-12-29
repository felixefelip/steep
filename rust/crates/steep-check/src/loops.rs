//! `while`, `until` and their `begin … end while` forms.

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::construction::{Construction, Context, Note, Pair};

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

    /// `when :for`.
    pub(crate) fn synthesize_for(&mut self, ctx: &Context, node: &Tree) -> Res<Pair> {
        let target = node.node(0).ok_or("loop variable")?;
        let collection = node.node(1).ok_or("loop collection")?;
        let (collection_type, collected) = self.synthesize(ctx, collection, None, false)?;
        let collection_type = if self.is_kind(collection_type, |k| k.self_type) {
            ctx.self_type()
        } else {
            collection_type
        };
        let element = if self.untyped(collection_type) {
            Some(self.base_of(|k| k.any))
        } else {
            self.each_element(ctx, collection_type)?
        };
        let Some(element) = element else {
            return self.for_without_each(&collected, node, collection_type);
        };
        let constr = match node.node(2) {
            Some(body) => {
                let name = local_name(target)?;
                let widened = self.widen_changed_in_node(&collected, body, &[])?;
                let assigned = widened.env.assign_local_variables_pub(&[(name, element)]);
                let entry = widened.with_env(assigned.pin_locals());
                self.typing.borrow_mut().set_body_cursor(node, &entry);
                let (_, after) = self.synthesize(&entry, body, None, false)?;
                let joined = widened.env.join(
                    &[&collected.env, &after.env],
                    &mut self.builder.factory.steep,
                );
                widened.with_env(joined)
            }
            None => ctx.clone(),
        };
        self.typing.borrow_mut().add_typing(node, collection_type);
        Ok((collection_type, constr))
    }

    /// What `each` hands its block first: `untyped` for a block it says
    /// nothing of, `None` where no overload takes one.
    fn each_element(&mut self, ctx: &Context, collection_type: TypeId) -> Res<Option<TypeId>> {
        let Some(shape) = self.calculate_interface(ctx, collection_type, true)? else {
            return Ok(None);
        };
        let Some(entry) = self.builder.entry(&shape.methods, "each")? else {
            return Ok(None);
        };
        let any = self.base_of(|k| k.any);
        let steep = &self.builder.factory.steep;
        Ok(entry.overloads.iter().find_map(|overload| {
            let block = steep.read_method_type(overload.method_type).block?;
            match block.function.params {
                Some(params) => params.positionals.first().map(|&(_, ty)| ty),
                None => Some(any),
            }
        }))
    }

    fn for_without_each(
        &mut self,
        ctx: &Context,
        node: &Tree,
        collection_type: TypeId,
    ) -> Res<Pair> {
        let mut constr = ctx.clone();
        for index in [0, 2] {
            if let Some(child) = node.node(index) {
                constr = self.synthesize(&constr, child, None, false)?.1;
            }
        }
        let note = Note::says(format!(
            "Type `{}` does not have method `each`",
            self.type_s(collection_type)
        ));
        let any = self.base_of(|k| k.any);
        let mut typing = self.typing.borrow_mut();
        typing.add_noted_error("Ruby::NoMethod", node, note);
        typing.add_typing(node, any);
        Ok((any, constr))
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

/// `local_variable_name!` of what a `for` assigns.
fn local_name(target: &Tree) -> Res<String> {
    match target.children.first() {
        Some(Child::Sym(name)) if target.kind == "lvasgn" => {
            Ok(String::from_utf8_lossy(name).into_owned())
        }
        Some(Child::Sym(name)) => Err(format!(
            "{} is not a local variable",
            String::from_utf8_lossy(name)
        )),
        _ => Err("a `for` of several variables".to_string()),
    }
}

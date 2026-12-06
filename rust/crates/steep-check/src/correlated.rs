//! `try_correlated_paths`: a call whose receiver is a union, each branch of
//! which the module self types sidecar declares to travel with a `self` of
//! its own, checked one branch at a time with that `self`.

use std::rc::Rc;

use steep_syntax::Tree;
use steep_types::TypeId;

use crate::blocks::BlockCall;
use steep_rbs::definition::Res;

use crate::construction::{sym, Construction, Context, Pair};

/// `normalize_declared_type`: the root `::` the sidecar does not write.
fn normalize(text: &str) -> String {
    let text = text.strip_prefix("::").unwrap_or(text);
    match text.strip_prefix("singleton(::") {
        Some(rest) => format!("singleton({rest}"),
        None => text.to_string(),
    }
}

impl Construction<'_, '_> {
    /// The pair of the call checked per branch, or `None` where the paths do
    /// not apply or a branch does not check.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn try_correlated_paths(
        &mut self,
        ctx: &Context,
        node: &Tree,
        receiver: &Tree,
        receiver_type: TypeId,
        method_name: &str,
        arguments: &[&Tree],
        block: Option<BlockCall<'_>>,
        hint: Option<TypeId>,
        private: bool,
    ) -> Res<Option<Pair>> {
        if !self.is_kind(receiver_type, |k| k.union) {
            return Ok(None);
        }
        let Some(selves) = self.correlated_branch_selves(ctx, receiver, receiver_type) else {
            return Ok(None);
        };
        let mut results = Vec::new();
        for (branch, self_type) in selves {
            let mut constr = ctx.clone();
            constr.env = Rc::new(constr.env.with_refined_self(self_type));
            self.typing.borrow_mut().new_child();
            let pair = self.correlated_branch(
                &constr,
                node,
                receiver,
                branch,
                method_name,
                arguments,
                block,
                hint,
                private,
            );
            let layer = self.typing.borrow_mut().take_child();
            match pair? {
                Some(pair) if layer.errors_empty() => results.push((pair, layer)),
                _ => return Ok(None),
            }
        }
        let types: Vec<TypeId> = results.iter().map(|((ty, _), _)| *ty).collect();
        let Some(((_, ctx_after), mut base)) = results.pop() else {
            return Ok(None);
        };
        let others: Vec<_> = results.into_iter().map(|(_, layer)| layer).collect();
        base.join_branches(&others, &mut self.builder.factory.steep);
        self.typing.borrow_mut().merge(base);
        let mut constr = ctx_after;
        let mut env = (*constr.env).clone();
        env.refined_self = ctx.env.refined_self;
        constr.env = Rc::new(env);
        let ty = self.builder.factory.steep.union(&types);
        Ok(Some((ty, constr)))
    }

    #[allow(clippy::too_many_arguments)]
    fn correlated_branch(
        &mut self,
        ctx: &Context,
        node: &Tree,
        receiver: &Tree,
        branch: TypeId,
        method_name: &str,
        arguments: &[&Tree],
        block: Option<BlockCall<'_>>,
        hint: Option<TypeId>,
        private: bool,
    ) -> Res<Option<Pair>> {
        let Some(shape) = self.calculate_interface(ctx, branch, private)? else {
            return Ok(None);
        };
        let Some(entry) = self.builder.entry(&shape.methods, method_name)? else {
            return Ok(None);
        };
        let pair = self.type_send_interface(
            ctx,
            node,
            &entry,
            shape.ty,
            Some(receiver),
            branch,
            method_name,
            arguments,
            block,
            hint,
        )?;
        Ok(Some(pair))
    }

    /// `correlated_branch_selves`: each branch of the receiver and the
    /// `self` its declared path travels with, where the receiver reads the
    /// parameter the paths name and every branch has one.
    fn correlated_branch_selves(
        &mut self,
        ctx: &Context,
        receiver: &Tree,
        receiver_type: TypeId,
    ) -> Option<Vec<(TypeId, TypeId)>> {
        let paths = self.declared_paths(ctx)?;
        if receiver.kind != "lvar" {
            return None;
        }
        let parameter = sym(receiver.children.first())?;
        let branches = self.builder.factory.steep.kids(receiver_type).to_vec();
        let mut selves = Vec::new();
        for branch in branches {
            let wanted = normalize(&crate::type_text::to_s(&self.builder.factory.steep, branch));
            let path = paths.iter().find(|path| {
                let declared = path
                    .when
                    .iter()
                    .find(|(name, _)| *name == parameter)
                    .map_or("", |(_, ty)| ty.as_str());
                normalize(declared) == wanted
            })?;
            let self_type = self.sidecar_type(&path.self_type)?;
            selves.push((branch, self_type));
        }
        (!selves.is_empty()).then_some(selves)
    }

    /// `declared_paths`: the paths the sidecar declares for the method being
    /// checked, under the file, the enclosing module and the method.
    fn declared_paths(
        &mut self,
        ctx: &Context,
    ) -> Option<Vec<crate::module_self_types::DeclaredPath>> {
        let entry = self.source.module_self_types.as_ref()?;
        let method = ctx.method.as_ref()?.name.clone();
        let module_type = crate::type_text::to_s(&self.builder.factory.steep, ctx.module_type?);
        let module_name = module_type
            .strip_prefix("singleton(")
            .unwrap_or(&module_type);
        let module_name = module_name.strip_suffix(')').unwrap_or(module_name);
        crate::module_self_types::paths_of(entry, module_name, &method)
    }
}

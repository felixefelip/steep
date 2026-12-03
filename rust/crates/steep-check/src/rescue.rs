//! `rescue`, `resbody` and `ensure`.

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::construction::{Construction, Context, Pair, UNSUPPORTED};
use crate::type_env::TypeEnv;

/// `ReflectionIntrinsics::RAISING_KEYS` and `CONST_GET_KEY`: the calls
/// `NameErrors.of_call` can tell raise or resolve.
const NAME_ERROR_KEYS: &[&str] = &[
    "::Module#instance_method",
    "::Module#public_instance_method",
    "::Module#const_get",
];

fn sym(child: Option<&Child>) -> Option<String> {
    match child {
        Some(Child::Sym(name)) => Some(String::from_utf8_lossy(name).into_owned()),
        _ => None,
    }
}

impl Construction<'_, '_> {
    /// `when :rescue`.
    pub(crate) fn synthesize_rescue(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let last = node.children.len().saturating_sub(1);
        let body = node.node(0);
        let resbodies: Vec<&Tree> = (1..last).filter_map(|i| node.node(i)).collect();
        let else_node = node.node(last).filter(|_| last > 0);

        let body_pair = match body {
            Some(body) => Some(self.synthesize(ctx, body, hint, false)?),
            None => None,
        };
        let body_ctx = match &body_pair {
            Some((_, after)) => {
                let joined = ctx
                    .env
                    .join(&[&ctx.env, &after.env], &mut self.builder.factory.steep);
                ctx.with_env(joined)
            }
            None => ctx.clone(),
        };

        let mut resbody_pairs = Vec::new();
        for resbody in &resbodies {
            resbody_pairs.push(self.synthesize_rescue_clause(ctx, &body_ctx, resbody, hint)?);
        }
        let bot = self.base_of(|k| k.bot);
        let mut reached = Vec::new();
        for pair in resbody_pairs {
            if self.check_relation(ctx, pair.0, bot)?.failure() {
                reached.push(pair);
            }
        }

        if let (Some(body), Some(_)) = (body, &body_pair) {
            self.reject_name_error_reflection(body)?;
        }

        let resbody_types: Vec<TypeId> = reached.iter().map(|p| p.0).collect();
        let resbody_envs: Vec<&TypeEnv> = reached.iter().map(|p| &*p.1.env).collect();
        let else_ctx = body_pair.as_ref().map_or(ctx, |p| &p.1).clone();

        let (ty, constr) = if let Some(else_node) = else_node {
            let branch = self.for_branch(&else_ctx, else_node)?;
            let (else_type, after) = self.synthesize(&branch, else_node, hint, false)?;
            let mut envs = resbody_envs.clone();
            envs.push(&after.env);
            let joined = after.env.join(&envs, &mut self.builder.factory.steep);
            let mut types = vec![else_type];
            types.extend(&resbody_types);
            (
                self.builder.factory.steep.union(&types),
                after.with_env(joined),
            )
        } else if resbody_types.is_empty() {
            match body_pair {
                Some((ty, after)) => (ty, after),
                None => (self.base_of(|k| k.nil), ctx.clone()),
            }
        } else {
            let mut envs = resbody_envs.clone();
            envs.push(&else_ctx.env);
            let joined = ctx.env.join(&envs, &mut self.builder.factory.steep);
            let mut types: Vec<TypeId> = body_pair.iter().map(|p| p.0).collect();
            types.extend(&resbody_types);
            (
                self.builder.factory.steep.union(&types),
                ctx.with_env(joined),
            )
        };
        self.typing.borrow_mut().add_typing(node, ty);
        Ok((ty, constr))
    }

    /// One `rescue` clause of a `rescue`: its variable holds an instance of
    /// the classes it lists.
    fn synthesize_rescue_clause(
        &mut self,
        ctx: &Context,
        body_ctx: &Context,
        resbody: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let classes = resbody.node(0);
        let mut exception_types = None;
        if let Some(classes) = classes.filter(|c| c.kind == "array") {
            let mut types = Vec::new();
            for class in classes.children.iter() {
                if let Child::Node(class) = class {
                    types.push(self.synthesize(ctx, class, None, false)?.0);
                }
            }
            exception_types = Some(types);
        }
        let variable = resbody
            .node(1)
            .filter(|a| a.kind == "lvasgn")
            .and_then(|a| sym(a.children.first()));

        let branch = self.for_branch(body_ctx, resbody)?;
        let any = self.base_of(|k| k.any);
        let branch = match (&variable, classes.and(exception_types)) {
            (Some(name), Some(types)) => {
                let mut instances = Vec::new();
                for ty in types {
                    let ty = self.builder.factory.expand_alias(ty)?;
                    let steep = &self.builder.factory.steep;
                    instances.push(if steep.kind(ty) == steep.k.singleton {
                        let name = steep.types.text(steep.atom(ty)).to_string();
                        self.builder.factory.instance_type(&name)
                    } else {
                        any
                    });
                }
                let union = self.builder.factory.steep.union(&instances);
                branch.with_env(
                    branch
                        .env
                        .assign_local_variables_pub(&[(name.clone(), union)]),
                )
            }
            (Some(name), None) => branch.with_env(
                branch
                    .env
                    .assign_local_variables_pub(&[(name.clone(), any)]),
            ),
            (None, _) => branch,
        };

        match resbody.node(2) {
            Some(body) => self.synthesize(&branch, body, hint, false),
            None => Ok((self.base_of(|k| k.nil), body_ctx.clone())),
        }
    }

    /// `NameErrors.of_call` answers only for a reflection it can decide,
    /// which the port does not have yet.
    fn reject_name_error_reflection(&mut self, body: &Tree) -> Res<()> {
        if body.kind != "send" {
            return Ok(());
        }
        let key = self.typing.borrow().call_key(body);
        if key.is_some_and(|key| NAME_ERROR_KEYS.contains(&key.as_str())) {
            return Err(format!("{UNSUPPORTED} `NameErrors.of_call`"));
        }
        Ok(())
    }

    /// `when :resbody`.
    pub(crate) fn synthesize_resbody(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        for index in [0, 1] {
            if let Some(child) = node.node(index) {
                self.synthesize(ctx, child, None, false)?;
            }
        }
        let ty = match node.node(2) {
            Some(body) => self.synthesize(ctx, body, hint, false)?.0,
            None => self.base_of(|k| k.nil),
        };
        self.typing.borrow_mut().add_typing(node, ty);
        Ok((ty, ctx.clone()))
    }

    /// `when :ensure`: what the body leaves is the node's type, but not its
    /// env.
    pub(crate) fn synthesize_ensure(&mut self, ctx: &Context, node: &Tree) -> Res<Pair> {
        let body_type = match node.node(0) {
            Some(body) => Some(self.synthesize(ctx, body, None, false)?.0),
            None => None,
        };
        if let Some(ensure_body) = node.node(1) {
            let branch = self.for_branch(ctx, node)?;
            self.synthesize(&branch, ensure_body, None, false)?;
        }
        let ty = body_type.unwrap_or_else(|| self.base_of(|k| k.nil));
        self.typing.borrow_mut().add_typing(node, ty);
        Ok((ty, ctx.clone()))
    }
}

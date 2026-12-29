//! `rescue`, `resbody` and `ensure`.

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::construction::{Construction, Context, Pair};
use crate::type_env::TypeEnv;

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

        let name_error = match (body, &body_pair) {
            (Some(body), Some((body_type, _))) => self.name_error_of_call(ctx, body, *body_type)?,
            _ => None,
        };
        if name_error.as_deref() == Some("resolves") {
            reached.clear();
        }
        let raises =
            name_error.as_deref() == Some("raises") && self.rescues_name_error(ctx, &resbodies)?;

        let resbody_types: Vec<TypeId> = reached.iter().map(|p| p.0).collect();
        let resbody_envs: Vec<&TypeEnv> = reached.iter().map(|p| &*p.1.env).collect();
        let else_ctx = body_pair.as_ref().map_or(ctx, |p| &p.1).clone();

        let (ty, constr) = if raises {
            let joined = ctx.env.join(&resbody_envs, &mut self.builder.factory.steep);
            let ty = if resbody_types.is_empty() {
                bot
            } else {
                self.builder.factory.steep.union(&resbody_types)
            };
            (ty, ctx.with_env(joined))
        } else if let Some(else_node) = else_node {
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
            Some(body) => {
                self.typing.borrow_mut().set_node_cursor(body, &branch);
                self.synthesize(&branch, body, hint, false)
            }
            None => Ok((self.base_of(|k| k.nil), body_ctx.clone())),
        }
    }

    /// `rescues_name_error?`: whether one of these clauses catches a
    /// `NameError`: a bare `rescue`, or one listing a class `::NameError`
    /// descends from.
    fn rescues_name_error(&mut self, ctx: &Context, resbodies: &[&Tree]) -> Res<bool> {
        if !self
            .builder
            .factory
            .builder
            .env()
            .declares_class("::NameError")
        {
            return Ok(false);
        }
        let name_error = self.builder.factory.instance_type("::NameError");
        for resbody in resbodies {
            let Some(classes) = resbody.node(0) else {
                return Ok(true);
            };
            for class in crate::local_assignments::nodes(classes) {
                for rescued in self.rescued_classes(class)? {
                    let name = {
                        let steep = &self.builder.factory.steep;
                        steep.types.text(steep.atom(rescued)).to_string()
                    };
                    let instance = self.builder.factory.instance_type(&name);
                    if self.check_relation(ctx, name_error, instance)?.success() {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }

    /// `rescued_classes`: the classes a listed node names, a splatted
    /// list's included.
    fn rescued_classes(&mut self, node: &Tree) -> Res<Vec<TypeId>> {
        let types = if node.kind == "splat" {
            let Some(inner) = node.node(0) else {
                return Ok(Vec::new());
            };
            let Some(ty) = self.typing.borrow().type_of(inner) else {
                return Ok(Vec::new());
            };
            let ty = self.builder.factory.expand_alias(ty)?;
            let steep = &self.builder.factory.steep;
            let array = steep.kind(ty) == steep.k.name_instance
                && steep.types.text(steep.atom(ty)) == "::Array"
                && steep.kids(ty).len() == 1;
            let members: Vec<TypeId> = if steep.kind(ty) == steep.k.tuple || array {
                steep.kids(ty).to_vec()
            } else {
                Vec::new()
            };
            let mut expanded = Vec::new();
            for member in members {
                expanded.push(self.builder.factory.expand_alias(member)?);
            }
            expanded
        } else {
            let Some(ty) = self.typing.borrow().type_of(node) else {
                return Ok(Vec::new());
            };
            vec![self.builder.factory.expand_alias(ty)?]
        };
        let steep = &self.builder.factory.steep;
        Ok(types
            .into_iter()
            .flat_map(|ty| {
                if steep.kind(ty) == steep.k.union {
                    steep.kids(ty).to_vec()
                } else {
                    vec![ty]
                }
            })
            .filter(|&ty| steep.kind(ty) == steep.k.singleton)
            .collect())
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

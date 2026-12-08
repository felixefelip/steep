//! `:super`: the method the enclosing one overrides
//! (`MethodContext#super_method`, as `for_new_method` finds it), called on
//! `self`.

use std::rc::Rc;

use steep_rbs::definition::{Method, Name, Res};
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::construction::{Construction, Context, Pair};
use crate::shape::{Entry, MethodDef, Overload};

/// `Definition::Method#implemented_in`: the last def's.
fn implemented_in(method: &Method) -> Option<Name> {
    method
        .defs()
        .last()
        .and_then(|d| d.implemented_in().cloned())
}

impl Construction<'_, '_> {
    /// `checker.factory.method_type` of each def, as `super` reads them.
    fn overloads_of(&mut self, method: &Method) -> Vec<Overload> {
        method
            .defs()
            .iter()
            .map(|def| Overload {
                method_type: self.builder.factory.method_type(def.ty()),
                defs: Rc::from([MethodDef {
                    defined_in: def.defined_in().clone(),
                    implemented_in: def.implemented_in().cloned(),
                    rbs_type: def.ty(),
                    member: def.member_id(),
                    origin: def.identity(),
                    member_name: def.member_signature().0.cloned(),
                    singleton_member: def.member_signature().1,
                    annotations: def.annotations().cloned().collect(),
                    attr_ivar: def.attr_ivar(),
                    location: def.type_location(),
                }]),
            })
            .collect()
    }

    /// `method_context.method` and `method_context.super_method`: `None`
    /// where the method context has no method; `Some(None)` where it has
    /// one with nothing above it.
    pub(crate) fn super_overloads(&mut self, ctx: &Context) -> Res<Option<Option<Vec<Overload>>>> {
        let Some(method) = ctx.method.clone() else {
            return Err("method_context! outside a method".to_string());
        };
        let Some(definition) = method.definition.clone() else {
            return Ok(None);
        };
        let Some(this) = definition.method(&method.name) else {
            return Ok(None);
        };
        let own = ctx.class_name.as_deref() == implemented_in(this).as_deref();
        let found = if own {
            this.super_method().map(|m| self.overloads_of(m))
        } else {
            Some(self.overloads_of(this))
        };
        match found {
            Some(overloads) => Ok(Some(Some(overloads))),
            None => Ok(Some(self.super_through_self_type(ctx, &method.name)?)),
        }
    }

    /// `super_method_through_self_type`: in a module, the method behind it
    /// in the one host its self type names.
    fn super_through_self_type(&mut self, ctx: &Context, name: &str) -> Res<Option<Vec<Overload>>> {
        let (Some(own), Some(instance)) = (ctx.class_name.clone(), ctx.instance_type) else {
            return Ok(None);
        };
        let mut hosts: Vec<String> = Vec::new();
        self.host_names(instance, &mut hosts);
        hosts.retain(|host| **host != *own);
        let mut supers: Vec<Vec<Overload>> = Vec::new();
        for host in hosts {
            let host: Name = Rc::from(host.as_str());
            let definition = match self.builder.factory.builder.build_instance(&host) {
                Ok(definition) => definition,
                Err(error) if error.starts_with("Unknown name") => return Err(error),
                Err(_) => continue,
            };
            let mut entry = definition.method(name);
            let mut found = None;
            while let Some(method) = entry {
                if method.defined_in().is_some_and(|d| **d == *own) {
                    found = Some(method.super_method().map(|m| self.overloads_of(m)));
                    break;
                }
                entry = method.super_method().map(|m| &**m);
            }
            if let Some(Some(overloads)) = found {
                let same = |a: &Vec<Overload>, b: &Vec<Overload>| {
                    a.len() == b.len()
                        && a.iter().zip(b).all(|(x, y)| {
                            x.method_type == y.method_type
                                && x.defs[0].defined_in == y.defs[0].defined_in
                        })
                };
                if !supers.iter().any(|s| same(s, &overloads)) {
                    supers.push(overloads);
                }
            }
        }
        Ok(if supers.len() == 1 {
            supers.pop()
        } else {
            None
        })
    }

    /// `self_type_host_names`, before the module's own name is taken out.
    fn host_names(&self, ty: TypeId, out: &mut Vec<String>) {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind == steep.k.union || kind == steep.k.intersection {
            for &member in steep.kids(ty) {
                self.host_names(member, out);
            }
        } else if kind == steep.k.name_instance {
            let name = steep.types.text(steep.atom(ty)).to_string();
            if !out.contains(&name) {
                out.push(name);
            }
        }
    }

    pub(crate) fn synthesize_super(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let arguments: Vec<&Tree> = crate::local_assignments::nodes(node).collect();
        let Some(supers) = self.super_overloads(ctx)? else {
            let constr = self.type_check_untyped_args(ctx, &arguments)?;
            return Ok(self.fallback_to_any(node, constr));
        };
        let Some(overloads) = supers else {
            let constr = self.type_check_untyped_args(ctx, &arguments)?;
            let note = unexpected_super(ctx);
            self.typing
                .borrow_mut()
                .add_noted_error("Ruby::UnexpectedSuper", node, note);
            let any = self.base_of(|k| k.any);
            self.typing.borrow_mut().add_typing(node, any);
            return Ok((any, constr));
        };
        let entry = Entry {
            private: true,
            overloads: Rc::from(overloads),
        };
        let method_name = ctx
            .method
            .as_ref()
            .map(|m| m.name.clone())
            .unwrap_or_default();
        let self_type = ctx.self_type();
        let mut with_block: Vec<&Tree> = arguments.clone();
        let implicit = (!arguments.iter().any(|a| a.kind == "block_pass")).then(|| {
            Box::new(Tree {
                kind: "block_pass",
                children: vec![Child::Nil],
                loc: node.loc.clone(),
            })
        });
        if let Some(implicit) = &implicit {
            with_block.push(implicit);
        }
        let called = self.type_method_call(
            ctx,
            node,
            &entry,
            self_type,
            &method_name,
            &with_block,
            None,
            hint,
        );
        if let Some(implicit) = implicit {
            self.typing.borrow_mut().keep(implicit);
        }
        match called? {
            Some((call, constr)) => {
                let (ty, constr) =
                    self.record_super_call(node, &method_name, self_type, call, constr)?;
                self.record_vouched_arguments(&constr, &arguments)?;
                let constr = self.after_call(constr, node, None, self_type, &arguments)?;
                Ok((ty, constr))
            }
            None => {
                let note = self.unresolved_overloading(&method_name, self_type, &entry);
                self.typing
                    .borrow_mut()
                    .add_noted_error("Ruby::UnresolvedOverloading", node, note);
                let constr = self.synthesize_children(ctx, node)?;
                let any = self.base_of(|k| k.any);
                self.typing.borrow_mut().add_typing(node, any);
                Ok((any, constr))
            }
        }
    }

    pub(crate) fn synthesize_zsuper(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let supers = match ctx.method {
            Some(_) => self.super_overloads(ctx)?,
            None => None,
        };
        let Some(supers) = supers else {
            return Ok(self.fallback_to_any(node, ctx.clone()));
        };
        let Some(overloads) = supers else {
            let note = unexpected_super(ctx);
            self.typing
                .borrow_mut()
                .add_noted_error("Ruby::UnexpectedSuper", node, note);
            let any = self.base_of(|k| k.any);
            self.typing.borrow_mut().add_typing(node, any);
            return Ok((any, ctx.clone()));
        };
        let def_node = ctx
            .method
            .as_ref()
            .map(|m| m.def_node())
            .ok_or("a method")?;
        if let Some(explicit) = explicit_super(node, def_node) {
            let explicit = Box::new(explicit);
            let result = self.synthesize(ctx, &explicit, hint, false);
            if result.is_ok() {
                self.typing.borrow_mut().add_explicit_super(node, &explicit);
            }
            self.typing.borrow_mut().keep(explicit);
            let (ty, constr) = result?;
            let ty = self
                .keyed_memo_read_type(&constr, node, None)?
                .unwrap_or(ty);
            self.typing.borrow_mut().add_typing(node, ty);
            return Ok((ty, constr));
        }
        let steep = &self.builder.factory.steep;
        let returns: Vec<TypeId> = overloads
            .iter()
            .map(|o| {
                let function = crate::logic::function_of(steep, o.method_type);
                crate::logic::return_of(steep, function)
            })
            .collect();
        let ty = self.builder.factory.steep.union(&returns);
        let ty = self.keyed_memo_read_type(ctx, node, None)?.unwrap_or(ty);
        self.typing.borrow_mut().add_typing(node, ty);
        Ok((ty, ctx.clone()))
    }
}

/// `NodeHelper#explicit_super`: the `super(...)` a bare `super` stands
/// for, every parameter passed as the local it is.
fn explicit_super(zsuper: &Tree, def_node: &Tree) -> Option<Tree> {
    let args = def_node.node(if def_node.kind == "defs" { 2 } else { 1 })?;
    let params: Vec<&Tree> = crate::local_assignments::nodes(args).collect();
    let made = |kind: &'static str, children: Vec<Child>| Tree {
        kind,
        children,
        loc: zsuper.loc.clone(),
    };
    let mut names = Vec::new();
    for param in &params {
        match param.children.first() {
            Some(Child::Sym(name)) => names.push(name.clone()),
            _ => return None,
        }
    }
    let local = |name: &Vec<u8>| made("lvar", vec![Child::Sym(name.clone())]);
    let mut positionals = Vec::new();
    let mut keywords = Vec::new();
    let mut block = Vec::new();
    for (param, name) in params.iter().zip(&names) {
        match param.kind {
            "arg" | "optarg" => positionals.push(Child::Node(local(name))),
            "restarg" => {
                positionals.push(Child::Node(made("splat", vec![Child::Node(local(name))])))
            }
            "kwarg" | "kwoptarg" => keywords.push(Child::Node(made(
                "pair",
                vec![
                    Child::Node(made("sym", vec![Child::Sym(name.clone())])),
                    Child::Node(local(name)),
                ],
            ))),
            "kwrestarg" => {
                keywords.push(Child::Node(made("kwsplat", vec![Child::Node(local(name))])))
            }
            "blockarg" => block.push(Child::Node(made(
                "block_pass",
                vec![Child::Node(local(name))],
            ))),
            _ => return None,
        }
    }
    let mut children = positionals;
    if !keywords.is_empty() {
        children.push(Child::Node(made("kwargs", keywords)));
    }
    children.extend(block);
    Some(made("super", children))
}

/// `Diagnostic::Ruby::UnexpectedSuper` of a `super` in the method `ctx` is
/// checked in.
fn unexpected_super(ctx: &Context) -> crate::construction::Note {
    crate::construction::Note::says(match &ctx.method {
        Some(method) => format!("No superclass method `{}` defined", method.name),
        None => "`super` is not allowed from outside of method".to_string(),
    })
}

//! `TypeConstruction#synthesize` for globals, ranges, regexps, `defined?`
//! and `alias`.

use steep_rbs::constant_resolver::Constant;
use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::construction::{sym, Construction, Context, Pair};
use crate::literal::regexp_literal;
use crate::local_assignments::nodes;

/// `LiteralSyntax::REGEXP_OPTIONS`.
const REGEXP_OPTIONS: &[(&str, u32)] = &[("i", 1), ("x", 2), ("m", 4), ("o", 0)];

impl Construction<'_, '_> {
    /// `TypeEnv#[]` of a global: its declared type, never refined.
    pub(crate) fn global_type(&mut self, name: &str) -> Option<TypeId> {
        let ty = self.builder.factory.builder.env().global(name)?.0;
        Some(self.builder.factory.ty(ty))
    }

    /// `TypeConstruction#check_deprecation_global`.
    fn check_deprecation_global(
        &mut self,
        name: &str,
        node: &Tree,
        location: Option<steep_syntax::builder::Range>,
    ) {
        let deprecated =
            self.builder
                .factory
                .builder
                .env()
                .global(name)
                .and_then(|(_, annotations)| {
                    crate::diagnostics::deprecated(annotations.iter().map(String::as_str))
                });
        if let Some(message) = deprecated {
            let note = crate::construction::Note {
                actual: None,
                detail: None,
                header: Some(crate::diagnostics::deprecated_header(
                    node.kind,
                    message.as_deref(),
                )),
                range: Some(location.map(|r| (r.begin, r.end))),
            };
            self.typing
                .borrow_mut()
                .add_noted_error("Ruby::DeprecatedReference", node, note);
        }
    }

    pub(crate) fn synthesize_gvar(&mut self, ctx: &Context, node: &Tree) -> Res<Pair> {
        let name = sym(node.children.first()).ok_or("global name")?;
        let location = node.loc.as_ref().and_then(|loc| loc.expression);
        self.check_deprecation_global(&name, node, location);
        match ctx.env.name(&name).or_else(|| self.global_type(&name)) {
            Some(ty) => {
                self.typing.borrow_mut().add_typing(node, ty);
                Ok((ty, ctx.clone()))
            }
            None => {
                self.typing.borrow_mut().add_noted_error(
                    "Ruby::UnknownGlobalVariable",
                    node,
                    crate::construction::Note::says(format!(
                        "Cannot find the declaration of global variable: `{name}`"
                    )),
                );
                let any = self.any();
                self.typing.borrow_mut().add_typing(node, any);
                Ok((any, ctx.clone()))
            }
        }
    }

    /// `:gvasgn`, then `TypeConstruction#gvasgn`.
    pub(crate) fn synthesize_gvasgn(&mut self, ctx: &Context, node: &Tree) -> Res<Pair> {
        let name = sym(node.children.first()).ok_or("global name")?;
        let rhs = node.node(1).ok_or("assigned value")?;
        let lhs_type = self.global_type(&name);
        let (rhs_type, ctx) = self.synthesize(ctx, rhs, lhs_type, false)?;
        let location = node.loc.as_ref().and_then(|loc| loc.get("name"));
        self.check_deprecation_global(&name, node, location);
        self.gvasgn(ctx, node, rhs_type)
    }

    /// `TypeConstruction#gvasgn`.
    pub(crate) fn gvasgn(&mut self, ctx: Context, node: &Tree, rhs_type: TypeId) -> Res<Pair> {
        let name = sym(node.children.first()).ok_or("global name")?;
        let lhs_type = self.global_type(&name);
        match lhs_type {
            Some(lhs_type) => {
                let result = self.check_relation(&ctx, rhs_type, lhs_type)?;
                if result.failure() {
                    let note = self.mismatch(
                        "Ruby::IncompatibleAssignment",
                        node,
                        lhs_type,
                        rhs_type,
                        None,
                        &result,
                    );
                    self.typing.borrow_mut().add_noted_error(
                        "Ruby::IncompatibleAssignment",
                        node,
                        note,
                    );
                }
            }
            None => self.typing.borrow_mut().add_noted_error(
                "Ruby::UnknownGlobalVariable",
                node,
                crate::construction::Note::says(format!(
                    "Cannot find the declaration of global variable: `{name}`"
                )),
            ),
        }
        self.typing.borrow_mut().add_typing(node, rhs_type);
        Ok((rhs_type, ctx))
    }

    /// `:back_ref`: typed as the global it reads.
    pub(crate) fn synthesize_back_ref(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let gvar = Box::new(Tree {
            kind: "gvar",
            children: node.children.clone(),
            loc: node.loc.clone(),
        });
        let (ty, ctx) = self.synthesize(ctx, &gvar, hint, false)?;
        self.typing.borrow_mut().keep(gvar);
        self.typing.borrow_mut().add_typing(node, ty);
        Ok((ty, ctx))
    }

    pub(crate) fn synthesize_nth_ref(&mut self, ctx: &Context, node: &Tree) -> Res<Pair> {
        let index = match node.children.first() {
            Some(Child::Int(text)) => text.to_string(),
            _ => return Err("nth_ref index".to_string()),
        };
        let name = format!("${index}");
        let ty = match ctx.env.name(&name).or_else(|| self.global_type(&name)) {
            Some(ty) => ty,
            None => {
                let string = self.instance("::String");
                let nil = self.base_of(|k| k.nil);
                self.builder.factory.steep.union(&[string, nil])
            }
        };
        self.typing.borrow_mut().add_typing(node, ty);
        Ok((ty, ctx.clone()))
    }

    pub(crate) fn synthesize_range(&mut self, ctx: &Context, node: &Tree) -> Res<Pair> {
        let nil = self.base_of(|k| k.nil);
        let mut ctx = ctx.clone();
        let mut bounds = Vec::new();
        for bound in node.children.iter().take(2) {
            match bound {
                Child::Node(bound) => {
                    let (ty, next) = self.synthesize(&ctx, bound, None, false)?;
                    bounds.push(ty);
                    ctx = next;
                }
                _ => bounds.push(nil),
            }
        }
        let element = self.builder.factory.steep.union(&bounds);
        let k = self.builder.factory.steep.k.name_instance;
        let ty = self.builder.factory.steep.intern(k, "::Range", &[element]);
        self.typing.borrow_mut().add_typing(node, ty);
        Ok((ty, ctx))
    }

    /// `:regexp`, whose literal type (`LiteralSyntax.regexp`) the port does
    /// not have.
    pub(crate) fn synthesize_regexp(&mut self, ctx: &Context, node: &Tree) -> Res<Pair> {
        let children: Vec<&Tree> = nodes(node).collect();
        for &child in &children {
            self.synthesize(ctx, child, None, false)?;
        }
        let (flags, parts) = children.split_last().ok_or("regexp options")?;
        let ty = match self.literal_regexp(flags, parts) {
            Some(ty) => ty,
            None => self.instance("::Regexp"),
        };
        self.typing.borrow_mut().add_typing(node, ty);
        Ok((ty, ctx.clone()))
    }

    /// `LiteralSyntax.range`: the integers an `a..b` written out runs
    /// between.
    pub(crate) fn literal_range(&mut self, node: &Tree) -> Option<TypeId> {
        let mut bounds = Vec::new();
        for bound in node.children.iter().take(2) {
            let Child::Node(bound) = bound else {
                bounds.push(None);
                continue;
            };
            let value = match bound.children.first() {
                Some(Child::Int(text)) if bound.kind == "int" => text.clone(),
                _ => {
                    let ty = self.typing.borrow().type_of(bound)?;
                    let steep = &self.builder.factory.steep;
                    if steep.kind(ty) != steep.k.literal {
                        return None;
                    }
                    steep
                        .types
                        .text(steep.atom(ty))
                        .strip_prefix("i:")?
                        .to_string()
                }
            };
            bounds.push(Some(value));
        }
        let [first, last] = <[Option<String>; 2]>::try_from(bounds).ok()?;
        Some(crate::literal::range_literal(
            &mut self.builder.factory.steep,
            first.as_deref(),
            last.as_deref(),
            node.kind == "erange",
        ))
    }

    /// `LiteralSyntax.regexp`: the patterns a `/…/` may evaluate to.
    pub(crate) fn literal_regexp(&mut self, flags: &Tree, parts: &[&Tree]) -> Option<TypeId> {
        let mut options = 0;
        for flag in &flags.children {
            let Child::Sym(flag) = flag else { return None };
            options += REGEXP_OPTIONS
                .iter()
                .find(|(name, _)| name.as_bytes() == flag.as_slice())?
                .1;
        }
        let sources = self.literal_texts_of(parts)?;
        let mut patterns = Vec::new();
        for source in sources {
            let options = self.folder.borrow_mut().regexp_options(&source, options)?;
            patterns.push(regexp_literal(
                &mut self.builder.factory.steep,
                &source,
                options,
            ));
        }
        Some(self.builder.factory.steep.union(&patterns))
    }

    pub(crate) fn synthesize_defined(&mut self, ctx: &Context, node: &Tree) -> Res<Pair> {
        for child in nodes(node) {
            self.type_any_rec(child);
        }
        let ty = match self.constant_of(ctx, node.node(0))? {
            Some(_) => {
                let k = self.builder.factory.steep.k.literal;
                self.builder.factory.steep.intern(k, "s:constant", &[])
            }
            None => {
                let string = self.instance("::String");
                let nil = self.base_of(|k| k.nil);
                self.builder.factory.steep.union(&[string, nil])
            }
        };
        self.typing.borrow_mut().add_typing(node, ty);
        Ok((ty, ctx.clone()))
    }

    /// `TypeEnv#constant_of`: the constant a `const` node names.
    fn constant_of(&mut self, ctx: &Context, node: Option<&Tree>) -> Res<Option<Constant>> {
        let Some(node) = node.filter(|node| node.kind == "const") else {
            return Ok(None);
        };
        let name = sym(node.children.get(1)).ok_or("constant name")?;
        match node.node(0) {
            None => self.resolve_constant(ctx, &name),
            Some(parent) if parent.kind == "cbase" => {
                Ok(self.resolver.borrow().toplevel(&name).cloned())
            }
            Some(parent) if parent.kind == "const" => {
                let Some(owner) = self.constant_of(ctx, Some(parent))? else {
                    return Ok(None);
                };
                let rbs = &mut self.builder.factory.builder;
                self.resolver
                    .borrow_mut()
                    .resolve_child(rbs, &owner.name, &name)
            }
            Some(_) => Ok(None),
        }
    }
}

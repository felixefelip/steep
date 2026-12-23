//! `when :assertion` and `when :tapp`: an expression with a `#: T`
//! comment, a call with a `#$ T, …` one, and
//! `Signature::Validator#validate_type` of the types they write.

use std::rc::Rc;

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::{Subst, TypeId};

use crate::construction::{Applied, Construction, Context, Note, Pair, TypeApplication};

/// The headers of the errors validating a type found, and where the type
/// is.
type Invalid = (Vec<String>, (u32, u32));

impl Construction<'_, '_> {
    /// `TypeAssertion#type`: the type the comment `text` at `at` asserts,
    /// resolved from the nesting, or the headers of the errors validating it
    /// found and where the type is; `None` where it does not parse.
    fn asserted_type(
        &mut self,
        ctx: &Context,
        text: &str,
        at: u32,
    ) -> Option<Result<TypeId, Invalid>> {
        let type_text = text
            .strip_prefix(':')?
            .trim_start_matches(crate::annotation::is_strip_space);
        let offset = at + (text.len() - type_text.len()) as u32;
        let types = self.builder.factory.builder.types_mut();
        let parsed = steep_rbs::fragment::parse_type(type_text, true, types)
            .ok()
            .flatten()?;
        let ty = self.builder.factory.ty(parsed.ty);
        let ty = self.absolute_type(ctx, ty);
        let errors = self.validate_type(ctx, ty);
        let range = (offset + parsed.begin as u32, offset + parsed.end as u32);
        Some(if errors.is_empty() {
            Ok(ty)
        } else {
            Err((errors, range))
        })
    }

    /// `Signature::Validator#validate_type`: what RBS's own validation
    /// raises first, else what Steep's finds.
    pub(crate) fn validate_type(&mut self, ctx: &Context, ty: TypeId) -> Vec<String> {
        if let Some(error) = self.rbs_validation_error(ty) {
            return vec![error];
        }
        let mut errors = Vec::new();
        self.validate_type_0(ctx, ty, &mut errors);
        errors
    }

    /// `RBS::Validator#validate_type`: each name exists, and each
    /// application has as many arguments as the type takes.
    fn rbs_validation_error(&mut self, ty: TypeId) -> Option<String> {
        let steep = &self.builder.factory.steep;
        let k = &steep.k;
        let kind = steep.kind(ty);
        let name = steep.types.text(steep.atom(ty)).to_string();
        let kids = steep.kids(ty).to_vec();
        let env = self.builder.factory.builder.env();
        if kind == k.name_instance || kind == k.interface || kind == k.alias {
            if !env.is_type_name(&name) {
                return Some(format!("Cannot find type `{name}`"));
            }
            if let Some(params) = env.type_params(&name) {
                let min = params.iter().filter(|p| !p.has_default()).count();
                if kids.len() < min || kids.len() > params.len() {
                    let header = if params.is_empty() {
                        format!(
                            "Type `{name}` is not generic but used as a generic type with {} arguments",
                            kids.len()
                        )
                    } else if kids.is_empty() {
                        format!("Type `{name}` is generic but used as a non generic type")
                    } else {
                        format!(
                            "Type `{name}` expects {} arguments, but {} arguments are given",
                            params.len(),
                            kids.len()
                        )
                    };
                    return Some(header);
                }
            }
        } else if kind == k.singleton && !env.is_module_name(&name) {
            return Some(format!("Cannot find type `{name}`"));
        }
        kids.into_iter()
            .find_map(|kid| self.rbs_validation_error(kid))
    }

    /// `validate_type_0`: each application's arguments within their
    /// parameters' upper bounds, and no deprecated name.
    fn validate_type_0(&mut self, ctx: &Context, ty: TypeId, errors: &mut Vec<String>) {
        let steep = &self.builder.factory.steep;
        let k = &steep.k;
        let kind = steep.kind(ty);
        let name = steep.types.text(steep.atom(ty)).to_string();
        let kids = steep.kids(ty).to_vec();
        let named = kind == k.name_instance || kind == k.interface || kind == k.alias;
        let singleton = kind == k.singleton;
        if named && !kids.is_empty() {
            self.validate_type_application(ctx, &name, &kids, errors);
        }
        if named || singleton {
            let annotations = self
                .builder
                .factory
                .builder
                .env()
                .constant_annotations(&name);
            let deprecated = annotations
                .and_then(|list| crate::diagnostics::deprecated(list.iter().map(String::as_str)));
            if let Some(message) = deprecated {
                errors.push(match message {
                    Some(message) => format!("Type `{name}` is deprecated: {message}"),
                    None => format!("Type `{name}` is deprecated"),
                });
            }
        }
        for kid in kids {
            self.validate_type_0(ctx, kid, errors);
        }
    }

    /// `validate_type_application_constraints`.
    fn validate_type_application(
        &mut self,
        ctx: &Context,
        name: &str,
        args: &[TypeId],
        errors: &mut Vec<String>,
    ) {
        let env = self.builder.factory.builder.env();
        let Some(params) = env.type_params(name) else {
            return;
        };
        if params.is_empty() || params.len() != args.len() {
            return;
        }
        let params: Vec<(String, Option<TypeId>)> = params
            .iter()
            .map(|param| {
                let text = self
                    .builder
                    .factory
                    .builder
                    .types_mut()
                    .text(param.name())
                    .to_string();
                (text, param.upper_bound())
            })
            .collect();
        let mut subst = Subst::default();
        for ((param, _), &arg) in params.iter().zip(args) {
            let symbol = self.builder.factory.steep.types.symbol(param);
            subst.add(symbol, arg);
        }
        for ((_, upper), &arg) in params.iter().zip(args) {
            let Some(upper) = upper else { continue };
            let upper = self.builder.factory.ty(*upper);
            let upper = self.builder.factory.steep.subst(upper, &subst);
            let holds = self
                .check_relation(ctx, arg, upper)
                .is_ok_and(|result| !result.failure());
            if !holds {
                let steep = &self.builder.factory.steep;
                errors.push(format!(
                    "Type application of `{name}` doesn't satisfy the constraints: {} <: {}",
                    crate::type_text::to_s(steep, arg),
                    crate::type_text::to_s(steep, upper)
                ));
            }
        }
    }

    /// `when :assertion`.
    pub(crate) fn synthesize_assertion(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let asserted = node.node(0).ok_or("an asserted node")?;
        let Some(Child::Comment(range)) = node.children.get(1) else {
            return Err("an assertion comment".to_string());
        };
        let text =
            String::from_utf8_lossy(&self.source.code[range.begin as usize..range.end as usize])
                .into_owned();
        match self.asserted_type(ctx, &text, range.begin) {
            None => self.synthesize(ctx, asserted, hint, false),
            Some(Err((headers, range))) => {
                for header in headers {
                    let note = Note {
                        actual: None,
                        header: Some(header),
                        range: Some(Some(range)),
                        detail: None,
                    };
                    self.typing
                        .borrow_mut()
                        .add_noted_error("Ruby::RBSError", node, note);
                }
                self.synthesize(ctx, asserted, hint, false)
            }
            Some(Ok(ty)) => {
                let (actual, constr) = self.synthesize(ctx, asserted, Some(ty), false)?;
                let down = self.check_relation(ctx, ty, actual)?;
                if down.failure() {
                    let up = self.check_relation(ctx, actual, ty)?;
                    if up.failure() {
                        let steep = &self.builder.factory.steep;
                        let header = format!(
                            "Assertion cannot hold: no relationship between inferred type (`{}`) and asserted type (`{}`)",
                            crate::type_text::to_s(steep, actual),
                            crate::type_text::to_s(steep, ty)
                        );
                        self.typing.borrow_mut().add_noted_error(
                            "Ruby::FalseAssertion",
                            node,
                            Note::says(header),
                        );
                    }
                }
                Ok(self.add_typing(node, ty, constr))
            }
        }
    }
}

impl Construction<'_, '_> {
    /// `TypeApplication#types`: each type the comment at `range` writes,
    /// resolved from the nesting, with its range; `Err` with the headers of
    /// the first one that does not validate; `None` where they do not parse.
    fn applied_types(
        &mut self,
        ctx: &Context,
        range: (u32, u32),
    ) -> Option<Result<Vec<Applied>, Invalid>> {
        let code = &self.source.code[range.0 as usize..range.1 as usize];
        let text = String::from_utf8_lossy(code).into_owned();
        let rest = text.strip_prefix('$')?;
        let mut at = text.len()
            - rest
                .trim_start_matches(crate::annotation::is_strip_space)
                .len();
        let mut types = Vec::new();
        loop {
            let parsed = steep_rbs::fragment::parse_type(
                &text[at..],
                false,
                self.builder.factory.builder.types_mut(),
            )
            .ok()?;
            let Some(parsed) = parsed else { break };
            let begin = range.0 + (at + parsed.begin) as u32;
            let end = range.0 + (at + parsed.end) as u32;
            let ty = self.builder.factory.ty(parsed.ty);
            let ty = self.absolute_type(ctx, ty);
            let errors = self.validate_type(ctx, ty);
            if !errors.is_empty() {
                return Some(Err((errors, (begin, end))));
            }
            types.push((ty, (begin, end)));
            let after = at + parsed.end;
            let tail = &text[after..];
            let spaced = tail.trim_start_matches(crate::annotation::is_strip_space);
            let Some(next) = spaced.strip_prefix(',') else {
                break;
            };
            let next = next.trim_start_matches(crate::annotation::is_strip_space);
            at = text.len() - next.len();
        }
        Some(Ok(types))
    }

    /// `when :tapp`: the call checked with the type arguments its comment
    /// writes, which `try_method_type` reads by the call's node.
    pub(crate) fn synthesize_type_application(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let sendish = node.node(0).ok_or("a type applied call")?;
        let Some(Child::Comment(range)) = node.children.get(1) else {
            return Err("a type application comment".to_string());
        };
        let range = (range.begin, range.end);
        let types = match self.applied_types(ctx, range) {
            Some(Ok(types)) => Some(types),
            Some(Err((headers, at))) => {
                for header in headers {
                    let note = Note {
                        actual: None,
                        header: Some(header),
                        range: Some(Some(at)),
                        detail: None,
                    };
                    self.typing
                        .borrow_mut()
                        .add_noted_error("Ruby::RBSError", node, note);
                }
                None
            }
            None => None,
        };
        let application = TypeApplication {
            node: node as *const Tree,
            types,
        };
        self.typing
            .borrow_mut()
            .type_applications
            .insert(sendish as *const Tree, Rc::new(application));
        let (ty, constr) = self.synthesize(ctx, sendish, hint, false)?;
        Ok(self.add_typing(node, ty, constr))
    }
}

impl Construction<'_, '_> {
    /// `try_method_type`'s explicit type application: the method type with
    /// the written types for its parameters, `untyped` for any outside its
    /// bound, or all `untyped` where the count is wrong.
    pub(crate) fn apply_type_arguments(
        &mut self,
        ctx: &Context,
        node: &Tree,
        method_type: &crate::iface::MethodType,
        application: &TypeApplication,
    ) -> Res<crate::iface::MethodType> {
        let arguments: &[Applied] = application.types.as_deref().unwrap_or_default();
        let names: Vec<steep_types::Symbol> =
            method_type.type_params.iter().map(|p| p.name).collect();
        let any = self.any();
        let mut values = Vec::new();
        if arguments.len() == names.len() {
            for (param, &(ty, range)) in method_type.type_params.iter().zip(arguments) {
                let Some(bound) = param.upper_bound else {
                    values.push(ty);
                    continue;
                };
                let result = self.check_relation(ctx, ty, bound)?;
                if result.failure() {
                    values.push(any);
                    let steep = &self.builder.factory.steep;
                    let header = format!(
                        "Cannot pass a type `{}` as a type parameter `{}`",
                        crate::type_text::to_s(steep, ty),
                        crate::type_text::type_param(steep, param)
                    );
                    let mut note = self.says_failing(header, &result);
                    note.range = Some(Some(range));
                    self.typing.borrow_mut().add_noted_error(
                        "Ruby::TypeArgumentMismatchError",
                        node,
                        note,
                    );
                } else {
                    values.push(ty);
                }
            }
        } else {
            let text = crate::type_text::method_type(&mut self.builder.factory.steep, method_type);
            for &(_, range) in arguments.iter().skip(names.len()) {
                let header = format!("Unexpected type arg is given to method type `{text}`");
                self.add_ranged_error("Ruby::UnexpectedTypeArgument", node, header, range);
            }
            if arguments.len() < names.len() {
                let header = format!(
                    "Requires {} types, but {} given: `{text}`",
                    names.len(),
                    arguments.len()
                );
                // SAFETY: the `tapp` node is a node of the tree being checked.
                let tapp = unsafe { &*application.node };
                self.typing.borrow_mut().add_noted_error(
                    "Ruby::InsufficientTypeArgument",
                    tapp,
                    Note::says(header),
                );
            }
            values = vec![any; names.len()];
        }
        let substitution = crate::types::Substitution::build(&names, &values);
        Ok(self
            .builder
            .factory
            .steep
            .instantiate(method_type, &substitution))
    }

    fn add_ranged_error(
        &mut self,
        class: &'static str,
        node: &Tree,
        header: String,
        range: (u32, u32),
    ) {
        let note = Note {
            actual: None,
            header: Some(header),
            range: Some(Some(range)),
            detail: None,
        };
        self.typing.borrow_mut().add_noted_error(class, node, note);
    }
}

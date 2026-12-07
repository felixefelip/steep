//! `TypeInference::SendArgs#each` and `TypeConstruction#type_check_args`:
//! each argument paired with the parameter it fills, splats spread by
//! their types.

use std::cell::RefCell;
use std::rc::Rc;

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::construction::{sym, Construction, Context, Pair};
use crate::defs::ForwardArg;
use crate::iface::{Params, Pos};
use crate::subtyping::Constraints;

type Errors = Vec<crate::construction::Pending>;

/// `SendArgs::PositionalArgs`: `params` is the list's head, `None` once it
/// is `nil`.
#[derive(Clone, Copy)]
struct Positional<'a, 't> {
    args: &'a [&'t Tree],
    index: usize,
    params: Option<usize>,
    positionals: &'a [(Pos, TypeId)],
}

enum PositionalArg<'t> {
    NodeParam(&'t Tree, TypeId),
    Unexpected(&'t Tree),
    Splat(&'t Tree),
    Missing,
}

impl<'a, 't> Positional<'a, 't> {
    fn param(&self) -> Option<(Pos, TypeId)> {
        self.params.and_then(|i| self.positionals.get(i).copied())
    }

    fn tail(&self) -> Option<usize> {
        self.params
            .map(|i| i + 1)
            .filter(|&i| i < self.positionals.len())
    }

    fn next(&self) -> Option<(PositionalArg<'t>, Positional<'a, 't>)> {
        let node = self.args.get(self.index).copied();
        let param = self.param();
        match (node, param) {
            (Some(node), _) if node.kind == "forwarded_args" => None,
            (None, Some((Pos::Required, _))) => Some((
                PositionalArg::Missing,
                Positional {
                    params: None,
                    ..*self
                },
            )),
            (None, _) => None,
            (Some(node), _) if node.kind == "splat" => Some((PositionalArg::Splat(node), *self)),
            (Some(node), Some((Pos::Rest, ty))) => Some((
                PositionalArg::NodeParam(node, ty),
                Positional {
                    index: self.index + 1,
                    ..*self
                },
            )),
            (Some(node), Some((_, ty))) => Some((
                PositionalArg::NodeParam(node, ty),
                Positional {
                    index: self.index + 1,
                    params: self.tail(),
                    ..*self
                },
            )),
            (Some(node), None) => Some((
                PositionalArg::Unexpected(node),
                Positional {
                    index: self.index + 1,
                    ..*self
                },
            )),
        }
    }

    fn following_args(&self) -> &'a [&'t Tree] {
        &self.args[self.index.min(self.args.len())..]
    }

    /// `consume`: the parameter types `n` values fill, or `None` where
    /// they run past the last one.
    fn consume(&self, n: usize) -> (Option<Vec<TypeId>>, Positional<'a, 't>) {
        let mut types = Vec::new();
        let mut params = self.params;
        for _ in 0..n {
            match params.and_then(|i| self.positionals.get(i).copied().map(|p| (i, p))) {
                None => {
                    return (
                        None,
                        Positional {
                            index: self.index + 1,
                            params: None,
                            ..*self
                        },
                    )
                }
                Some((i, (pos, ty))) => {
                    types.push(ty);
                    if pos != Pos::Rest {
                        params = Some(i + 1).filter(|&j| j < self.positionals.len());
                    }
                }
            }
        }
        (
            Some(types),
            Positional {
                index: self.index + 1,
                params,
                ..*self
            },
        )
    }
}

/// `SendArgs::KeywordArgs`.
struct Keywords<'a, 't> {
    nodes: Vec<&'t Tree>,
    index: usize,
    consumed: Vec<String>,
    params: &'a crate::iface::Keywords,
}

enum KeywordArg<'t> {
    Pairs(Vec<(&'t Tree, TypeId)>),
    Splat(&'t Tree),
    Unexpected(&'t Tree),
    /// The required keywords no argument gave.
    Missing(Vec<String>),
}

impl Construction<'_, '_> {
    fn keyword_type(&self, params: &crate::iface::Keywords, key: &str) -> Option<TypeId> {
        let steep = &self.builder.factory.steep;
        params
            .requireds
            .iter()
            .chain(&params.optionals)
            .find(|(name, _)| steep.types.text(*name) == key)
            .map(|&(_, t)| t)
    }

    /// `KeywordArgs#next`.
    fn next_keyword<'t>(&mut self, state: &mut Keywords<'_, 't>) -> Option<KeywordArg<'t>> {
        let Some(&node) = state.nodes.get(state.index) else {
            let steep = &self.builder.factory.steep;
            let left: Vec<String> = state
                .params
                .requireds
                .iter()
                .map(|(name, _)| steep.types.text(*name).to_string())
                .filter(|name| !state.consumed.contains(name))
                .collect();
            if left.is_empty() {
                return None;
            }
            state.consumed.extend(left.iter().cloned());
            return Some(KeywordArg::Missing(left));
        };
        match node.kind {
            "pair" => {
                let key_node = node.node(0)?;
                let value_node = node.node(1)?;
                state.index += 1;
                if key_node.kind == "sym" {
                    let key = sym(key_node.children.first())?;
                    if let Some(value_type) = self.keyword_type(state.params, &key) {
                        let atom = format!("y:{}", crate::literal::escape(key.as_bytes()));
                        let k = self.builder.factory.steep.k.literal;
                        let literal = self.builder.factory.steep.intern(k, &atom, &[]);
                        state.consumed.push(key);
                        return Some(KeywordArg::Pairs(vec![
                            (key_node, literal),
                            (value_node, value_type),
                        ]));
                    }
                    if let Some(rest) = state.params.rest {
                        state.consumed.push(key);
                        let symbol = self.instance("::Symbol");
                        return Some(KeywordArg::Pairs(vec![
                            (key_node, symbol),
                            (value_node, rest),
                        ]));
                    }
                    return Some(KeywordArg::Unexpected(node));
                }
                if !self.all_keys(state.params).is_empty() || state.params.rest.is_some() {
                    let key_type = self.possible_key_type(state.params);
                    let value_type = self.possible_value_type(state.params);
                    return Some(KeywordArg::Pairs(vec![
                        (key_node, key_type),
                        (value_node, value_type),
                    ]));
                }
                Some(KeywordArg::Unexpected(node))
            }
            "kwsplat" => Some(KeywordArg::Splat(node)),
            _ => None,
        }
    }

    /// `KeywordArgs#all_keys`, sorted by name.
    fn all_keys(&self, params: &crate::iface::Keywords) -> Vec<String> {
        let steep = &self.builder.factory.steep;
        let mut keys: Vec<String> = params
            .requireds
            .iter()
            .chain(&params.optionals)
            .map(|(name, _)| steep.types.text(*name).to_string())
            .collect();
        keys.sort();
        keys.dedup();
        keys
    }

    fn possible_key_type(&mut self, params: &crate::iface::Keywords) -> TypeId {
        let mut types: Vec<TypeId> = Vec::new();
        for key in self.all_keys(params) {
            let atom = format!("y:{}", crate::literal::escape(key.as_bytes()));
            let k = self.builder.factory.steep.k.literal;
            types.push(self.builder.factory.steep.intern(k, &atom, &[]));
        }
        if params.rest.is_some() {
            types.push(self.instance("::Symbol"));
        }
        self.builder.factory.steep.union(&types)
    }

    fn possible_value_type(&mut self, params: &crate::iface::Keywords) -> TypeId {
        let mut types: Vec<TypeId> = params
            .requireds
            .iter()
            .chain(&params.optionals)
            .map(|&(_, t)| t)
            .collect();
        types.extend(params.rest);
        self.builder.factory.steep.intersection(&types)
    }

    /// `bypass_splat`: a `*`/`**` node's value typed by `f`, the splat node
    /// typed as it.
    fn bypass_splat(
        &mut self,
        node: &Tree,
        f: impl FnOnce(&mut Self, &Tree) -> Res<Pair>,
    ) -> Res<Pair> {
        if node.kind == "splat" || node.kind == "kwsplat" {
            let child = node.node(0).ok_or("a splat's value")?;
            let pair = f(self, child)?;
            self.typing.borrow_mut().add_typing(node, pair.0);
            Ok(pair)
        } else {
            f(self, node)
        }
    }

    /// `type_check_argument` (`check`): the argument typed against the
    /// parameter, as the parameter's type where it does not fit.
    fn check_argument(
        &mut self,
        ctx: &Context,
        node: &Tree,
        ty: TypeId,
        constraints: &Rc<RefCell<Constraints>>,
        report: *const Tree,
        errors: &mut Errors,
    ) -> Res<Pair> {
        let (arg_type, constr) = self.synthesize(ctx, node, Some(ty), false)?;
        let result = self.check_relation_with(ctx, arg_type, ty, constraints)?;
        if result.failure() {
            let header = format!(
                "Cannot pass a value of type `{}` as an argument of type `{}`",
                self.type_s(arg_type),
                self.type_s(ty)
            );
            let note = self.says_failing(header, &result);
            errors.push(("Ruby::ArgumentTypeMismatch", report, Some(note)));
            return Ok((ty, constr));
        }
        Ok((arg_type, constr))
    }

    /// `Splatted.spread`: what `*value` spreads into, and whether that is
    /// the value itself rather than its elements.
    fn spread(&mut self, ctx: &Context, ty: TypeId) -> Res<(TypeId, bool)> {
        let tuple = |this: &mut Self, types: &[TypeId]| {
            let k = this.builder.factory.steep.k.tuple;
            this.builder.factory.steep.intern(k, "", types)
        };
        if self.is_kind(ty, |k| k.nil) {
            return Ok((tuple(self, &[]), true));
        }
        if self.is_kind(ty, |k| k.literal) || self.is_kind(ty, |k| k.name_instance) {
            let array = self.is_kind(ty, |k| k.name_instance) && self.atom_text(ty) == "::Array";
            if array {
                return Ok((ty, false));
            }
            let to_a = match self.calculate_interface(ctx, ty, true)? {
                Some(shape) => self.builder.entry(&shape.methods, "to_a")?.is_some(),
                None => false,
            };
            if to_a {
                return Ok((ty, false));
            }
            return Ok((tuple(self, &[ty]), true));
        }
        Ok((ty, false))
    }

    /// `type_check_args` over `SendArgs#each`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn type_check_send_args(
        &mut self,
        ctx: &Context,
        node: &Tree,
        method_name: Option<&str>,
        params: &Params,
        arguments: &[&Tree],
        constraints: &Rc<RefCell<Constraints>>,
        errors: &mut Errors,
    ) -> Res<Context> {
        let forwarded = arguments
            .iter()
            .copied()
            .find(|a| a.kind == "forwarded_args");
        let mut constr = ctx.clone();
        let mut arity: Errors = Vec::new();
        let keyword_params = &params.keywords;
        let takes_keywords = !keyword_params.requireds.is_empty()
            || !keyword_params.optionals.is_empty()
            || keyword_params.rest.is_some();
        let positional_args: Vec<&Tree> = arguments
            .iter()
            .copied()
            .take_while(|a| a.kind != "block_pass" && !(takes_keywords && a.kind == "kwargs"))
            .collect();
        let mut state = Positional {
            args: &positional_args,
            index: 0,
            params: (!params.positionals.is_empty()).then_some(0),
            positionals: &params.positionals,
        };
        let unexpected = |arity: &mut Errors, arg: &Tree| {
            if arg.kind == "kwargs" {
                for pair in crate::local_assignments::nodes(arg).filter(|p| p.kind == "pair") {
                    arity.push(("Ruby::UnexpectedKeywordArgument", pair as *const Tree, None));
                }
            } else {
                arity.push((
                    "Ruby::UnexpectedPositionalArgument",
                    arg as *const Tree,
                    None,
                ));
            }
        };
        while let Some((value, next)) = state.next() {
            match value {
                PositionalArg::NodeParam(arg, ty) => {
                    constr = self
                        .check_argument(&constr, arg, ty, constraints, arg, errors)?
                        .1;
                }
                PositionalArg::Unexpected(arg) => {
                    let c = constr.clone();
                    constr = self
                        .bypass_splat(arg, |this, n| this.synthesize(&c, n, None, false))?
                        .1;
                    unexpected(&mut arity, arg);
                }
                PositionalArg::Missing => {
                    arity.push((
                        "Ruby::InsufficientPositionalArguments",
                        node as *const Tree,
                        None,
                    ));
                }
                PositionalArg::Splat(splat) => {
                    let value = splat.node(0).ok_or("a splat's value")?;
                    self.typing.borrow_mut().new_child();
                    let typed = self.try_tuple_type_of(&constr, value, None);
                    self.typing.borrow_mut().take_child();
                    let (ty, itself) = self.spread(&constr, typed?.0)?;
                    if self.is_kind(ty, |k| k.tuple) {
                        let size = self.builder.factory.steep.kids(ty).len();
                        let (types, after) = next.consume(size);
                        match types {
                            Some(types) => {
                                let spread = if itself {
                                    match types.first() {
                                        Some(&t) => t,
                                        None => self.base_of(|k| k.nil),
                                    }
                                } else {
                                    let k = self.builder.factory.steep.k.tuple;
                                    self.builder.factory.steep.intern(k, "", &types)
                                };
                                let c = constr.clone();
                                constr = self
                                    .bypass_splat(splat, |this, n| {
                                        this.check_argument(
                                            &c,
                                            n,
                                            spread,
                                            constraints,
                                            splat,
                                            errors,
                                        )
                                    })?
                                    .1;
                            }
                            None => {
                                unexpected(&mut arity, splat);
                                let c = constr.clone();
                                constr = self
                                    .bypass_splat(splat, |this, n| {
                                        this.synthesize(&c, n, None, false)
                                    })?
                                    .1;
                            }
                        }
                        state = after;
                        continue;
                    }
                    let uniform = match next.params {
                        Some(i) if next.positionals[i..].iter().any(|(p, _)| *p == Pos::Rest) => {
                            let types: Vec<TypeId> =
                                next.positionals[i..].iter().map(|&(_, t)| t).collect();
                            Some(self.builder.factory.steep.intersection(&types))
                        }
                        _ => None,
                    };
                    for &arg in next.following_args() {
                        match uniform {
                            Some(t) => {
                                let expected = if arg.kind == "splat" {
                                    let k = self.builder.factory.steep.k.name_instance;
                                    self.builder.factory.steep.intern(k, "::Array", &[t])
                                } else {
                                    t
                                };
                                let c = constr.clone();
                                constr = self
                                    .bypass_splat(arg, |this, n| {
                                        this.check_argument(
                                            &c,
                                            n,
                                            expected,
                                            constraints,
                                            arg,
                                            errors,
                                        )
                                    })?
                                    .1;
                            }
                            None => {
                                let c = constr.clone();
                                constr = self
                                    .bypass_splat(arg, |this, n| {
                                        this.synthesize(&c, n, None, false)
                                    })?
                                    .1;
                                unexpected(&mut arity, arg);
                            }
                        }
                    }
                    break;
                }
            }
            state = next;
        }

        if let Some(forwarded) = forwarded {
            errors.extend(arity);
            let forward_params = Params {
                positionals: state
                    .params
                    .map(|i| state.positionals[i..].to_vec())
                    .unwrap_or_default(),
                keywords: keyword_params.clone(),
            };
            self.check_forwarded_args(
                &constr,
                forwarded,
                method_name,
                &forward_params,
                constraints,
                errors,
            )?;
            return Ok(constr);
        }

        let nodes: Vec<&Tree> = if takes_keywords {
            arguments
                .iter()
                .find(|a| a.kind == "kwargs")
                .map(|kwargs| crate::local_assignments::nodes(kwargs).collect())
                .unwrap_or_default()
        } else {
            Vec::new()
        };
        let mut keywords = Keywords {
            nodes,
            index: 0,
            consumed: Vec::new(),
            params: keyword_params,
        };
        let mut missing: Vec<String> = Vec::new();
        while let Some(arg) = self.next_keyword(&mut keywords) {
            match arg {
                KeywordArg::Missing(left) => missing.extend(left),
                KeywordArg::Unexpected(pair) => {
                    arity.push(("Ruby::UnexpectedKeywordArgument", pair as *const Tree, None));
                    constr = self.type_unexpected_keyword(&constr, pair)?;
                }
                KeywordArg::Pairs(pairs) => {
                    for (n, ty) in pairs {
                        let c = constr.clone();
                        constr = self
                            .bypass_splat(n, |this, n| {
                                this.check_argument(&c, n, ty, constraints, n, errors)
                            })?
                            .1;
                    }
                }
                KeywordArg::Splat(splat) => {
                    let c = constr.clone();
                    let (ty, _) = self.bypass_splat(splat, |this, n| {
                        if n.kind == "hash" {
                            if let Some(pair) = this.type_hash_record(&c, n, None)? {
                                return Ok(pair);
                            }
                        }
                        this.synthesize(&c, n, None, false)
                    })?;
                    keywords.index += 1;
                    if self.is_kind(ty, |k| k.record) {
                        let fields = self.builder.factory.steep.kids(ty).to_vec();
                        let mut record_fields = Vec::new();
                        let mut unexpected_key = false;
                        for field in fields {
                            let atom = self.atom_text(field);
                            let key = atom.strip_prefix("y:").map(|k| {
                                String::from_utf8_lossy(&crate::literal::unescape(k)).into_owned()
                            });
                            let found = key
                                .as_deref()
                                .and_then(|key| self.keyword_type(keyword_params, key));
                            let value_type = match (found, keyword_params.rest) {
                                (Some(t), _) => {
                                    keywords.consumed.push(key.clone().unwrap_or_default());
                                    t
                                }
                                (None, Some(rest)) => rest,
                                (None, None) => {
                                    unexpected_key = true;
                                    continue;
                                }
                            };
                            let k = self.builder.factory.steep.k.field;
                            record_fields.push(self.builder.factory.steep.intern(
                                k,
                                &atom,
                                &[value_type],
                            ));
                        }
                        if unexpected_key {
                            arity.push((
                                "Ruby::UnexpectedKeywordArgument",
                                splat as *const Tree,
                                None,
                            ));
                            constr = self.type_unexpected_keyword(&constr, splat)?;
                        } else {
                            let k = self.builder.factory.steep.k.record;
                            let record = self.builder.factory.steep.intern(k, "", &record_fields);
                            let c = constr.clone();
                            constr = self
                                .bypass_splat(splat, |this, n| {
                                    this.check_argument(&c, n, record, constraints, n, errors)
                                })?
                                .1;
                        }
                    } else if keyword_params.rest.is_some() {
                        let symbol = self.instance("::Symbol");
                        let value = self.possible_value_type(keyword_params);
                        let k = self.builder.factory.steep.k.name_instance;
                        let hash = self
                            .builder
                            .factory
                            .steep
                            .intern(k, "::Hash", &[symbol, value]);
                        let c = constr.clone();
                        constr = self
                            .bypass_splat(splat, |this, n| {
                                this.check_argument(&c, n, hash, constraints, n, errors)
                            })?
                            .1;
                    } else {
                        constr = self.type_unexpected_keyword(&constr, splat)?;
                    }
                }
            }
        }
        if !missing.is_empty() {
            let note = crate::construction::Note::says(format!(
                "More keyword arguments are required: {}",
                missing.join(", ")
            ));
            arity.push((
                "Ruby::InsufficientKeywordArguments",
                node as *const Tree,
                Some(note),
            ));
        }
        errors.extend(arity);
        Ok(constr)
    }

    /// `type_check_args` given `...`: the parameters it fills, against the
    /// ones the enclosing method forwards.
    fn check_forwarded_args(
        &mut self,
        ctx: &Context,
        forwarded: &Tree,
        method_name: Option<&str>,
        params: &Params,
        constraints: &Rc<RefCell<Constraints>>,
        errors: &mut Errors,
    ) -> Res<()> {
        let method = ctx.method.as_ref().ok_or("method_context!")?;
        let forward_params = match &method.forward_arg_type {
            None if method.params_known.is_some() => {
                return Err(
                    "Method context must have `forwarded_arg_type` if `...` node appears in it"
                        .into(),
                )
            }
            None | Some(ForwardArg::Untyped) => return Ok(()),
            Some(ForwardArg::Typed(params, _)) => params.clone(),
        };
        let self_type = ctx.self_type();
        let any = self.any();
        let instance = ctx.instance_type.unwrap_or(any);
        let class = ctx.module_type.unwrap_or(any);
        let result =
            self.builder
                .with_context(0, self_type, instance, class, constraints.clone(), |b| {
                    b.check_method_params(0, "... (argument forwarding)", params, &forward_params)
                })?;
        if result.failure() {
            let header = format!(
                "Cannot forward arguments to `{}`:",
                method_name.unwrap_or_default()
            );
            let note = self.says_forwarding_failed(header, &result);
            errors.push((
                "Ruby::IncompatibleArgumentForwarding",
                forwarded as *const Tree,
                Some(note),
            ));
        }
        Ok(())
    }

    /// `UnexpectedKeyword` in `type_check_args`: its nodes typed with no
    /// hint.
    fn type_unexpected_keyword(&mut self, ctx: &Context, node: &Tree) -> Res<Context> {
        if node.kind == "pair" {
            let mut constr = ctx.clone();
            for child in node.children.iter() {
                if let Child::Node(child) = child {
                    constr = self.synthesize(&constr, child, None, false)?.1;
                }
            }
            return Ok(constr);
        }
        let c = ctx.clone();
        Ok(self
            .bypass_splat(node, |this, n| this.synthesize(&c, n, None, false))?
            .1)
    }

    pub(crate) fn synthesize_yield(&mut self, ctx: &Context, node: &Tree) -> Res<Pair> {
        let Some(method) = ctx.method.clone() else {
            return Ok(self.fallback_to_any(node, ctx.clone()));
        };
        let Some(params_known) = method.params_known else {
            return Ok(self.fallback_to_any(node, ctx.clone()));
        };
        let arguments: Vec<&Tree> = crate::local_assignments::nodes(node).collect();
        match &method.block_type {
            Some(block) => {
                let constr = match &block.function.params {
                    Some(params) => {
                        let constraints = Rc::new(RefCell::new(Constraints::new(&[])));
                        let mut errors = Vec::new();
                        let constr = self.type_check_send_args(
                            ctx,
                            node,
                            None,
                            params,
                            &arguments,
                            &constraints,
                            &mut errors,
                        )?;
                        let mut typing = self.typing.borrow_mut();
                        for pending in &errors {
                            typing.add_pending(pending);
                        }
                        constr
                    }
                    None => self.type_check_untyped_args(ctx, &arguments)?,
                };
                let (returned, constr) = self.at_yield(constr, node, block.function.return_type)?;
                self.typing.borrow_mut().add_typing(node, returned);
                Ok((returned, constr))
            }
            None if params_known => {
                self.typing
                    .borrow_mut()
                    .add_error("Ruby::UnexpectedYield", node);
                Ok(self.fallback_to_any(node, ctx.clone()))
            }
            None => {
                let constr = self.type_check_untyped_args(ctx, &arguments)?;
                let any = self.base_of(|k| k.any);
                self.typing.borrow_mut().add_typing(node, any);
                Ok((any, constr))
            }
        }
    }
}

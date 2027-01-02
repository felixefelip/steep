//! Control flow: `if`, `and` and `or`, narrowed by the
//! `LogicTypeInterpreter`.

use steep_types::collections::HashMap;

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use crate::builder::Config;
use crate::construction::{Construction, Context, Note, Pair};
use crate::contents::Arm;
use crate::logic::{Interpreter, Outcome};
use crate::subtyping::R;
use crate::type_env::{Env, TypeEnv};

impl Construction<'_, '_> {
    /// `LogicTypeInterpreter#eval` with the construction's `builder_config`.
    pub(crate) fn logic_eval(
        &mut self,
        ctx: &Context,
        env: &Env,
        node: &Tree,
        self_type: TypeId,
    ) -> Res<(Outcome, Outcome)> {
        let config = Config {
            self_type: Some(ctx.self_type()),
            class_type: ctx.module_type,
            instance_type: ctx.instance_type,
            variable_bounds: ctx.upper_bounds().collect::<HashMap<_, _>>(),
        };
        let typing = self.typing.borrow();
        let mut interpreter = Interpreter {
            builder: &mut *self.builder,
            typing: &*typing,
            config: &config,
            underscore_casts: self.underscore_casts,
            self_type: Some(self_type),
            logic_envs: &typing.logic_envs,
            postconditions: self.postconditions,
        };
        interpreter.eval(env, node)
    }

    fn join_envs(&mut self, ctx: &Context, envs: &[&TypeEnv]) -> TypeEnv {
        ctx.env.join(envs, &mut self.builder.factory.steep)
    }

    /// `join_reachable`.
    fn join_reachable(&mut self, ctx: &Context, results: &[&Outcome]) -> Env {
        let reachable: Vec<&Outcome> = results.iter().copied().filter(|r| !r.unreachable).collect();
        let chosen = if reachable.is_empty() {
            results.to_vec()
        } else {
            reachable
        };
        let envs: Vec<&TypeEnv> = chosen.iter().map(|r| &*r.env).collect();
        std::rc::Rc::new(self.join_envs(ctx, &envs))
    }

    /// `union_type_unify`.
    pub(crate) fn union_type_unify(&mut self, ctx: &Context, types: &[TypeId]) -> Res<TypeId> {
        let types: Vec<TypeId> = types
            .iter()
            .copied()
            .filter(|&t| !self.is_kind(t, |k| k.bot))
            .collect();
        let Some((&first, rest)) = types.split_first() else {
            return Ok(self.base_of(|k| k.bot));
        };
        let mut acc = first;
        for &next in rest {
            acc = if self.untyped(acc) || self.untyped(next) {
                self.builder.factory.steep.union(&[acc, next])
            } else if self.check_relation(ctx, acc, next)?.success() {
                next
            } else if self.check_relation(ctx, next, acc)?.success() {
                acc
            } else {
                self.builder.factory.steep.union(&[acc, next])
            };
        }
        Ok(acc)
    }

    /// `LiteralIntrinsics.computed_truthy?`, on the types the port has.
    fn computed_truthy(&self, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        let k = &steep.k;
        let kind = steep.kind(ty);
        if kind == k.literal {
            return steep.types.text(steep.atom(ty)) != "b:false";
        }
        if kind == k.union {
            return steep.kids(ty).iter().all(|&m| self.computed_truthy(m));
        }
        [
            k.tuple,
            k.regexp_literal,
            k.range_literal,
            k.method_object,
            k.meta_class,
            k.finite_set,
            k.anonymous_class,
            k.object_state,
            k.record,
            k.singleton,
            k.receiver_is_arg,
            k.receiver_is_nil,
            k.not,
            k.arg_is_receiver,
            k.arg_equals_receiver,
            k.arg_is_ancestor,
            k.logic_env,
        ]
        .contains(&kind)
    }

    /// `env`, where the arm that left `skipped` is ruled out only by the
    /// declared type of the condition: RBS leaves out the `nil` an element
    /// read may answer, so what that arm stores in an ivar may be there too.
    fn with_ivars_of_doubtful(
        &mut self,
        ctx: Context,
        (cond, cond_type): (&Tree, TypeId),
        skipped: Option<(TypeId, &TypeEnv)>,
    ) -> Context {
        let Some((ty, skipped)) = skipped else {
            return ctx;
        };
        if self.is_known_truthy(cond, cond_type) || self.is_kind(ty, |k| k.bot) {
            return ctx;
        }
        let mut ivars = Vec::new();
        for (name, &held) in &ctx.env.ivars {
            let other = skipped.name(name).filter(|&other| other != held);
            if let Some(other) = other {
                let either = self.builder.factory.steep.union(&[held, other]);
                ivars.push((name.clone(), either));
            }
        }
        if ivars.is_empty() {
            return ctx;
        }
        ctx.with_env(ctx.env.refine_types(&[], &ivars, &[]))
    }

    /// Whether `cond` is truthy by a value that is known, and not only by
    /// its declared type: what a collection known to hold it answers, or a
    /// type that says the value.
    fn is_known_truthy(&self, cond: &Tree, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        let typing = self.typing.borrow();
        let mut cond = cond;
        while cond.kind == "begin" && cond.children.len() == 1 {
            let Some(inner) = cond.node(0) else { break };
            cond = inner;
        }
        if let Some(call) = typing.call_of(cond) {
            let receiver = steep.kind(call.receiver_type);
            if [steep.k.record, steep.k.tuple, steep.k.object_state].contains(&receiver) {
                return true;
            }
            if call.leaves_nil_out {
                return false;
            }
        }
        self.computed_truthy(ty) || steep.kind(ty) == steep.k.closed_proc
    }

    /// `record_arm`: the arm a conditional `Accumulators` or
    /// `LocalAssignments` reads is decided to take.
    fn record_arm(&mut self, node: &Tree, cond_type: TypeId, truthy: &Outcome, falsy: &Outcome) {
        let id = self.typing.borrow().source_id(node);
        if !self.source.accumulators.branches.contains(&id)
            && !self.source.local_assignments.choices.contains(&id)
        {
            return;
        }
        let arm = if falsy.unreachable && !truthy.unreachable {
            self.computed_truthy(cond_type).then_some(Arm::Then)
        } else if truthy.unreachable && !falsy.unreachable {
            Some(Arm::Else)
        } else {
            None
        };
        self.typing.borrow_mut().add_arm(node, arm);
    }

    /// `for_branch`: the branch's local annotations imported.
    pub(crate) fn for_branch(&mut self, ctx: &Context, node: &Tree) -> Res<Context> {
        let annots = self.annotations_of(ctx, node)?;
        if annots.vars.is_empty() {
            return Ok(ctx.clone());
        }
        let mut annotated = Vec::new();
        for (name, annotation) in &annots.vars {
            if let Some(outer) = ctx.env.name(name) {
                let result = self.check_relation(ctx, *annotation, outer)?;
                if result.failure() {
                    let header = format!(
                        "Type annotation about `{name}` is incompatible since {} <: {} doesn't hold",
                        self.type_s(*annotation),
                        self.type_s(outer)
                    );
                    let note = self.says_failing(header, &result);
                    self.typing.borrow_mut().add_noted_error(
                        "Ruby::IncompatibleAnnotation",
                        node,
                        note,
                    );
                }
            }
            annotated.push((name.clone(), (*annotation, Some(*annotation))));
        }
        Ok(ctx.with_env(ctx.env.merge_locals(&annotated)))
    }

    /// `when :if`.
    pub(crate) fn synthesize_if(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let cond = node.node(0).ok_or("if condition")?;
        let (true_clause, false_clause) = (node.node(1), node.node(2));
        let (cond_type, constr) = self.synthesize(ctx, cond, None, true)?;
        let self_type = constr.self_type();
        let (truthy, falsy) = self.logic_eval(ctx, &constr.env.clone(), cond, self_type)?;
        self.typing.borrow_mut().add_branch_envs(
            node,
            crate::construction::BranchEnvs {
                entry: constr.env.clone(),
                truthy: truthy.env.clone(),
                falsy: falsy.env.clone(),
            },
        );
        self.record_arm(node, cond_type, &truthy, &falsy);

        let true_pair = match true_clause {
            Some(clause) => {
                let branch = constr.with_env((*truthy.env).clone());
                let branch = self.for_branch(&branch, clause)?;
                let branch = self.argument_facts_for_condition(branch, cond);
                self.typing.borrow_mut().set_node_cursor(clause, &branch);
                Some(self.synthesize(&branch, clause, hint, false)?)
            }
            None => None,
        };
        let false_pair = match false_clause {
            Some(clause) => {
                let branch = constr.with_env((*falsy.env).clone());
                let branch = self.for_branch(&branch, clause)?;
                self.typing.borrow_mut().set_node_cursor(clause, &branch);
                Some(self.synthesize(&branch, clause, hint, false)?)
            }
            None => None,
        };

        let mut envs: Vec<Env> = Vec::new();
        if !truthy.unreachable {
            match &true_pair {
                Some((ty, after)) => {
                    if !self.is_kind(*ty, |k| k.bot) {
                        envs.push(after.env.clone());
                    }
                }
                None => envs.push(truthy.env.clone()),
            }
        }
        match &false_pair {
            Some((ty, after)) => {
                if !falsy.unreachable && !self.is_kind(*ty, |k| k.bot) {
                    envs.push(after.env.clone());
                }
            }
            None => {
                if !falsy.unreachable {
                    envs.push(falsy.env.clone());
                }
            }
        }
        let constr = if envs.is_empty() {
            constr
        } else {
            let refs: Vec<&TypeEnv> = envs.iter().map(|e| &**e).collect();
            let joined = constr.env.join(&refs, &mut self.builder.factory.steep);
            constr.with_env(joined)
        };
        let skipped = match &false_pair {
            Some((ty, after)) => (*ty, &*after.env),
            None => (self.base_of(|k| k.nil), &*falsy.env),
        };
        let skipped = (falsy.unreachable && !truthy.unreachable).then_some(skipped);
        let constr = self.with_ivars_of_doubtful(constr, (cond, cond_type), skipped);

        for (unreachable, clause, truthy_clause) in [
            (truthy.unreachable, true_clause, true),
            (falsy.unreachable, false_clause, false),
        ] {
            if let (true, Some(clause)) = (unreachable, clause) {
                let note = Note {
                    actual: None,
                    detail: None,
                    header: None,
                    range: Some(self.unreachable_clause_range(node, clause, truthy_clause)),
                };
                self.typing
                    .borrow_mut()
                    .add_noted_error("Ruby::UnreachableBranch", clause, note);
            }
        }

        let nil = self.base_of(|k| k.nil);
        let true_type = true_pair.as_ref().map_or(nil, |p| p.0);
        let false_type = false_pair.as_ref().map_or(nil, |p| p.0);
        let node_type = if truthy.unreachable && !falsy.unreachable {
            false_type
        } else if falsy.unreachable && !truthy.unreachable {
            true_type
        } else {
            self.union_type_unify(&constr, &[true_type, false_type])?
        };
        let constr = self.with_accumulated_finals(&constr, node)?;
        self.typing.borrow_mut().add_typing(node, node_type);
        Ok((node_type, constr))
    }

    /// `when :and` and `when :or`.
    pub(crate) fn synthesize_and_or(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
        condition: bool,
    ) -> Res<Pair> {
        let and = node.kind == "and";
        let left = node.node(0).ok_or("left operand")?;
        let right = node.node(1).ok_or("right operand")?;
        let left_hint = match (and, hint) {
            (true, hint) => hint,
            (false, Some(hint)) => {
                let nil = self.base_of(|k| k.nil);
                let falsy = self.literal_false();
                Some(self.union_type_unify(ctx, &[hint, nil, falsy])?)
            }
            (false, None) => None,
        };
        let (left_type, constr) = self.synthesize(ctx, left, left_hint, true)?;
        let self_type = ctx.self_type();
        let (left_truthy, left_falsy) =
            self.logic_eval(ctx, &constr.env.clone(), left, self_type)?;

        let (taken, other) = if and {
            (&left_truthy, &left_falsy)
        } else {
            (&left_falsy, &left_truthy)
        };
        let branch = constr.with_env((*taken.env).clone());
        self.typing.borrow_mut().set_node_cursor(right, &branch);
        let branch = self.for_branch(&branch, right)?;
        let right_hint = if and { hint } else { Some(left_truthy.ty) };
        let (right_type, right_ctx) = self.synthesize(&branch, right, right_hint, true)?;
        let (mut right_truthy, mut right_falsy) =
            self.logic_eval(ctx, &right_ctx.env.clone(), right, self_type)?;
        if taken.unreachable {
            right_truthy.unreachable = true;
            right_falsy.unreachable = true;
        }
        let decided = if right_truthy.unreachable && !right_falsy.unreachable {
            right_falsy.ty
        } else if right_falsy.unreachable && !right_truthy.unreachable {
            right_truthy.ty
        } else {
            right_type
        };

        let (env, mut ty): (Env, TypeId) = if taken.unreachable {
            (other.env.clone(), other.ty)
        } else if other.unreachable {
            (right_ctx.env.clone(), decided)
        } else if right_truthy.unreachable && right_falsy.unreachable {
            (other.env.clone(), other.ty)
        } else {
            let joined = self.join_envs(ctx, &[&other.env, &right_ctx.env]);
            let ty = self.builder.factory.steep.union(&[other.ty, decided]);
            (std::rc::Rc::new(joined), ty)
        };
        let joined_case = !taken.unreachable
            && !other.unreachable
            && !(right_truthy.unreachable && right_falsy.unreachable);
        if joined_case && !self.untyped(ty) && !self.is_kind(ty, |k| k.literal) {
            let boolean = self.base_of(|k| k.boolean);
            if self.check_relation(ctx, ty, boolean)?.success() {
                ty = boolean;
            }
        }
        if condition {
            let (truthy, falsy) = if and {
                (
                    right_truthy.env.clone(),
                    self.join_reachable(ctx, &[&left_falsy, &right_falsy]),
                )
            } else {
                (
                    self.join_reachable(ctx, &[&left_truthy, &right_truthy]),
                    right_falsy.env.clone(),
                )
            };
            let mut typing = self.typing.borrow_mut();
            ty = typing.make_logic_env(&mut self.builder.factory.steep, truthy, falsy, ty);
        }
        let constr = right_ctx.with_env((*env).clone());
        let skipped = match (left_falsy.unreachable, and) {
            (true, true) => Some((left_type, &*left_falsy.env)),
            (true, false) => Some((right_type, &*right_ctx.env)),
            (false, _) => None,
        };
        let constr = self.with_ivars_of_doubtful(constr, (left, left_type), skipped);
        self.typing.borrow_mut().add_typing(node, ty);
        Ok((ty, constr))
    }

    fn literal_false(&mut self) -> TypeId {
        let k = self.builder.factory.steep.k.literal;
        self.builder.factory.steep.intern(k, "b:false", &[])
    }
}

impl Construction<'_, '_> {
    /// `check(node, type)`: the node synthesized under `type`, and whether
    /// it fits; a node that does not is typed as `type`.
    /// Where `UnreachableBranch` points for a clause of the `if` `node`: the
    /// `then` (or the keyword) of the clause the condition enters, the
    /// `else` of the other one; the clause itself in a ternary.
    fn unreachable_clause_range(
        &self,
        node: &Tree,
        clause: &Tree,
        truthy_clause: bool,
    ) -> Option<(u32, u32)> {
        let loc = node.loc.as_ref()?;
        let range = match loc.get("keyword") {
            Some(keyword) => {
                let text = &self.source.code[keyword.begin as usize..keyword.end as usize];
                let entered = (text == b"unless") != truthy_clause;
                if entered {
                    loc.get("begin").or(Some(keyword))
                } else {
                    loc.get("else")
                }
            }
            None => clause.loc.as_ref()?.expression,
        };
        range.map(|r| (r.begin, r.end))
    }

    /// `check`: the pair, and the type synthesized where it does not fit.
    fn check_node(
        &mut self,
        ctx: &Context,
        node: &Tree,
        ty: TypeId,
    ) -> Res<(Pair, Option<(TypeId, R)>)> {
        let (actual, after) = self.synthesize(ctx, node, Some(ty), false)?;
        let result = self.check_relation(ctx, actual, ty)?;
        if result.failure() {
            return Ok(((ty, after), Some((actual, result))));
        }
        Ok(((actual, after), None))
    }

    fn break_mismatch(&mut self, expected: TypeId, actual: TypeId, result: &R) -> Note {
        let header = format!(
            "Cannot break with a value of type `{}` because type `{}` is assumed",
            self.type_s(actual),
            self.type_s(expected)
        );
        self.says_failing(header, result)
    }

    /// `when :return`.
    pub(crate) fn synthesize_return(&mut self, ctx: &Context, node: &Tree) -> Res<Pair> {
        let method_return = match &ctx.method {
            Some(method) => Some(self.builder.factory.expand_alias(method.return_type)?),
            None => None,
        };
        let values: Vec<&Tree> = crate::local_assignments::nodes(node).collect();
        let (value_type, constr) = match values.as_slice() {
            [] => (self.base_of(|k| k.nil), ctx.clone()),
            [value] => self.synthesize(ctx, value, method_return, false)?,
            _ => self.synthesize_array(ctx, node, method_return)?,
        };
        let answered = match &ctx.method {
            Some(method) => self.body_answer(method.node)?.is_some(),
            None => false,
        };
        if let (Some(expected), Some(method), false) = (method_return, &ctx.method, answered) {
            let result = if self.is_kind(expected, |k| k.void) {
                R::Success
            } else {
                self.check_relation(&constr, value_type, expected)?
            };
            if result.failure() {
                let (actual, expected_s) = (self.type_s(value_type), self.type_s(expected));
                let (class, header) = if method.name.ends_with('=') {
                    (
                        "Ruby::SetterReturnTypeMismatch",
                        format!(
                            "The setter method `{}` cannot return a value of type `{actual}` because declared as type `{expected_s}`",
                            method.name
                        ),
                    )
                } else {
                    (
                        "Ruby::ReturnTypeMismatch",
                        format!(
                            "The method cannot return a value of type `{actual}` because declared as type `{expected_s}`"
                        ),
                    )
                };
                let note = self.says_failing(header, &result);
                self.typing.borrow_mut().add_noted_error(class, node, note);
            }
        }
        self.typing
            .borrow_mut()
            .add_jump_env(node, constr.env.clone());
        let bot = self.base_of(|k| k.bot);
        self.typing.borrow_mut().add_typing(node, bot);
        Ok((bot, constr))
    }

    /// `when :break`.
    pub(crate) fn synthesize_break(&mut self, ctx: &Context, node: &Tree) -> Res<Pair> {
        let value = node.node(0);
        match ctx.break_context {
            Some((break_type, _)) => match value {
                Some(value) => {
                    if let (_, Some((actual, result))) = self.check_node(ctx, value, break_type)? {
                        let note = self.break_mismatch(break_type, actual, &result);
                        self.typing.borrow_mut().add_noted_error(
                            "Ruby::BreakTypeMismatch",
                            node,
                            note,
                        );
                    }
                }
                None => {
                    if !self.is_kind(break_type, |k| k.bot) {
                        let nil = self.base_of(|k| k.nil);
                        let result = self.check_relation(ctx, nil, break_type)?;
                        if result.failure() {
                            let header = format!(
                                "Breaking without a value may result an error because a value of type `{}` is expected",
                                self.type_s(break_type)
                            );
                            let note = self.says_failing(header, &result);
                            self.typing.borrow_mut().add_noted_error(
                                "Ruby::ImplicitBreakValueMismatch",
                                node,
                                note,
                            );
                        }
                    }
                }
            },
            None => {
                if let Some(value) = value {
                    self.synthesize(ctx, value, None, false)?;
                }
                self.typing
                    .borrow_mut()
                    .add_error("Ruby::UnexpectedJump", node);
            }
        }
        self.typing.borrow_mut().add_jump_env(node, ctx.env.clone());
        let bot = self.base_of(|k| k.bot);
        self.typing.borrow_mut().add_typing(node, bot);
        Ok((bot, ctx.clone()))
    }

    /// `when :next`.
    pub(crate) fn synthesize_next(&mut self, ctx: &Context, node: &Tree) -> Res<Pair> {
        let value = node.node(0);
        match ctx.break_context {
            Some((_, Some(next_type))) => {
                let next_type = self
                    .builder
                    .factory
                    .deep_expand_alias(next_type)?
                    .unwrap_or(next_type);
                let misfit = match value {
                    Some(value) => self.check_node(ctx, value, next_type)?.1,
                    None => {
                        let nil = self.base_of(|k| k.nil);
                        let result = self.check_relation(ctx, nil, next_type)?;
                        result.failure().then_some((nil, result))
                    }
                };
                if let Some((actual, result)) = misfit {
                    let note = self.break_mismatch(next_type, actual, &result);
                    self.typing
                        .borrow_mut()
                        .add_noted_error("Ruby::BreakTypeMismatch", node, note);
                }
            }
            Some((_, None)) => {
                if let Some(value) = value {
                    self.synthesize(ctx, value, None, false)?;
                    self.typing
                        .borrow_mut()
                        .add_error("Ruby::UnexpectedJumpValue", node);
                }
            }
            None => {
                if let Some(value) = value {
                    self.synthesize(ctx, value, None, false)?;
                }
                self.typing
                    .borrow_mut()
                    .add_error("Ruby::UnexpectedJump", node);
            }
        }
        let bot = self.base_of(|k| k.bot);
        self.typing.borrow_mut().add_typing(node, bot);
        Ok((bot, ctx.clone()))
    }
}

impl Construction<'_, '_> {
    /// `when :dstr, :xstr` and `when :dsym`: each part typed on its own, and
    /// the string or symbol `LiteralSyntax` folds the parts to, if any.
    pub(crate) fn synthesize_dstr(&mut self, ctx: &Context, node: &Tree) -> Res<Pair> {
        for child in crate::local_assignments::nodes(node) {
            self.synthesize(ctx, child, None, false)?;
        }
        let literal = match node.kind {
            "dstr" => self.literal_texts(node).map(|texts| {
                texts
                    .into_iter()
                    .map(crate::literal::Value::Str)
                    .collect::<Vec<_>>()
            }),
            "dsym" => self.literal_texts(node).map(|texts| {
                texts
                    .into_iter()
                    .map(crate::literal::Value::Sym)
                    .collect::<Vec<_>>()
            }),
            _ => None,
        };
        let ty = match literal {
            Some(values) => {
                let steep = &mut self.builder.factory.steep;
                let members: Option<Vec<TypeId>> = values
                    .iter()
                    .map(|value| crate::literal::folded_type(steep, value))
                    .collect();
                match members {
                    Some(members) => steep.union(&members),
                    None => return Err("a literal the port cannot write".to_string()),
                }
            }
            None => self.instance(if node.kind == "dsym" {
                "::Symbol"
            } else {
                "::String"
            }),
        };
        self.typing.borrow_mut().add_typing(node, ty);
        Ok((ty, ctx.clone()))
    }

    /// `LiteralSyntax.texts`: every text the parts may join to.
    fn literal_texts(&mut self, node: &Tree) -> Option<Vec<Vec<u8>>> {
        let parts: Vec<&Tree> = crate::local_assignments::nodes(node).collect();
        self.literal_texts_of(&parts)
    }

    pub(crate) fn literal_texts_of(&mut self, parts: &[&Tree]) -> Option<Vec<Vec<u8>>> {
        let mut prefixes: Vec<Vec<u8>> = vec![Vec::new()];
        for &part in parts {
            let pieces = self.literal_pieces(part)?;
            let mut next = Vec::new();
            for prefix in &prefixes {
                for piece in &pieces {
                    let mut text = prefix.clone();
                    text.extend_from_slice(piece);
                    next.push(text);
                }
            }
            prefixes = next;
        }
        let mut unique: Vec<Vec<u8>> = Vec::new();
        for text in prefixes {
            if !unique.contains(&text) {
                unique.push(text);
            }
        }
        Some(unique)
    }

    /// `LiteralSyntax.pieces`.
    fn literal_pieces(&mut self, part: &Tree) -> Option<Vec<Vec<u8>>> {
        use steep_syntax::Child;
        if part.kind == "str" {
            return match part.children.first() {
                Some(Child::Str(text)) => Some(vec![text.clone()]),
                _ => None,
            };
        }
        if part.kind == "begin" && part.children.len() == 1 {
            if let Some(written) = part.node(0) {
                match (written.kind, written.children.first()) {
                    ("str", Some(Child::Str(text))) => return Some(vec![text.clone()]),
                    ("sym", Some(Child::Sym(name))) => return Some(vec![name.clone()]),
                    ("int", Some(Child::Int(text))) => return Some(vec![text.as_bytes().to_vec()]),
                    _ => {}
                }
            }
        }
        let ty = self.typing.borrow().type_of(part)?;
        let steep = &self.builder.factory.steep;
        let members: Vec<TypeId> = if steep.kind(ty) == steep.k.union {
            steep.kids(ty).to_vec()
        } else {
            vec![ty]
        };
        members
            .into_iter()
            .map(|member| {
                if steep.kind(member) != steep.k.literal {
                    return None;
                }
                match crate::literal::operand_value(steep, member)? {
                    crate::literal::Value::Str(text) | crate::literal::Value::Sym(text) => {
                        Some(text)
                    }
                    crate::literal::Value::Int(text) => Some(text.into_bytes()),
                    crate::literal::Value::Bool(value) => Some(value.to_string().into_bytes()),
                    _ => None,
                }
            })
            .collect()
    }
}

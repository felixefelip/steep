//! `case`/`when`: `TypeInference::CaseWhen`.

use std::rc::Rc;

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::construction::{CallKind, Construction, Context, Pair};
use crate::logic::{LogicTyping, Outcome};
use crate::type_env::{Env, PureCall, TypeEnv};

/// What a `case` leaves: the type and env of each branch it may end in.
type Branches = (Vec<TypeId>, Vec<Env>);

/// `rewrite_condition_node`: the call a `case` subject reads, if it is one
/// the clauses may narrow, and the node that stores the subject in the
/// case's local, as each `when` test reads it.
fn rewrite_condition_node<'t>(variable: &str, node: &'t Tree) -> (Option<&'t Tree>, Tree) {
    let lvar = |loc: &Tree| Tree {
        kind: "lvar",
        children: vec![Child::Sym(variable.as_bytes().to_vec())],
        loc: loc.loc.clone(),
    };
    match node.kind {
        "lvasgn" => {
            let Some(rhs) = node.node(1) else {
                return (Some(node), lvar(node));
            };
            let (value, rhs) = rewrite_condition_node(variable, rhs);
            let mut children = node.children.clone();
            children[1] = Child::Node(rhs);
            (
                value,
                Tree {
                    children,
                    ..node.clone()
                },
            )
        }
        "lvar" => (
            None,
            Tree {
                kind: "lvasgn",
                children: vec![node.children[0].clone(), Child::Node(lvar(node))],
                loc: node.loc.clone(),
            },
        ),
        "begin" => {
            let Some(Child::Node(last)) = node.children.last() else {
                return (Some(node), lvar(node));
            };
            let (value, last) = rewrite_condition_node(variable, last);
            let mut children = node.children.clone();
            *children.last_mut().expect("a last statement") = Child::Node(last);
            (
                value,
                Tree {
                    children,
                    ..node.clone()
                },
            )
        }
        _ => (Some(node), lvar(node)),
    }
}

impl Construction<'_, '_> {
    /// `when :case`.
    pub(crate) fn synthesize_case(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
        condition: bool,
    ) -> Res<Pair> {
        let (types, envs) = match node.node(0) {
            Some(subject) => self.case_when(ctx, node, subject, hint, condition)?,
            None => self.case_conditions(ctx, node, hint)?,
        };
        let constr = if envs.is_empty() {
            ctx.clone()
        } else {
            let envs: Vec<&TypeEnv> = envs.iter().map(|e| &**e).collect();
            ctx.with_env(ctx.env.join(&envs, &mut self.builder.factory.steep))
        };
        let ty = if types.is_empty() {
            self.base_of(|k| k.bot)
        } else {
            self.union_type_unify(ctx, &types)?
        };
        self.typing.borrow_mut().add_typing(node, ty);
        Ok((ty, constr))
    }

    fn when_clauses(node: &Tree) -> Vec<&Tree> {
        let last = node.children.len().saturating_sub(1);
        (1..last).filter_map(|i| node.node(i)).collect()
    }

    fn else_node(node: &Tree) -> Option<&Tree> {
        node.node(node.children.len().saturating_sub(1))
            .filter(|_| node.children.len() > 1)
    }

    /// `when` tests followed by the body, if any.
    fn when_parts(clause: &Tree) -> (Vec<&Tree>, Option<&Tree>) {
        let last = clause.children.len().saturating_sub(1);
        let tests = (0..last).filter_map(|i| clause.node(i)).collect();
        (tests, clause.node(last))
    }

    fn unreachable_value(
        &mut self,
        ctx: &Context,
        ty: TypeId,
        at: &Tree,
        location: Option<steep_syntax::builder::Range>,
    ) -> Res<()> {
        let bot = self.base_of(|k| k.bot);
        if self.untyped(ty) || self.check_relation(ctx, ty, bot)?.failure() {
            let note = self.unreachable_value_note(ty, location);
            self.typing
                .borrow_mut()
                .add_noted_error("Ruby::UnreachableValueBranch", at, note);
        }
        Ok(())
    }

    /// `Diagnostic::Ruby::UnreachableValueBranch`.
    fn unreachable_value_note(
        &self,
        ty: TypeId,
        location: Option<steep_syntax::builder::Range>,
    ) -> crate::construction::Note {
        crate::construction::Note {
            actual: None,
            detail: None,
            header: Some(format!(
                "The branch may evaluate to a value of `{}` but unreachable",
                self.type_s(ty)
            )),
            range: Some(location.map(|r| (r.begin, r.end))),
        }
    }

    /// `CaseWhen.type_check_conditions`: a `case` with no subject.
    fn case_conditions(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Branches> {
        let mut results: Vec<Pair> = Vec::new();
        let mut condition_ctx = ctx.clone();
        let mut falls_through = true;
        for clause in Self::when_clauses(node) {
            let clause_ctx = condition_ctx.clone();
            let entered = falls_through;
            let (tests, body) = Self::when_parts(clause);
            let mut body_envs: Vec<Env> = Vec::new();
            let mut reachable = false;
            for test in tests {
                condition_ctx = self.synthesize(&condition_ctx, test, None, true)?.1;
                let env = condition_ctx.env.clone();
                let (truthy, falsy) = self.logic_eval(ctx, &env, test, ctx.self_type())?;
                condition_ctx = condition_ctx.with_env((*falsy.env).clone());
                body_envs.push(truthy.env);
                reachable |= !truthy.unreachable;
                falls_through &= !falsy.unreachable;
            }
            let result = match body {
                Some(body) => {
                    let envs: Vec<&TypeEnv> = body_envs.iter().map(|e| &**e).collect();
                    let joined = clause_ctx.env.join(&envs, &mut self.builder.factory.steep);
                    let branch = self.for_branch(&clause_ctx.with_env(joined), body)?;
                    self.typing.borrow_mut().set_node_cursor(body, &branch);
                    self.synthesize(&branch, body, hint, false)?
                }
                None => (self.base_of(|k| k.nil), clause_ctx),
            };
            if entered && reachable {
                results.push(result);
            } else {
                self.typing.borrow_mut().add_dead_clause(clause);
                if entered && !self.is_kind(result.0, |k| k.bot) {
                    let keyword = clause.loc.as_ref().and_then(|loc| loc.get("keyword"));
                    let note = self.unreachable_value_note(result.0, keyword);
                    self.typing.borrow_mut().add_noted_error(
                        "Ruby::UnreachableValueBranch",
                        clause,
                        note,
                    );
                }
            }
        }
        let otherwise = match Self::else_node(node) {
            Some(els) => self.synthesize(&condition_ctx, els, hint, false)?,
            None => (self.base_of(|k| k.nil), condition_ctx),
        };
        if falls_through {
            results.push(otherwise);
        }
        results.retain(|(ty, _)| !self.is_kind(*ty, |k| k.bot));
        Ok((
            results.iter().map(|r| r.0).collect(),
            results.into_iter().map(|r| r.1.env).collect(),
        ))
    }

    /// `CaseWhen.type_check`: a `case` over a subject, held in a local each
    /// `pattern === subject` test reads.
    fn case_when(
        &mut self,
        ctx: &Context,
        node: &Tree,
        subject: &Tree,
        hint: Option<TypeId>,
        condition: bool,
    ) -> Res<Branches> {
        let (subject_type, constr) = self.synthesize(ctx, subject, None, false)?;
        let variable = self.typing.borrow_mut().case_variable();
        let (value_node, assignment) = rewrite_condition_node(&variable, subject);
        let assignment = Box::new(assignment);
        let kept: *const Tree = &*assignment;
        self.typing.borrow_mut().keep(assignment);
        // SAFETY: the typing keeps the node for the rest of the check.
        let assignment = unsafe { &*kept };
        let initial = constr.with_env(
            constr
                .env
                .merge_locals(&[(variable.clone(), (subject_type, None))]),
        );
        let case = Case {
            initial: &initial,
            value_node,
            variable: &variable,
        };

        let arg_facts = match subject.kind {
            "lvar" => match crate::construction::sym(subject.children.first()) {
                Some(param) => self.argument_partitions(ctx, &param),
                None => Vec::new(),
            },
            _ => Vec::new(),
        };
        let mut clause_results: Vec<(Outcome, Outcome)> = Vec::new();
        for clause in Self::when_clauses(node) {
            let (clause_ctx, unreachable) = case.latest(&clause_results);
            let (patterns, body) = Self::when_parts(clause);
            let keys: Vec<String> = patterns
                .iter()
                .filter_map(|pattern| crate::postcondition_calls::literal_key(pattern))
                .collect();
            let mut pattern_results: Vec<(Outcome, Outcome)> = Vec::new();
            for pattern in patterns {
                let (latest_ctx, _) = match pattern_results.last() {
                    Some((_, falsy)) => {
                        (clause_ctx.with_env((*falsy.env).clone()), falsy.unreachable)
                    }
                    None => (clause_ctx.clone(), unreachable),
                };
                pattern_results.push(self.case_test(ctx, &latest_ctx, pattern, assignment)?);
            }

            let type_envs: Vec<&TypeEnv> = pattern_results.iter().map(|(t, _)| &*t.env).collect();
            let joined = clause_ctx
                .env
                .join(&type_envs, &mut self.builder.factory.steep);
            let joined = self
                .propagate_value_node_type(&case, &joined)
                .unwrap_or(joined);
            let body_unreachable =
                unreachable || pattern_results.iter().all(|(truthy, _)| truthy.unreachable);
            let body_ctx = clause_ctx.with_env(joined);
            let (ty, body_ctx) = match body {
                Some(body) => {
                    let branch = self.for_branch(&body_ctx, body)?;
                    let branch = if arg_facts.is_empty() {
                        branch
                    } else {
                        self.apply_argument_facts(branch, &arg_facts, &keys)
                    };
                    self.typing.borrow_mut().set_node_cursor(body, &branch);
                    self.synthesize(&branch, body, hint, condition)?
                }
                None => (self.base_of(|k| k.nil), body_ctx),
            };
            let (_, last_falsy) = pattern_results.last().ok_or("a when pattern")?;
            let next = Outcome {
                env: last_falsy.env.clone(),
                ty: self.base_of(|k| k.any),
                unreachable: unreachable || last_falsy.unreachable,
            };
            let body_result = Outcome {
                env: body_ctx.env,
                ty,
                unreachable: body_unreachable,
            };
            if body_result.unreachable {
                self.typing.borrow_mut().add_dead_clause(clause);
                let keyword = clause.loc.as_ref().and_then(|loc| loc.get("keyword"));
                self.unreachable_value(&initial, ty, clause, keyword)?;
            }
            clause_results.push((body_result, next));
        }

        let mut else_result = None;
        let has_else = node
            .loc
            .as_ref()
            .is_some_and(|loc| loc.get("else").is_some());
        if has_else {
            let (latest_ctx, unreachable) = case.latest(&clause_results);
            let env = self
                .propagate_value_node_type(&case, &latest_ctx.env)
                .unwrap_or_else(|| (*latest_ctx.env).clone());
            let latest_ctx = latest_ctx.with_env(env);
            let else_node = Self::else_node(node);
            let result = match else_node {
                Some(els) => self.synthesize(&latest_ctx, els, hint, condition)?,
                None => (self.base_of(|k| k.nil), latest_ctx),
            };
            if unreachable {
                if let Some(els) = else_node {
                    self.typing.borrow_mut().add_dead_clause(els);
                }
                let else_loc = node.loc.as_ref().and_then(|loc| loc.get("else"));
                self.unreachable_value(&initial, result.0, else_node.unwrap_or(node), else_loc)?;
            }
            else_result = Some(result);
        }

        let (next_ctx, next_unreachable) = case.latest(&clause_results);
        let mut results: Vec<(TypeId, Env)> = clause_results
            .into_iter()
            .filter(|(body, _)| !body.unreachable)
            .map(|(body, _)| (body.ty, body.env))
            .collect();
        if !next_unreachable {
            results.push(match else_result {
                Some((ty, after)) => (ty, after.env),
                None => (self.base_of(|k| k.nil), next_ctx.env),
            });
        }
        results.retain(|(ty, _)| !self.is_kind(*ty, |k| k.bot));
        Ok(results.into_iter().unzip())
    }

    /// `WhenPatterns#add_pattern`: `pattern === subject`, typed in `ctx`
    /// and narrowed by the interpreter. Every test of a `case` reads the one
    /// subject node, so what the last one typed it is what each one records.
    fn case_test(
        &mut self,
        outer: &Context,
        ctx: &Context,
        pattern: &Tree,
        assignment: &Tree,
    ) -> Res<(Outcome, Outcome)> {
        let test = Box::new(Tree {
            kind: "send",
            children: vec![
                Child::Node(pattern.clone()),
                Child::Sym(b"===".to_vec()),
                Child::Node(assignment.clone()),
            ],
            loc: pattern.loc.clone(),
        });
        let copy = test.node(0).expect("the pattern");
        self.typing.borrow().share(pattern, copy);
        self.typing
            .borrow()
            .share(assignment, test.node(2).expect("the subject"));
        let result = self.synthesize(ctx, &test, None, false).and_then(|_| {
            let env = ctx.env.clone();
            self.logic_eval(outer, &env, &test, outer.self_type())
        });
        let mut typing = self.typing.borrow_mut();
        typing.unshare(copy);
        typing.keep(test);
        result
    }

    /// `propagate_value_node_type`: the call the subject reads, known to
    /// hold what the case's local holds.
    fn propagate_value_node_type(&mut self, case: &Case<'_>, env: &TypeEnv) -> Option<TypeEnv> {
        let value_node = case.value_node?;
        let call = self.typing.borrow().call_of(value_node).cloned()?;
        if call.kind != CallKind::Typed {
            return None;
        }
        env.node(value_node)?;
        let reach = self.pure_reach(
            true,
            &call.decl_names,
            call.receiver_type,
            value_node,
            value_node.node(0),
        );
        Some(env.merge_pure_call(PureCall {
            node: Rc::new(value_node.clone()),
            return_type: call.return_type,
            ty: env.name(case.variable),
            receiver_type: Some(call.receiver_type),
            reach: Some(reach),
        }))
    }
}

struct Case<'c> {
    initial: &'c Context,
    value_node: Option<&'c Tree>,
    variable: &'c str,
}

impl Case<'_> {
    /// `latest_result`: where the next clause starts, after every one before
    /// it failed.
    fn latest(&self, clause_results: &[(Outcome, Outcome)]) -> (Context, bool) {
        match clause_results.last() {
            Some((_, falsy)) => (
                self.initial.with_env((*falsy.env).clone()),
                falsy.unreachable,
            ),
            None => (self.initial.clone(), false),
        }
    }
}

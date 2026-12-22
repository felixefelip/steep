//! `Steep::TypeInference::LogicTypeInterpreter`: what a condition being
//! truthy or falsy tells about the env, given the types `typing` has already
//! given its nodes.
//!
//! The postconditions it consults (`apply_postconditions`,
//! `returns_ivar_of`) are in `logic_postconditions`.

use std::cell::RefCell;
use std::rc::Rc;
use steep_types::collections::HashMap;

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::builder::{Builder, Config};
use crate::subtyping::Constraints;
use crate::type_env::{Env, TypeEnv};

/// What `typing` answers for a typed call: `call_of`.
#[derive(Clone, Debug)]
pub struct Call {
    pub method_name: String,
    pub return_type: TypeId,
    /// `factory.method_type` of each of its method decls.
    pub decls: Vec<TypeId>,
    /// The `Type#method` names of its method decls.
    pub decl_names: Vec<String>,
}

/// What the interpreter reads of `typing`: each node's type and typed call.
pub trait LogicTyping {
    fn logic_type_of(&self, node: *const Tree) -> Option<TypeId>;
    fn logic_call_of(&self, node: *const Tree) -> Option<Call>;
    /// The nodes of a copy that Ruby would have shared with the original
    /// (`node.updated` keeps its children), mapped to the originals while the
    /// copy is in use.
    fn shared(&self) -> &RefCell<HashMap<*const Tree, *const Tree>>;

    fn identity(&self, node: &Tree) -> *const Tree {
        let node = node as *const Tree;
        self.shared().borrow().get(&node).copied().unwrap_or(node)
    }

    fn type_of(&self, node: &Tree) -> Res<TypeId> {
        self.logic_type_of(self.identity(node))
            .ok_or_else(|| format!("no type for `{}`", node.kind))
    }

    fn call_of(&self, node: &Tree) -> Option<Call> {
        self.logic_call_of(self.identity(node))
    }

    /// Lets the children of `copy` answer as those of `original` do.
    fn share_children(&self, original: &Tree, copy: &Tree) {
        let mut shared = self.shared().borrow_mut();
        let pairs = original.children.iter().zip(&copy.children);
        let mut stack: Vec<(&Tree, &Tree)> = pairs
            .filter_map(|pair| match pair {
                (Child::Node(o), Child::Node(c)) => Some((o, c)),
                _ => None,
            })
            .collect();
        while let Some((o, c)) = stack.pop() {
            let target = shared.get(&(o as *const Tree)).copied().unwrap_or(o);
            shared.insert(c as *const Tree, target);
            stack.extend(
                o.children
                    .iter()
                    .zip(&c.children)
                    .filter_map(|pair| match pair {
                        (Child::Node(o), Child::Node(c)) => Some((o, c)),
                        _ => None,
                    }),
            );
        }
    }

    /// Lets `copy` and its children answer as `original` and its children
    /// do.
    fn share(&self, original: &Tree, copy: &Tree) {
        let target = self.identity(original);
        self.shared()
            .borrow_mut()
            .insert(copy as *const Tree, target);
        self.share_children(original, copy);
    }

    fn unshare(&self, copy: &Tree) {
        self.shared().borrow_mut().remove(&(copy as *const Tree));
        self.unshare_children(copy);
    }

    fn unshare_children(&self, copy: &Tree) {
        let mut shared = self.shared().borrow_mut();
        let mut stack: Vec<&Tree> = vec![copy];
        while let Some(node) = stack.pop() {
            for child in &node.children {
                if let Child::Node(child) = child {
                    shared.remove(&(child as *const Tree));
                    stack.push(child);
                }
            }
        }
    }
}

/// `Typing`, read only: the type and the typed call of each node, by
/// identity.
#[derive(Default)]
pub struct Typing {
    pub types: HashMap<*const Tree, TypeId>,
    pub calls: HashMap<*const Tree, Call>,
    /// The nodes of a copy that Ruby would have shared with the original
    /// (`node.updated` keeps its children), mapped to the originals while the
    /// copy is in use.
    shared: RefCell<HashMap<*const Tree, *const Tree>>,
}

impl LogicTyping for Typing {
    fn logic_type_of(&self, node: *const Tree) -> Option<TypeId> {
        self.types.get(&node).copied()
    }

    fn logic_call_of(&self, node: *const Tree) -> Option<Call> {
        self.calls.get(&node).cloned()
    }

    fn shared(&self) -> &RefCell<HashMap<*const Tree, *const Tree>> {
        &self.shared
    }
}

/// `LogicTypeInterpreter::Result`.
#[derive(Clone, Debug)]
pub struct Outcome {
    pub env: Env,
    pub ty: TypeId,
    pub unreachable: bool,
}

impl Outcome {
    fn new(ty: TypeId, env: Env, unreachable: bool) -> Outcome {
        Outcome {
            env,
            ty,
            unreachable,
        }
    }
}

pub struct Interpreter<'i, 'a> {
    pub builder: &'i mut Builder<'a>,
    pub typing: &'i dyn LogicTyping,
    pub config: &'i Config,
    pub underscore_casts: bool,
    pub self_type: Option<TypeId>,
    /// The truthy and falsy envs of each `Logic::Env` type.
    pub logic_envs: &'i HashMap<TypeId, (Env, Env)>,
    /// The project's `Postconditions::Store`.
    pub postconditions: &'i crate::postconditions::Store,
}

fn sym(child: Option<&Child>) -> Option<String> {
    match child {
        Some(Child::Sym(name)) => Some(String::from_utf8_lossy(name).into_owned()),
        _ => None,
    }
}

fn kid(node: &Tree, index: usize) -> Option<&Tree> {
    node.node(index)
}

fn arguments(node: &Tree) -> Vec<&Tree> {
    node.children
        .iter()
        .skip(2)
        .filter_map(|c| match c {
            Child::Node(t) => Some(t),
            _ => None,
        })
        .collect()
}

impl Interpreter<'_, '_> {
    fn steep(&mut self) -> &mut crate::types::Steep {
        &mut self.builder.factory.steep
    }

    fn kind_is(&self, ty: TypeId, kind: steep_types::Symbol) -> bool {
        self.builder.factory.steep.kind(ty) == kind
    }

    fn text(&self, ty: TypeId) -> String {
        let steep = &self.builder.factory.steep;
        steep.types.text(steep.atom(ty)).to_string()
    }

    fn base(&mut self, kind: fn(&crate::types::Kinds) -> steep_types::Symbol) -> TypeId {
        let k = kind(&self.builder.factory.steep.k);
        self.steep().base(k)
    }

    fn literal(&mut self, atom: &str) -> TypeId {
        let k = self.builder.factory.steep.k.literal;
        self.steep().intern(k, atom, &[])
    }

    fn truthy_literal(&mut self) -> TypeId {
        self.literal("b:true")
    }

    fn falsy_literal(&mut self) -> TypeId {
        self.literal("b:false")
    }

    fn bot(&mut self) -> TypeId {
        self.base(|k| k.bot)
    }

    fn union(&mut self, types: &[TypeId]) -> TypeId {
        self.steep().union(types)
    }

    pub(crate) fn partition(&mut self, ty: TypeId) -> Res<(Option<TypeId>, Option<TypeId>)> {
        self.builder.factory.partition_union(ty)
    }

    fn cast_lvar(&self, name: &str) -> bool {
        name == "__any__" || name == "__skip__" || (name == "_" && self.underscore_casts)
    }

    fn is_logic(&self, ty: TypeId) -> bool {
        self.builder.factory.steep.is_logic(ty)
    }

    /// `Union.used_as_untyped?`.
    fn used_as_untyped(&self, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        let any = |t: TypeId| steep.kind(t) == steep.k.any;
        any(ty) || (steep.kind(ty) == steep.k.union && steep.kids(ty).iter().any(|&t| any(t)))
    }

    fn nilable(&self, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        let nil = |t: TypeId| steep.kind(t) == steep.k.nil;
        nil(ty) || (steep.kind(ty) == steep.k.union && steep.kids(ty).iter().any(|&t| nil(t)))
    }

    /// `LogicTypeInterpreter#guess_type_from_method`.
    fn guess_type_from_method(&mut self, node: &Tree) -> Option<TypeId> {
        if node.kind != "send" {
            return None;
        }
        let k = self.builder.factory.steep.k;
        let kind = match sym(node.children.get(1))?.as_str() {
            "is_a?" | "kind_of?" | "instance_of?" => k.receiver_is_arg,
            "nil?" => k.receiver_is_nil,
            "!" => k.not,
            "===" => k.arg_is_receiver,
            _ => return None,
        };
        Some(self.steep().base(kind))
    }

    pub fn eval(&mut self, env: &Env, node: &Tree) -> Res<(Outcome, Outcome)> {
        self.evaluate_node(env, node, None)
    }

    fn refined(env: &Env, ty: TypeId, refine: impl FnOnce(&TypeEnv) -> TypeEnv) -> Outcome {
        Outcome::new(ty, Rc::new(refine(env)), false)
    }

    fn evaluate_node(
        &mut self,
        env: &Env,
        node: &Tree,
        ty: Option<TypeId>,
    ) -> Res<(Outcome, Outcome)> {
        let mut ty = match ty {
            Some(ty) => ty,
            None => self.typing.type_of(node)?,
        };

        if let Some((truthy_env, falsy_env)) = self.logic_envs.get(&ty).cloned() {
            let inner = self.builder.factory.steep.kids(ty)[0];
            let (truthy, falsy) = self.partition(inner)?;
            let (t, f) = (self.truthy_literal(), self.falsy_literal());
            return Ok((
                Outcome::new(truthy.unwrap_or(t), truthy_env, truthy.is_none()),
                Outcome::new(falsy.unwrap_or(f), falsy_env, falsy.is_none()),
            ));
        }
        let k = self.builder.factory.steep.k;
        if self.kind_is(ty, k.bot) {
            return Ok((
                Outcome::new(ty, env.clone(), true),
                Outcome::new(ty, env.clone(), true),
            ));
        }
        if self.kind_is(ty, k.var) {
            let name = self.builder.factory.steep.atom(ty);
            if let Some(&bound) = self.config.variable_bounds.get(&name) {
                ty = bound;
            }
        }

        match node.kind {
            "lvar" | "ivar" => {
                let name = sym(node.children.first()).ok_or("variable name")?;
                let ivar = node.kind == "ivar";
                let (truthy, falsy) = self.partition(ty)?;
                let result = |part: Option<TypeId>| match part {
                    Some(part) => Self::refined(env, part, |e| {
                        if ivar {
                            e.refine_types(&[], &[(name.clone(), part)], &[])
                        } else {
                            e.refine_types(&[(name.clone(), part)], &[], &[])
                        }
                    }),
                    None => Outcome::new(ty, env.clone(), true),
                };
                return Ok((result(truthy), result(falsy)));
            }
            "lvasgn" => {
                let name = sym(node.children.first()).ok_or("local name")?;
                if self.cast_lvar(&name) {
                    return Ok((
                        Outcome::new(ty, env.clone(), false),
                        Outcome::new(ty, env.clone(), false),
                    ));
                }
                let rhs = kid(node, 1).ok_or("assigned value")?;
                return self.evaluate_assigned(env, node, rhs);
            }
            "masgn" => {
                let rhs = kid(node, 1).ok_or("assigned value")?;
                return self.evaluate_assigned(env, node, rhs);
            }
            "begin" => {
                let last = match node.children.last() {
                    Some(Child::Node(last)) => last,
                    _ => return Err("an empty begin".to_string()),
                };
                return self.evaluate_node(env, last, None);
            }
            "csend" => {
                if self.used_as_untyped(ty) {
                    ty = self.guess_type_from_method(node).unwrap_or(ty);
                }
                let receiver = kid(node, 0).ok_or("csend receiver")?;
                self.typing.type_of(receiver)?;
                let (truthy_receiver, falsy_receiver) = self.evaluate_node(env, receiver, None)?;
                let (truthy_type, _) = self.partition(ty)?;
                let as_send = node.clone().retyped("send");
                self.typing.share_children(node, &as_send);
                let evaluated = self.evaluate_node(
                    &truthy_receiver.env,
                    &as_send,
                    Some(truthy_type.unwrap_or(ty)),
                );
                self.typing.unshare_children(&as_send);
                let (mut truthy, falsy) = evaluated?;
                if truthy_receiver.unreachable {
                    truthy.unreachable = true;
                }
                let joined = env.join(&[&falsy_receiver.env, &falsy.env], self.steep());
                let falsy = Outcome::new(
                    falsy.ty,
                    Rc::new(joined),
                    falsy.unreachable && falsy_receiver.unreachable,
                );
                return Ok((truthy, falsy));
            }
            "send" => {
                if self.used_as_untyped(ty) {
                    ty = self.guess_type_from_method(node).unwrap_or(ty);
                }
                let receiver = kid(node, 0);
                if self.is_logic(ty) {
                    let args = arguments(node);
                    if let Some(results) = self.evaluate_method_call(env, ty, receiver, &args)? {
                        return Ok(results);
                    }
                    if let Some(equality) = self.equality_narrowed_env(env, node)? {
                        let boolean = self.base(|k| k.boolean);
                        return Ok((
                            Outcome::new(boolean, equality, false),
                            Outcome::new(boolean, env.clone(), false),
                        ));
                    }
                } else {
                    return self.evaluate_send(env, node, ty, receiver);
                }
            }
            _ => {}
        }

        let (truthy, falsy) = self.partition(ty)?;
        let bot = self.bot();
        Ok((
            Outcome::new(truthy.unwrap_or(bot), env.clone(), truthy.is_none()),
            Outcome::new(falsy.unwrap_or(bot), env.clone(), falsy.is_none()),
        ))
    }

    fn evaluate_assigned(&mut self, env: &Env, node: &Tree, rhs: &Tree) -> Res<(Outcome, Outcome)> {
        let (truthy, falsy) = self.evaluate_node(env, rhs, None)?;
        let truthy_env = self.evaluate_assignment(node, &truthy.env, truthy.ty)?;
        let falsy_env = self.evaluate_assignment(node, &falsy.env, falsy.ty)?;
        Ok((
            Outcome {
                env: truthy_env,
                ..truthy
            },
            Outcome {
                env: falsy_env,
                ..falsy
            },
        ))
    }

    /// The `:send` branch of `evaluate_node` for a call whose type is not a
    /// logic type.
    fn evaluate_send(
        &mut self,
        env: &Env,
        node: &Tree,
        ty: TypeId,
        receiver: Option<&Tree>,
    ) -> Res<(Outcome, Outcome)> {
        let receiver_type = match receiver {
            Some(receiver) => Some(self.typing.type_of(receiver)?),
            None => None,
        };
        let mut truthy = None;
        let mut falsy = None;
        if let (Some(receiver), Some(receiver_type)) = (receiver, receiver_type) {
            if env.node(receiver).is_some()
                && self.kind_is(receiver_type, self.builder.factory.steep.k.union)
            {
                if let Some((t, f)) =
                    self.evaluate_union_method_call(node, ty, env, receiver, receiver_type)?
                {
                    truthy = (!t.unreachable).then_some(t);
                    falsy = (!f.unreachable).then_some(f);
                }
            }
        }
        let mut truthy = truthy.unwrap_or_else(|| Outcome::new(ty, env.clone(), false));
        let mut falsy = falsy.unwrap_or_else(|| Outcome::new(ty, env.clone(), false));

        let (truthy_type, falsy_type) = self.partition(ty)?;
        let bot = self.bot();
        match truthy_type {
            Some(t) => truthy.ty = t,
            None => {
                truthy.ty = bot;
                truthy.unreachable = true;
            }
        }
        match falsy_type {
            Some(f) => falsy.ty = f,
            None => {
                falsy.ty = bot;
                falsy.unreachable = true;
            }
        }

        if truthy.env.node(node).is_some() && falsy.env.node(node).is_some() {
            let key = Rc::new(node.clone());
            if let Some(t) = truthy_type {
                truthy = Self::refined(&truthy.env, t, |e| {
                    e.refine_types(&[], &[], &[(key.clone(), t)])
                });
            }
            if let Some(f) = falsy_type {
                falsy = Self::refined(&falsy.env, f, |e| {
                    e.refine_types(&[], &[], &[(key.clone(), f)])
                });
            }
        }

        if let Some(ivar) = self.returns_ivar_of(node) {
            let declared = falsy.env.declared_ivar(&ivar);
            let (ivar_truthy, ivar_falsy) = self.partition_ivar(declared)?;
            if let Some(t) = ivar_truthy {
                truthy.env = Rc::new(truthy.env.refine_types(&[], &[(ivar.clone(), t)], &[]));
            }
            if let Some(f) = ivar_falsy {
                falsy.env = Rc::new(falsy.env.refine_types(&[], &[(ivar, f)], &[]));
            }
        }

        if let Some(equality) = self.equality_narrowed_env(&truthy.env, node)? {
            truthy.env = equality;
        }
        self.apply_postconditions(node, receiver, truthy, falsy)
    }

    /// `LogicTypeInterpreter#evaluate_assignment`.
    fn evaluate_assignment(&mut self, node: &Tree, env: &Env, rhs_type: TypeId) -> Res<Env> {
        match node.kind {
            "lvasgn" => {
                let name = sym(node.children.first()).ok_or("local name")?;
                if self.cast_lvar(&name) {
                    Ok(env.clone())
                } else {
                    Ok(Rc::new(env.refine_types(&[(name, rhs_type)], &[], &[])))
                }
            }
            "masgn" => {
                let lhs = kid(node, 0).ok_or("masgn lhs")?;
                let mut assignments = self.expand(lhs, rhs_type);
                if assignments.is_none() {
                    let converted = match self.try_convert(rhs_type, "to_ary")? {
                        Some(t) => Some(t),
                        None => self.try_convert(rhs_type, "to_a")?,
                    };
                    let converted = match converted {
                        Some(t) => t,
                        None => {
                            let tuple = self.builder.factory.steep.k.tuple;
                            self.steep().intern(tuple, "", &[rhs_type])
                        }
                    };
                    assignments = self.expand(lhs, converted);
                }
                let assignments =
                    assignments.ok_or("Multiple assignment rhs doesn't look correct")?;
                let mut env = env.clone();
                for (target, ty) in assignments {
                    env = self.evaluate_assignment(target, &env, ty)?;
                }
                Ok(env)
            }
            _ => Ok(env.clone()),
        }
    }

    fn is_instance_of(&self, ty: TypeId, name: &str) -> bool {
        self.kind_is(ty, self.builder.factory.steep.k.name_instance) && self.text(ty) == name
    }

    fn expand<'t>(&mut self, mlhs: &'t Tree, rhs_type: TypeId) -> Option<Vec<(&'t Tree, TypeId)>> {
        expand_assignments(self.steep(), mlhs, rhs_type)
    }

    /// `LogicTypeInterpreter#try_convert`.
    fn try_convert(&mut self, ty: TypeId, method: &str) -> Res<Option<TypeId>> {
        let Some(shape) = self.builder.shape(ty, self.config)? else {
            return Ok(None);
        };
        let Some(entry) = self.builder.entry(&shape.methods, method)? else {
            return Ok(None);
        };
        for overload in entry.overloads.iter() {
            let steep = &self.builder.factory.steep;
            let function = function_of(steep, overload.method_type);
            if params_optional(steep, function) {
                return Ok(Some(return_of(steep, function)));
            }
        }
        Ok(None)
    }

    /// `LogicTypeInterpreter#refine_node_type`.
    pub(crate) fn refine_node_type(
        &mut self,
        env: &Env,
        node: &Tree,
        truthy: TypeId,
        falsy: TypeId,
    ) -> Res<(Env, Env)> {
        let pair = |e: &Env, f: &dyn Fn(&TypeEnv, TypeId) -> TypeEnv| {
            (Rc::new(f(e, truthy)), Rc::new(f(e, falsy)))
        };
        match node.kind {
            "lvar" => {
                let name = sym(node.children.first()).ok_or("local name")?;
                if self.cast_lvar(&name) {
                    return Ok((env.clone(), env.clone()));
                }
                Ok(pair(env, &|e, t| {
                    e.refine_types(&[(name.clone(), t)], &[], &[])
                }))
            }
            "lvasgn" => {
                let name = sym(node.children.first()).ok_or("local name")?;
                let rhs = kid(node, 1).ok_or("assigned value")?;
                let (t, f) = self.refine_node_type(env, rhs, truthy, falsy)?;
                if self.cast_lvar(&name) {
                    return Ok((t, f));
                }
                Ok((
                    Rc::new(t.refine_types(&[(name.clone(), truthy)], &[], &[])),
                    Rc::new(f.refine_types(&[(name, falsy)], &[], &[])),
                ))
            }
            "ivar" => {
                let name = sym(node.children.first()).ok_or("ivar name")?;
                Ok(pair(env, &|e, t| {
                    e.refine_types(&[], &[(name.clone(), t)], &[])
                }))
            }
            "ivasgn" => {
                let name = sym(node.children.first()).ok_or("ivar name")?;
                let rhs = kid(node, 1).ok_or("assigned value")?;
                let (t, f) = self.refine_node_type(env, rhs, truthy, falsy)?;
                Ok((
                    Rc::new(t.refine_types(&[], &[(name.clone(), truthy)], &[])),
                    Rc::new(f.refine_types(&[], &[(name, falsy)], &[])),
                ))
            }
            "send" => {
                let (t, f) = if env.node(node).is_some() {
                    let key = Rc::new(node.clone());
                    pair(env, &|e, t| e.refine_types(&[], &[], &[(key.clone(), t)]))
                } else {
                    (env.clone(), env.clone())
                };
                Ok(self.returns_ivar_refined(node, t, f, truthy, falsy))
            }
            "csend" => {
                let Some(receiver) = kid(node, 0) else {
                    return Ok((env.clone(), env.clone()));
                };
                if self.nilable(truthy) {
                    return Ok((env.clone(), env.clone()));
                }
                let receiver_type = env
                    .node(receiver)
                    .or_else(|| self.typing.type_of(receiver).ok());
                let Some(receiver_type) = receiver_type else {
                    return Ok((env.clone(), env.clone()));
                };
                let (non_nil, _) = self.partition(receiver_type)?;
                match non_nil {
                    Some(non_nil) if self.nilable(receiver_type) => {
                        let (t, _) =
                            self.refine_node_type(env, receiver, non_nil, receiver_type)?;
                        Ok((t, env.clone()))
                    }
                    _ => Ok((env.clone(), env.clone())),
                }
            }
            "self" => Ok(pair(env, &|e, t| e.with_refined_self(t))),
            "begin" => match node.children.last() {
                Some(Child::Node(last)) => self.refine_node_type(env, last, truthy, falsy),
                _ => Err("an empty begin".to_string()),
            },
            _ => Ok((env.clone(), env.clone())),
        }
    }

    /// `LogicTypeInterpreter#equality_narrowed_env`: a `==` against a value
    /// that is not nil makes the receiver's chain non-nil.
    fn equality_narrowed_env(&mut self, env: &Env, node: &Tree) -> Res<Option<Env>> {
        let method = sym(node.children.get(1));
        if !matches!(method.as_deref(), Some("==" | "eql?")) {
            return Ok(None);
        }
        let Some(receiver) = kid(node, 0) else {
            return Ok(None);
        };
        let args = arguments(node);
        if node.children.len() != 3 || args.len() != 1 {
            return Ok(None);
        }
        let Ok(argument_type) = self.typing.type_of(args[0]) else {
            return Ok(None);
        };
        if self.used_as_untyped(argument_type) || self.nilable(argument_type) {
            return Ok(None);
        }
        let narrowed = self.refine_chain_to_non_nil(env, receiver)?;
        Ok((!Rc::ptr_eq(&narrowed, env)).then_some(narrowed))
    }

    fn refine_chain_to_non_nil(&mut self, env: &Env, node: &Tree) -> Res<Env> {
        let env = self.refine_node_to_non_nil(env, node)?;
        if node.kind != "csend" {
            return Ok(env);
        }
        match kid(node, 0) {
            Some(inner) => self.refine_chain_to_non_nil(&env, inner),
            None => Ok(env),
        }
    }

    fn refine_node_to_non_nil(&mut self, env: &Env, node: &Tree) -> Res<Env> {
        let current = env.node(node).or_else(|| self.typing.type_of(node).ok());
        let Some(current) = current else {
            return Ok(env.clone());
        };
        if !self.nilable(current) {
            return Ok(env.clone());
        }
        let (truthy, _) = self.partition(current)?;
        let Some(truthy) = truthy else {
            return Ok(env.clone());
        };
        Ok(self.refine_node_type(env, node, truthy, current)?.0)
    }

    fn outcomes(&mut self, envs: (Env, Env), unreachable: (bool, bool)) -> (Outcome, Outcome) {
        let (t, f) = (self.truthy_literal(), self.falsy_literal());
        (
            Outcome::new(t, envs.0, unreachable.0),
            Outcome::new(f, envs.1, unreachable.1),
        )
    }

    /// `LogicTypeInterpreter#evaluate_method_call`.
    fn evaluate_method_call(
        &mut self,
        env: &Env,
        ty: TypeId,
        receiver: Option<&Tree>,
        args: &[&Tree],
    ) -> Res<Option<(Outcome, Outcome)>> {
        let k = self.builder.factory.steep.k;
        let kind = self.builder.factory.steep.kind(ty);
        let Some(receiver) = receiver else {
            return Ok(None);
        };
        if kind == k.receiver_is_nil {
            if !args.is_empty() {
                return Ok(None);
            }
            let receiver_type = self.typing.type_of(receiver)?;
            let unwrap = self.builder.factory.unwrap_optional(receiver_type)?;
            let nil = self.base(|k| k.nil);
            let envs =
                self.refine_node_type(env, receiver, nil, unwrap.unwrap_or(receiver_type))?;
            let nil_fails = !self.subtype(nil, receiver_type)?;
            return Ok(Some(self.outcomes(envs, (nil_fails, unwrap.is_none()))));
        }
        let Some(&arg) = args.first() else {
            return Ok(if kind == k.not {
                self.not(env, receiver)?
            } else {
                None
            });
        };
        if kind == k.receiver_is_arg {
            let receiver_type = self.typing.type_of(receiver)?;
            let arg_type = self.typing.type_of(arg)?;
            let arg_type = self.builder.factory.deep_expand_alias(arg_type)?;
            if let Some(arg_type) = arg_type.filter(|&t| self.kind_is(t, k.singleton)) {
                let class = self.text(arg_type);
                return Ok(Some(self.narrow_by_class(
                    env,
                    receiver,
                    receiver_type,
                    &class,
                )?));
            }
            if let Some((truthy, falsy)) =
                self.literal_var_type_case_select(arg, receiver_type, true)?
            {
                return Ok(Some(self.narrow_by_literals(env, receiver, truthy, falsy)?));
            }
            return Ok(None);
        }
        if kind == k.arg_is_receiver {
            let receiver_type = self.typing.type_of(receiver)?;
            let receiver_type = self.builder.factory.deep_expand_alias(receiver_type)?;
            let arg_type = self.typing.type_of(arg)?;
            if let Some(receiver_type) = receiver_type.filter(|&t| self.kind_is(t, k.singleton)) {
                let class = self.text(receiver_type);
                return Ok(Some(self.narrow_by_class(env, arg, arg_type, &class)?));
            }
            return Ok(None);
        }
        if kind == k.arg_equals_receiver {
            let arg_type = self.typing.type_of(arg)?;
            let arg_type = self.builder.factory.expand_alias(arg_type)?;
            if let Some((truthy, falsy)) =
                self.literal_var_type_case_select(receiver, arg_type, false)?
            {
                return Ok(Some(self.narrow_by_literals(env, arg, truthy, falsy)?));
            }
            return Ok(None);
        }
        if kind == k.arg_is_ancestor {
            let receiver_type = self.typing.type_of(receiver)?;
            let arg_type = self.typing.type_of(arg)?;
            let arg_type = self.builder.factory.deep_expand_alias(arg_type)?;
            let Some(arg_type) = arg_type.filter(|&t| self.kind_is(t, k.singleton)) else {
                return Ok(None);
            };
            let subject = if self.kind_is(receiver_type, k.self_type) {
                self.self_type
            } else {
                Some(receiver_type)
            };
            let ancestor = self.text(arg_type);
            let descends = subject.is_some_and(|s| self.builder.factory.descends(s, &ancestor));
            let truthy = if descends { receiver_type } else { arg_type };
            let envs = self.refine_node_type(env, receiver, truthy, receiver_type)?;
            return Ok(Some(self.outcomes(envs, (false, descends))));
        }
        if kind == k.not {
            return self.not(env, receiver);
        }
        Ok(None)
    }

    fn not(&mut self, env: &Env, receiver: &Tree) -> Res<Option<(Outcome, Outcome)>> {
        let (truthy, falsy) = self.evaluate_node(env, receiver, None)?;
        let (t, f) = (self.truthy_literal(), self.falsy_literal());
        Ok(Some((
            Outcome { ty: t, ..falsy },
            Outcome { ty: f, ..truthy },
        )))
    }

    fn narrow_by_class(
        &mut self,
        env: &Env,
        node: &Tree,
        ty: TypeId,
        class: &str,
    ) -> Res<(Outcome, Outcome)> {
        let (truthy, falsy) = self.type_case_select(ty, class)?;
        let instance = self.builder.factory.instance_type(class);
        let any = self.base(|k| k.any);
        let envs =
            self.refine_node_type(env, node, truthy.unwrap_or(instance), falsy.unwrap_or(any))?;
        Ok(self.outcomes(envs, (truthy.is_none(), falsy.is_none())))
    }

    fn narrow_by_literals(
        &mut self,
        env: &Env,
        node: &Tree,
        truthy: Vec<TypeId>,
        falsy: Vec<TypeId>,
    ) -> Res<(Outcome, Outcome)> {
        let bot = self.bot();
        let t = if truthy.is_empty() {
            bot
        } else {
            self.union(&truthy)
        };
        let f = if falsy.is_empty() {
            bot
        } else {
            self.union(&falsy)
        };
        let envs = self.refine_node_type(env, node, t, f)?;
        Ok(self.outcomes(envs, (truthy.is_empty(), falsy.is_empty())))
    }

    /// `LogicTypeInterpreter#evaluate_union_method_call`.
    fn evaluate_union_method_call(
        &mut self,
        node: &Tree,
        ty: TypeId,
        env: &Env,
        receiver: &Tree,
        receiver_type: TypeId,
    ) -> Res<Option<(Outcome, Outcome)>> {
        let Some(call) = self.typing.call_of(node) else {
            return Ok(None);
        };
        let mut truthy_types = Vec::new();
        let mut falsy_types = Vec::new();
        for member in self.builder.factory.steep.kids(receiver_type).to_vec() {
            if let Some(shape) = self.builder.shape(member, self.config)? {
                let entry = self
                    .builder
                    .entry(&shape.methods, &call.method_name)?
                    .ok_or_else(|| format!("no method `{}`", call.method_name))?;
                let mut found = None;
                for overload in entry.overloads.iter() {
                    let mut matches = false;
                    for &decl in &call.decls {
                        if self.steep().same(decl, overload.method_type) {
                            matches = true;
                            break;
                        }
                    }
                    if matches {
                        found = Some(overload.method_type);
                        break;
                    }
                }
                if let Some(method_type) = found {
                    let steep = &self.builder.factory.steep;
                    let function = function_of(steep, method_type);
                    let returns = return_of(steep, function);
                    let (truthy, falsy) = self.partition(returns)?;
                    if truthy.is_some() {
                        truthy_types.push(member);
                    }
                    if falsy.is_some() {
                        falsy_types.push(member);
                    }
                    continue;
                }
            }
            truthy_types.push(member);
            falsy_types.push(member);
        }
        let bot = self.bot();
        let t = if truthy_types.is_empty() {
            bot
        } else {
            self.union(&truthy_types)
        };
        let f = if falsy_types.is_empty() {
            bot
        } else {
            self.union(&falsy_types)
        };
        let (truthy_env, falsy_env) = self.refine_node_type(env, receiver, t, f)?;
        Ok(Some((
            Outcome::new(ty, truthy_env, false),
            Outcome::new(ty, falsy_env, false),
        )))
    }

    /// The `Literal` atom of a literal node's value, as `Canon.value` writes
    /// it.
    fn literal_atom(value_node: &Tree) -> Option<String> {
        let escape = |bytes: &[u8]| {
            let mut out = Vec::new();
            for &b in bytes {
                match b {
                    b'\\' => out.extend_from_slice(b"\\\\"),
                    b'\n' => out.extend_from_slice(b"\\n"),
                    b'\t' => out.extend_from_slice(b"\\t"),
                    b'(' => out.extend_from_slice(b"\\("),
                    b')' => out.extend_from_slice(b"\\)"),
                    b' ' => out.extend_from_slice(b"\\s"),
                    b',' => out.extend_from_slice(b"\\c"),
                    b'?' => out.extend_from_slice(b"\\q"),
                    other => out.push(other),
                }
            }
            String::from_utf8_lossy(&out).into_owned()
        };
        match (value_node.kind, value_node.children.first()) {
            ("int", Some(Child::Int(text))) => Some(format!("i:{text}")),
            ("str", Some(Child::Str(text))) => Some(format!("s:{}", escape(text))),
            ("sym", Some(Child::Sym(text))) => Some(format!("y:{}", escape(text))),
            _ => None,
        }
    }

    /// `LogicTypeInterpreter#literal_var_type_case_select`.
    fn literal_var_type_case_select(
        &mut self,
        value_node: &Tree,
        arg_type: TypeId,
        for_receiver: bool,
    ) -> Res<Option<(Vec<TypeId>, Vec<TypeId>)>> {
        let k = self.builder.factory.steep.k;
        let kind = self.builder.factory.steep.kind(arg_type);
        if kind == k.union {
            let mut truthy = Vec::new();
            let mut falsy = Vec::new();
            for member in self.builder.factory.steep.kids(arg_type).to_vec() {
                match self.literal_var_type_case_select(value_node, member, for_receiver)? {
                    Some((t, f)) => {
                        truthy.extend(t);
                        falsy.extend(f);
                    }
                    None => return Ok(None),
                }
            }
            return Ok(Some((truthy, falsy)));
        }
        if kind == k.boolean || kind == k.top || kind == k.any {
            return Ok(Some((vec![arg_type], vec![arg_type])));
        }
        let is_literal = |this: &Self, atom: &str| kind == k.literal && this.text(arg_type) == atom;
        let split = |matches: bool| {
            if matches {
                (vec![arg_type], vec![])
            } else {
                (vec![], vec![arg_type])
            }
        };
        match value_node.kind {
            "nil" => Ok(Some(split(
                kind == k.nil || self.is_instance_of(arg_type, "::NilClass"),
            ))),
            "true" => Ok(Some(split(
                self.is_instance_of(arg_type, "::TrueClass") || is_literal(self, "b:true"),
            ))),
            "false" => Ok(Some(split(
                self.is_instance_of(arg_type, "::FalseClass") || is_literal(self, "b:false"),
            ))),
            "int" | "str" | "sym" => {
                let atom = Self::literal_atom(value_node).ok_or("literal value")?;
                if kind == k.literal {
                    return Ok(Some(split(self.text(arg_type) == atom)));
                }
                let literal = self.literal(&atom);
                let mut truthy = Vec::new();
                if !for_receiver || self.subtype(literal, arg_type)? {
                    truthy.push(literal);
                }
                Ok(Some((truthy, vec![arg_type])))
            }
            _ => Ok(None),
        }
    }

    /// `LogicTypeInterpreter#type_case_select`.
    fn type_case_select(
        &mut self,
        ty: TypeId,
        class: &str,
    ) -> Res<(Option<TypeId>, Option<TypeId>)> {
        let instance = self.builder.factory.instance_type(class);
        let (truthy, falsy) = self.type_case_select0(ty, instance)?;
        let t = (!truthy.is_empty()).then(|| self.union(&truthy));
        let f = (!falsy.is_empty()).then(|| self.union(&falsy));
        Ok((t, f))
    }

    pub(crate) fn type_case_select0(
        &mut self,
        ty: TypeId,
        instance: TypeId,
    ) -> Res<(Vec<TypeId>, Vec<TypeId>)> {
        let k = self.builder.factory.steep.k;
        let kind = self.builder.factory.steep.kind(ty);
        if kind == k.union {
            let mut truthy = Vec::new();
            let mut falsy = Vec::new();
            for member in self.builder.factory.steep.kids(ty).to_vec() {
                let (t, f) = self.type_case_select0(member, instance)?;
                if t.is_empty() {
                    falsy.push(member);
                } else {
                    truthy.extend(t);
                    falsy.extend(f);
                }
            }
            return Ok((truthy, falsy));
        }
        if kind == k.alias {
            let expanded = self.builder.factory.expand_alias(ty)?;
            if expanded == ty {
                return Ok((vec![ty], vec![ty]));
            }
            return self.type_case_select0(expanded, instance);
        }
        if self.used_as_untyped(ty) || kind == k.top || kind == k.var || kind == k.interface {
            return Ok((vec![instance], vec![ty]));
        }
        if self.subtype(ty, instance)? {
            return Ok((vec![ty], vec![]));
        }
        if self.subtype(instance, ty)? {
            return Ok((vec![instance], vec![ty]));
        }
        if self.includable(&[ty, instance]) {
            let both = self.steep().intersection(&[ty, instance]);
            return Ok((vec![both], vec![ty]));
        }
        Ok((vec![], vec![ty]))
    }

    fn includable(&self, types: &[TypeId]) -> bool {
        let k = self.builder.factory.steep.k;
        types.iter().all(|&t| self.kind_is(t, k.name_instance))
            && types
                .iter()
                .any(|&t| self.builder.factory.is_module_name(&self.text(t)))
    }

    /// `subtyping?`: a check with no constraints and `self`, `instance` and
    /// `class` left as they are.
    fn subtype(&mut self, sub: TypeId, sup: TypeId) -> Res<bool> {
        let (s, i, c) = (
            self.base(|k| k.self_type),
            self.base(|k| k.instance),
            self.base(|k| k.class),
        );
        let constraints = Rc::new(RefCell::new(Constraints::default()));
        Ok(self
            .builder
            .check(0, sub, sup, constraints, s, i, c)?
            .success())
    }
}

/// The function of a method type.
pub(crate) fn function_of(steep: &crate::types::Steep, method_type: TypeId) -> TypeId {
    let atom = steep.types.text(steep.atom(method_type));
    let names = atom.split('|').next().unwrap_or("");
    let count = names.split(',').filter(|n| !n.is_empty()).count();
    steep.kids(method_type)[count]
}

pub(crate) fn return_of(steep: &crate::types::Steep, function: TypeId) -> TypeId {
    *steep.kids(function).last().expect("a return type")
}

/// `params.nil? || params.optional?`.
pub(crate) fn params_optional(steep: &crate::types::Steep, function: TypeId) -> bool {
    if steep.types.text(steep.atom(function)) == "-" {
        return true;
    }
    let params = steep.kids(function)[0];
    let kinds = steep.types.text(steep.atom(params));
    let keywords = *steep.kids(params).last().expect("keywords");
    !kinds.contains('r')
        && !steep
            .kids(keywords)
            .iter()
            .any(|&key| steep.kind(key) == steep.k.key)
}

/// `MultipleAssignment#expand`, in the order `Assignments#each` yields:
/// leading, splat, then trailing (last first).
pub(crate) fn expand_assignments<'t>(
    steep: &mut crate::types::Steep,
    mlhs: &'t Tree,
    rhs_type: TypeId,
) -> Option<Vec<(&'t Tree, TypeId)>> {
    let mut lhss: Vec<&Tree> = mlhs
        .children
        .iter()
        .filter_map(|c| match c {
            Child::Node(t) => Some(t),
            _ => None,
        })
        .collect();
    let k = steep.k;
    let nil = steep.base(k.nil);
    let any = steep.base(k.any);
    let untyped = |steep: &crate::types::Steep, ty: TypeId| {
        let is_any = |t: TypeId| steep.kind(t) == k.any;
        is_any(ty) || (steep.kind(ty) == k.union && steep.kids(ty).iter().any(|&t| is_any(t)))
    };
    let array_instance = steep.kind(rhs_type) == k.name_instance
        && steep.types.text(steep.atom(rhs_type)) == "::Array";
    let (mut elements, array_element) = if steep.kind(rhs_type) == k.tuple {
        (steep.kids(rhs_type).to_vec(), None)
    } else if array_instance {
        let element = *steep.kids(rhs_type).first()?;
        (Vec::new(), Some(element))
    } else if untyped(steep, rhs_type) {
        let array = steep.intern(k.name_instance, "::Array", &[any]);
        let mut leading = Vec::new();
        let mut trailing = Vec::new();
        let mut splat = None;
        for node in lhss {
            if node.kind == "splat" {
                splat = Some((node, array));
            } else if splat.is_some() {
                trailing.push((node, any));
            } else {
                leading.push((node, any));
            }
        }
        leading.extend(splat);
        leading.extend(trailing);
        return Some(leading);
    } else {
        return None;
    };
    let optional = array_element.map(|element| steep.union(&[element, nil]));

    let mut leading = Vec::new();
    while let Some(&first) = lhss.first() {
        if first.kind == "splat" {
            break;
        }
        let ty = match optional {
            Some(optional) => optional,
            None if elements.is_empty() => nil,
            None => elements.remove(0),
        };
        leading.push((first, ty));
        lhss.remove(0);
    }
    let mut trailing = Vec::new();
    while let Some(&last) = lhss.last() {
        if last.kind == "splat" {
            break;
        }
        let ty = match optional {
            Some(optional) => optional,
            None => elements.pop().unwrap_or(nil),
        };
        trailing.push((last, ty));
        lhss.pop();
    }
    match lhss.len() {
        0 => {}
        1 => {
            let rest = match array_element {
                Some(element) => steep.intern(k.name_instance, "::Array", &[element]),
                None => steep.intern(k.tuple, "", &elements),
            };
            leading.push((lhss[0], rest));
        }
        _ => return None,
    }
    leading.extend(trailing);
    Some(leading)
}

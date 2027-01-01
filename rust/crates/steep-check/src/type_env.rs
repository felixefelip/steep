//! `Steep::TypeInference::TypeEnv`: what a point of a method body knows
//! about its locals, its instance variables and the pure calls it has made.
//!
//! The constant and gated-return tables Ruby also carries are not here:
//! nothing that narrows a condition reads or writes them.

use std::collections::{BTreeMap, BTreeSet};

use indexmap::IndexMap;
use std::rc::Rc;

use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::types::Steep;

/// A pure call the env has seen: its node (compared by `==`, as Ruby's hash
/// does), the call's return type, and the type it is known to have, or
/// `None` once something it reads has been written.
#[derive(Clone, Debug)]
pub struct PureCall {
    pub node: Rc<Tree>,
    pub return_type: TypeId,
    pub ty: Option<TypeId>,
    /// The call's receiver type: with the node and the return type, what
    /// tells two calls apart (`MethodCall::Base#==`).
    pub receiver_type: Option<TypeId>,
    /// What `ClassStates.reached_by` reads of the call, where it was made
    /// here rather than handed in by a record.
    pub reach: Option<Rc<PureReach>>,
}

impl PartialEq for PureCall {
    fn eq(&self, other: &PureCall) -> bool {
        self.node == other.node
            && self.return_type == other.return_type
            && self.ty == other.ty
            && self.receiver_type == other.receiver_type
    }
}

/// A pure call's method decls and the types its receiver and arguments
/// were typed with.
#[derive(Clone, Debug)]
pub struct PureReach {
    pub typed: bool,
    pub decl_names: Vec<String>,
    pub receiver_type: TypeId,
    pub argument_types: Vec<TypeId>,
    /// The `Const` of a `Const.attr` or `Const.<memoized accessor>.attr`
    /// read, resolved off the receiver the call was typed with
    /// (`resolved_const_name_string` / `memoized_singleton_accessor_base`).
    pub slot_base: Option<String>,
}

impl PureCall {
    pub fn current_type(&self) -> TypeId {
        self.ty.unwrap_or(self.return_type)
    }
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct TypeEnv {
    /// A local's type and the type its declaration enforces.
    pub locals: BTreeMap<String, (TypeId, Option<TypeId>)>,
    /// In the order assigned, as Ruby's hashes keep it.
    pub ivars: IndexMap<String, TypeId>,
    pub declared_ivars: Rc<IndexMap<String, TypeId>>,
    /// The ones declared as what the object the body runs on keeps in them.
    pub declared_by_state: Rc<BTreeSet<String>>,
    pub pure_calls: Vec<PureCall>,
    pub refined_self: Option<TypeId>,
    /// `constant_types`: the constants an annotation types, by name.
    pub constant_types: BTreeMap<String, TypeId>,
    /// `class_states`: `{ class name => its ivars }`, the classes in the
    /// order known, the ivars sorted by name.
    pub class_states: IndexMap<String, ClassState>,
    /// `conditional_method_returns`: a self-method's type while the gate
    /// ivar is falsy, `{ method => (gate ivar, type) }`.
    pub conditional_method_returns: BTreeMap<String, (String, TypeId)>,
    /// `conditional_const_returns`: the same for a `Const.attr` path.
    pub conditional_const_returns: BTreeMap<String, (String, TypeId)>,
    /// `unconditional_method_returns`: a self-method's type, outright.
    pub unconditional_method_returns: BTreeMap<String, TypeId>,
    /// `unconditional_const_returns`: a `Const.attr` path's type, outright.
    pub unconditional_const_returns: BTreeMap<String, TypeId>,
    /// `global_types` over the declarations: what a pass of `String#scan`
    /// sets `$~`'s readers to (`IterationIntrinsics.matches`).
    pub globals: BTreeMap<String, TypeId>,
}

pub type Env = Rc<TypeEnv>;

/// The ivars a class object holds a state in, by name.
pub type ClassState = Vec<(String, TypeId)>;

fn lvar(name: &str) -> Tree {
    Tree {
        kind: "lvar",
        children: vec![Child::Sym(name.as_bytes().to_vec())],
        loc: None,
    }
}

/// `TypeEnv#variable_node`.
fn variable(name: &str) -> Tree {
    Tree {
        kind: if name.starts_with("@@") {
            "cvar"
        } else {
            "ivar"
        },
        children: vec![Child::Sym(name.as_bytes().to_vec())],
        loc: None,
    }
}

fn has_descendant(node: &Tree, target: &Tree) -> bool {
    node.children.iter().any(|child| match child {
        Child::Node(child) => child.same_shape(target) || has_descendant(child, target),
        _ => false,
    })
}

impl TypeEnv {
    /// `env[name]` for a variable name.
    pub fn name(&self, name: &str) -> Option<TypeId> {
        if name.starts_with('@') {
            self.ivars.get(name).copied()
        } else if name.starts_with('$') {
            self.globals.get(name).copied()
        } else {
            self.locals.get(name).map(|entry| entry.0)
        }
    }

    /// `env[node]`: a local's type, or a pure call's.
    pub fn node(&self, node: &Tree) -> Option<TypeId> {
        match node.kind {
            "lvar" => match node.children.first() {
                Some(Child::Sym(name)) => self.name(&String::from_utf8_lossy(name)),
                _ => None,
            },
            "send" => self.pure_call(node).map(PureCall::current_type),
            _ => None,
        }
    }

    pub fn pure_call(&self, node: &Tree) -> Option<&PureCall> {
        self.pure_calls
            .iter()
            .find(|call| call.node.same_shape(node))
    }

    fn enforced_type(&self, name: &str) -> Option<TypeId> {
        self.locals.get(name).and_then(|entry| entry.1)
    }

    pub fn declared_ivar(&self, name: &str) -> Option<TypeId> {
        self.declared_ivars.get(name).copied()
    }

    /// This env with each of `ivars` declared, and holding, another type.
    pub fn redeclare_ivars(&self, ivars: &[(String, TypeId)]) -> TypeEnv {
        let mut env = self.clone();
        let declared = Rc::make_mut(&mut env.declared_ivars);
        for (name, ty) in ivars {
            declared.insert(name.clone(), *ty);
            env.ivars.insert(name.clone(), *ty);
            Rc::make_mut(&mut env.declared_by_state).insert(name.clone());
        }
        env
    }

    /// `TypeEnv#merge` of locals, ivars and pure calls over this env.
    fn merged(
        &self,
        locals: BTreeMap<String, (TypeId, Option<TypeId>)>,
        ivars: IndexMap<String, TypeId>,
        pure_calls: Vec<PureCall>,
    ) -> TypeEnv {
        let mut env = self.clone();
        env.locals.extend(locals);
        env.ivars.extend(ivars);
        for call in pure_calls {
            match env
                .pure_calls
                .iter_mut()
                .find(|c| c.node.same_shape(&call.node))
            {
                Some(existing) => *existing = call,
                None => env.pure_calls.push(call),
            }
        }
        env
    }

    /// `TypeEnv#invalidated_pure_nodes`: the pure calls `node` is a part of.
    fn invalidated_pure_nodes(&self, node: &Tree, out: &mut Vec<Rc<Tree>>) {
        for call in &self.pure_calls {
            if has_descendant(&call.node, node) && !out.iter().any(|n| n.same_shape(&call.node)) {
                out.push(call.node.clone());
            }
        }
    }

    /// `TypeEnv#pure_node_invalidation`.
    fn pure_node_invalidation(&self, nodes: &[Rc<Tree>]) -> Vec<PureCall> {
        nodes
            .iter()
            .filter_map(|node| self.pure_call(node))
            .map(|call| PureCall {
                ty: None,
                ..call.clone()
            })
            .collect()
    }

    /// `TypeEnv#refine_types`.
    pub fn refine_types(
        &self,
        locals: &[(String, TypeId)],
        ivars: &[(String, TypeId)],
        pure_call_types: &[(Rc<Tree>, TypeId)],
    ) -> TypeEnv {
        let local_updates = locals
            .iter()
            .map(|(name, ty)| (name.clone(), (*ty, self.enforced_type(name))))
            .collect();
        let mut invalidated: Vec<Rc<Tree>> = Vec::new();
        for (node, _) in pure_call_types {
            if !invalidated.iter().any(|n| n.same_shape(node)) {
                invalidated.push(node.clone());
            }
        }
        for (node, _) in pure_call_types {
            self.invalidated_pure_nodes(node, &mut invalidated);
        }
        for (name, _) in locals {
            self.invalidated_pure_nodes(&lvar(name), &mut invalidated);
        }
        for (name, _) in ivars {
            self.invalidated_pure_nodes(&variable(name), &mut invalidated);
        }
        let mut pure_updates = self.pure_node_invalidation(&invalidated);
        for (node, ty) in pure_call_types {
            let update = pure_updates
                .iter_mut()
                .find(|call| call.node.same_shape(node))
                .expect("a refined pure call the env holds");
            update.ty = Some(*ty);
        }
        self.merged(local_updates, ivars.iter().cloned().collect(), pure_updates)
    }

    /// `TypeEnv#assign_local_variables`.
    /// `TypeEnv#merge(local_variable_types:)`.
    pub fn merge_locals(&self, locals: &[(String, (TypeId, Option<TypeId>))]) -> TypeEnv {
        self.merged(
            locals.iter().cloned().collect(),
            IndexMap::new(),
            Vec::new(),
        )
    }

    /// `merge(local_variable_types: pin_local_variables(nil))`: every
    /// local not declared with a type keeps the one it holds.
    pub fn pin_locals(&self) -> TypeEnv {
        let pins: Vec<(String, (TypeId, Option<TypeId>))> = self
            .locals
            .iter()
            .filter(|(_, (_, enforced))| enforced.is_none())
            .map(|(name, &(ty, _))| (name.clone(), (ty, Some(ty))))
            .collect();
        self.merge_locals(&pins)
    }

    /// `merge(pure_method_calls: { node => [call, type] })`.
    pub fn merge_pure_call(&self, call: PureCall) -> TypeEnv {
        self.merged(BTreeMap::new(), IndexMap::new(), vec![call])
    }

    pub fn assign_local_variables_pub(&self, assignments: &[(String, TypeId)]) -> TypeEnv {
        self.assign_local_variables(assignments)
    }

    /// `TypeEnv#with_instance_variable_declarations`: what it does not pass
    /// on (the refined self) is dropped.
    pub fn with_ivar_declarations(&self, types: &[(String, TypeId)], merge: bool) -> TypeEnv {
        let mut env = self.clone();
        let mut declared = if merge {
            (*self.declared_ivars).clone()
        } else {
            IndexMap::new()
        };
        if !merge {
            env.ivars.clear();
        }
        for (name, ty) in types {
            env.ivars.insert(name.clone(), *ty);
            declared.insert(name.clone(), *ty);
        }
        env.declared_ivars = Rc::new(declared);
        env.declared_by_state = Rc::default();
        env.refined_self = None;
        env
    }

    fn assign_local_variables(&self, assignments: &[(String, TypeId)]) -> TypeEnv {
        let mut invalidated = Vec::new();
        let mut locals = BTreeMap::new();
        for (name, ty) in assignments {
            locals.insert(name.clone(), (*ty, self.enforced_type(name)));
            self.invalidated_pure_nodes(&lvar(name), &mut invalidated);
        }
        let invalidation = self.pure_node_invalidation(&invalidated);
        self.merged(locals, IndexMap::new(), invalidation)
    }

    /// `TypeEnv#assign_local_variable`: a local declared with a type keeps
    /// it.
    pub fn assign_local_variable(
        &self,
        name: &str,
        ty: TypeId,
        enforced: Option<TypeId>,
    ) -> TypeEnv {
        let mut invalidated = Vec::new();
        self.invalidated_pure_nodes(&lvar(name), &mut invalidated);
        let invalidation = self.pure_node_invalidation(&invalidated);
        let locals = BTreeMap::from([(name.to_string(), (enforced.unwrap_or(ty), enforced))]);
        self.merged(locals, IndexMap::new(), invalidation)
    }

    /// `invalidate_pure_node(variable_node(name))`: forgets the pure calls
    /// an ivar or cvar is a part of.
    pub fn invalidate_variable(&self, name: &str) -> TypeEnv {
        let mut invalidated = Vec::new();
        self.invalidated_pure_nodes(&variable(name), &mut invalidated);
        let invalidation = self.pure_node_invalidation(&invalidated);
        self.merged(BTreeMap::new(), IndexMap::new(), invalidation)
    }

    /// `TypeEnv#add_pure_call`: `node`'s call, returning `return_type`,
    /// known to have that type; the pure calls it is a part of forgotten.
    pub fn add_pure_call(
        &self,
        node: &Tree,
        return_type: TypeId,
        receiver_type: TypeId,
        reach: Option<Rc<PureReach>>,
        steep: &mut Steep,
    ) -> TypeEnv {
        self.add_pure_call_typed(node, return_type, receiver_type, return_type, reach, steep)
    }

    /// `add_pure_call(node, call, ty)`: the call returning `return_type`,
    /// known to have `ty`.
    pub fn add_pure_call_typed(
        &self,
        node: &Tree,
        return_type: TypeId,
        receiver_type: TypeId,
        ty: TypeId,
        reach: Option<Rc<PureReach>>,
        steep: &mut Steep,
    ) -> TypeEnv {
        if let Some(existing) = self.pure_call(node) {
            let same_receiver = existing
                .receiver_type
                .is_some_and(|r| steep.same(r, receiver_type));
            if same_receiver && steep.same(existing.return_type, return_type) {
                return self.clone();
            }
        }
        let mut invalidated = Vec::new();
        self.invalidated_pure_nodes(node, &mut invalidated);
        let mut updates = self.pure_node_invalidation(&invalidated);
        updates.retain(|call| !call.node.same_shape(node));
        updates.push(PureCall {
            node: Rc::new(node.clone()),
            return_type,
            ty: Some(ty),
            receiver_type: Some(receiver_type),
            reach,
        });
        self.merged(BTreeMap::new(), IndexMap::new(), updates)
    }

    /// `with_conditional_method_return`.
    pub fn with_conditional_method_return(&self, method: &str, gate: &str, ty: TypeId) -> TypeEnv {
        let mut env = self.clone();
        env.conditional_method_returns
            .insert(method.to_string(), (gate.to_string(), ty));
        env
    }

    /// `with_conditional_const_return`.
    pub fn with_conditional_const_return(&self, path: &str, gate: &str, ty: TypeId) -> TypeEnv {
        let mut env = self.clone();
        env.conditional_const_returns
            .insert(path.to_string(), (gate.to_string(), ty));
        env
    }

    /// `with_method_entry_facts`.
    pub fn with_method_entry_facts(
        &self,
        self_methods: &[(String, TypeId)],
        consts: &[(String, TypeId)],
    ) -> TypeEnv {
        let mut env = self.clone();
        env.unconditional_method_returns
            .extend(self_methods.iter().cloned());
        env.unconditional_const_returns
            .extend(consts.iter().cloned());
        env
    }

    /// `TypeEnv#invalidate_self_pure_calls`: forgets every pure call made
    /// on `self`.
    pub fn invalidate_self_pure_calls(&self) -> TypeEnv {
        let nodes: Vec<Rc<Tree>> = self
            .pure_calls
            .iter()
            .filter(|call| {
                matches!(call.node.kind, "send" | "csend")
                    && call
                        .node
                        .node(0)
                        .is_none_or(|receiver| receiver.kind == "self")
            })
            .map(|call| call.node.clone())
            .collect();
        if nodes.is_empty() {
            return self.clone();
        }
        let invalidation = self.pure_node_invalidation(&nodes);
        self.merged(BTreeMap::new(), IndexMap::new(), invalidation)
    }

    /// `TypeEnv#invalidate_pure_nodes`.
    pub fn invalidate_pure_nodes(&self, nodes: &[Rc<Tree>]) -> TypeEnv {
        let invalidation = self.pure_node_invalidation(nodes);
        self.merged(BTreeMap::new(), IndexMap::new(), invalidation)
    }

    /// `TypeEnv#invalidate_pure_node`.
    pub fn invalidate_pure_node(&self, node: &Tree) -> TypeEnv {
        let mut invalidated = Vec::new();
        self.invalidated_pure_nodes(node, &mut invalidated);
        let invalidation = self.pure_node_invalidation(&invalidated);
        self.merged(BTreeMap::new(), IndexMap::new(), invalidation)
    }

    pub fn with_refined_self(&self, ty: TypeId) -> TypeEnv {
        TypeEnv {
            refined_self: Some(ty),
            ..self.clone()
        }
    }

    /// `TypeEnv#join`: what holds after any of `envs`, over this env.
    pub fn join(&self, envs: &[&TypeEnv], steep: &mut Steep) -> TypeEnv {
        let nil = steep.base(steep.k.nil);
        let mut names: Vec<&String> = Vec::new();
        for env in envs {
            for name in env.locals.keys() {
                if !names.contains(&name) {
                    names.push(name);
                }
            }
        }
        let mut assignments = Vec::new();
        for name in names {
            let types: Vec<TypeId> = envs
                .iter()
                .map(|env| env.name(name).unwrap_or(nil))
                .collect();
            let ty = steep.union(&types);
            let same = self
                .name(name)
                .is_some_and(|current| steep.same(current, ty));
            if !same {
                assignments.push((name.clone(), ty));
            }
        }

        let mut ivar_names: Vec<&String> = Vec::new();
        for env in envs {
            for name in env.ivars.keys() {
                if !ivar_names.contains(&name) {
                    ivar_names.push(name);
                }
            }
        }
        let mut ivar_updates = Vec::new();
        for name in ivar_names {
            let types: Vec<TypeId> = envs
                .iter()
                .filter_map(|env| {
                    env.ivars
                        .get(name)
                        .copied()
                        .or_else(|| env.declared_ivar(name))
                })
                .collect();
            let ty = steep.union(&types);
            let same = self
                .ivars
                .get(name)
                .is_some_and(|&current| steep.same(current, ty));
            if !same {
                ivar_updates.push((name.clone(), ty));
            }
        }

        let mut pure_updates = Vec::new();
        if let Some(first) = envs.first() {
            for call in &first.pure_calls {
                let calls: Option<Vec<&PureCall>> =
                    envs.iter().map(|env| env.pure_call(&call.node)).collect();
                let Some(calls) = calls else { continue };
                let ty = if calls.iter().any(|c| c.ty.is_none()) {
                    None
                } else {
                    let types: Vec<TypeId> = calls.iter().filter_map(|c| c.ty).collect();
                    Some(steep.union(&types))
                };
                pure_updates.push(PureCall { ty, ..call.clone() });
            }
        }

        let mut result = self.assign_local_variables(&assignments);
        result = result.merged(BTreeMap::new(), IndexMap::new(), pure_updates);
        result.class_states = match envs.first() {
            None => self.class_states.clone(),
            Some(first) => first
                .class_states
                .iter()
                .filter(|(name, ivars)| {
                    envs.iter().all(|env| {
                        env.class_states
                            .get(*name)
                            .is_some_and(|other| crate::arguments::same_ivars(ivars, other, steep))
                    })
                })
                .map(|(name, ivars)| (name.clone(), ivars.clone()))
                .collect(),
        };
        if !ivar_updates.is_empty() {
            result = result.refine_types(&[], &ivar_updates, &[]);
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tree(text: &str) -> Rc<Tree> {
        Rc::new(Tree::parse_canonical(text).unwrap())
    }

    fn canonical(steep: &Steep, ty: TypeId) -> String {
        let mut out = String::new();
        steep.canonical(ty, &mut out);
        out
    }

    #[test]
    fn writing_a_local_forgets_the_pure_calls_that_read_it() {
        let mut steep = Steep::new();
        let int = steep
            .types
            .parse_canonical("(Name::Instance ::Integer)")
            .unwrap();
        let one = steep.types.parse_canonical("(Literal i:1)").unwrap();
        let env = TypeEnv {
            pure_calls: vec![
                PureCall {
                    node: tree("(send (lvar :a) :size)"),
                    return_type: int,
                    ty: Some(one),
                    receiver_type: None,
                    reach: None,
                },
                PureCall {
                    node: tree("(send (lvar :b) :size)"),
                    return_type: int,
                    ty: Some(one),
                    receiver_type: None,
                    reach: None,
                },
            ],
            ..TypeEnv::default()
        };
        let refined = env.refine_types(&[("a".to_string(), int)], &[], &[]);
        assert_eq!(
            refined
                .pure_call(&tree("(send (lvar :a) :size)"))
                .unwrap()
                .ty,
            None
        );
        assert_eq!(
            refined
                .pure_call(&tree("(send (lvar :b) :size)"))
                .unwrap()
                .ty,
            Some(one)
        );
        assert_eq!(refined.node(&tree("(lvar :a)")), Some(int));
    }

    #[test]
    fn a_join_unions_each_local_and_keeps_only_the_shared_pure_calls() {
        let mut steep = Steep::new();
        let int = steep
            .types
            .parse_canonical("(Name::Instance ::Integer)")
            .unwrap();
        let string = steep
            .types
            .parse_canonical("(Name::Instance ::String)")
            .unwrap();
        let call = |ty| PureCall {
            node: tree("(send nil :x)"),
            return_type: int,
            ty: Some(ty),
            receiver_type: None,
            reach: None,
        };
        let left = TypeEnv {
            locals: BTreeMap::from([("v".to_string(), (int, None))]),
            pure_calls: vec![call(int)],
            ..TypeEnv::default()
        };
        let right = TypeEnv {
            pure_calls: vec![call(string)],
            ..TypeEnv::default()
        };
        let joined = TypeEnv::default().join(&[&left, &right], &mut steep);
        let v = joined.name("v").unwrap();
        assert_eq!(
            canonical(&steep, v),
            "(Union  (Name::Instance ::Integer) (Nil ))"
        );
        let x = joined
            .pure_call(&tree("(send nil :x)"))
            .unwrap()
            .ty
            .unwrap();
        assert_eq!(
            canonical(&steep, x),
            "(Union  (Name::Instance ::Integer) (Name::Instance ::String))"
        );
    }
}

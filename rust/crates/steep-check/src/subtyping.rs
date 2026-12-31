//! `Steep::Subtyping::Check`, with its `Constraints` and `VariableVariance`.
//!
//! A check runs on one of the builder's `CheckState`s: the first is
//! `Builder#subtyping`, the one shapes fold unions with; a constraint solution
//! runs on a fresh one, as `Check.new` does in Ruby, while any shape it builds
//! still folds on the first.

use std::cell::RefCell;
use std::rc::Rc;
use steep_types::collections::{HashMap, HashSet};

use steep_rbs::definition::{Name, Res};
use steep_types::{Symbol, TypeId};

use crate::builder::{Builder, Config};
use crate::iface::{Block, Function, MethodType, Params, Pos};
use crate::shape::{Entry, Shape};
use crate::types::Substitution;

const ABORT_LIMIT: usize = 50;

/// What `Result::Base#success?` and `#failure?` say: a skipped branch is
/// neither. A failure keeps its `failure_path`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum R {
    Success,
    Failure(Rc<Step>),
    Skip,
}

/// One result on a `failure_path`, outermost first.
#[derive(PartialEq, Eq, Debug)]
pub struct Step {
    pub relation: Rel,
    /// `Result::Failure#error`, on the result that failed by itself.
    pub error: Option<Why>,
    pub next: Option<Rc<Step>>,
}

/// The `Relation` a result was made for.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Rel {
    /// Two types, method types, functions, params, or blocks (`None` where
    /// a method takes none).
    Pair(Option<TypeId>, Option<TypeId>),
    /// Two shapes.
    Interface(Rc<(Face, Face)>),
    /// Two shape entries.
    Entry(MethodTypes, MethodTypes),
    /// A shape entry and one method type.
    EntryMethod(MethodTypes, TypeId),
}

/// The method types of a shape's entry.
pub type MethodTypes = Rc<[TypeId]>;

/// What `Shape#to_s` writes of a shape.
#[derive(PartialEq, Eq, Debug)]
pub struct Face {
    pub ty: TypeId,
    pub private: bool,
    pub methods: Rc<Vec<Name>>,
}

impl Face {
    fn of(shape: &Shape) -> Face {
        Face {
            ty: shape.ty,
            private: shape.private,
            methods: shape.methods.names.clone(),
        }
    }
}

impl Rel {
    fn types(sub: TypeId, sup: TypeId) -> Rel {
        Rel::Pair(Some(sub), Some(sup))
    }

    fn shapes(sub: &Shape, sup: &Shape) -> Rel {
        Rel::Interface(Rc::new((Face::of(sub), Face::of(sup))))
    }
}

fn method_types(entry: &Entry) -> MethodTypes {
    entry.overloads.iter().map(|o| o.method_type).collect()
}

/// `Result::Failure`'s errors.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Why {
    UnknownPair,
    MethodMissing(String),
    BlockMismatch,
    ParameterMismatch,
    PolyMethodSubtyping,
    UnsatisfiedConstraints,
    SelfBindingMismatch,
    LoopAbort,
}

impl R {
    pub fn success(&self) -> bool {
        matches!(self, R::Success)
    }

    pub fn failure(&self) -> bool {
        matches!(self, R::Failure(_))
    }

    /// `Result#failure_path`, outermost first.
    pub fn failure_path(&self) -> Vec<&Step> {
        let mut path = Vec::new();
        let mut step = match self {
            R::Failure(step) => Some(step),
            _ => None,
        };
        while let Some(current) = step {
            path.push(current.as_ref());
            step = current.next.as_ref();
        }
        path
    }

    /// `Failure(relation, error)`.
    fn fail(relation: Rel, why: Why) -> R {
        R::Failure(Rc::new(Step {
            relation,
            error: Some(why),
            next: None,
        }))
    }

    /// `Expand(relation) { child }`.
    fn expand(relation: Rel, child: R) -> R {
        match child {
            R::Failure(next) => R::Failure(Rc::new(Step {
                relation,
                error: None,
                next: Some(next),
            })),
            other => other,
        }
    }

    fn wrap(relation: Rel, next: Option<Rc<Step>>) -> R {
        R::Failure(Rc::new(Step {
            relation,
            error: None,
            next,
        }))
    }
}

/// `Result::All`: branches run while none has failed.
#[derive(Default)]
struct All {
    failed: Option<Rc<Step>>,
}

impl All {
    fn running(&self) -> bool {
        self.failed.is_none()
    }

    fn take(&mut self, result: R) {
        if let (true, R::Failure(step)) = (self.running(), result) {
            self.failed = Some(step);
        }
    }

    /// The result for `relation`, which is only made where it failed.
    fn result(self, relation: impl FnOnce() -> Rel) -> R {
        match self.failed {
            None => R::Success,
            Some(step) => R::wrap(relation(), Some(step)),
        }
    }
}

/// `Result::Any`: branches run until one succeeds.
#[derive(Default)]
struct Any {
    succeeded: bool,
    first_failure: Option<Rc<Step>>,
}

impl Any {
    fn running(&self) -> bool {
        !self.succeeded
    }

    fn take(&mut self, result: R) {
        match result {
            R::Success => self.succeeded = true,
            R::Failure(step) if self.first_failure.is_none() => self.first_failure = Some(step),
            _ => {}
        }
    }

    fn result(self, relation: impl FnOnce() -> Rel) -> R {
        if self.succeeded {
            R::Success
        } else {
            R::wrap(relation(), self.first_failure)
        }
    }
}

#[derive(Default, Clone)]
struct VarBounds {
    subs: Vec<TypeId>,
    supers: Vec<TypeId>,
    skips: Vec<TypeId>,
}

/// `Subtyping::Constraints`.
#[derive(Default)]
pub struct Constraints {
    dictionary: Vec<(Symbol, VarBounds)>,
    vars: Vec<Symbol>,
}

pub struct Unsatisfiable;

impl Constraints {
    pub fn new(unknowns: &[Symbol]) -> Constraints {
        let mut constraints = Constraints::default();
        for &var in unknowns {
            constraints.unknown(var);
        }
        constraints
    }

    /// `Constraints#add_var`.
    pub fn add_var(&mut self, var: Symbol) -> Res<()> {
        self.vars.push(var);
        if self.is_unknown(var) {
            return Err("Unknown variable added as a free variable".to_string());
        }
        Ok(())
    }

    pub fn is_unknown(&self, var: Symbol) -> bool {
        self.dictionary.iter().any(|(v, _)| *v == var)
    }

    pub fn unknown(&mut self, var: Symbol) {
        if !self.is_unknown(var) {
            self.dictionary.push((var, VarBounds::default()));
        }
    }

    fn bounds(&self, var: Symbol) -> Res<&VarBounds> {
        self.dictionary
            .iter()
            .find(|(v, _)| *v == var)
            .map(|(_, b)| b)
            .ok_or_else(|| "key not found".to_string())
    }

    fn upper_bound_types(&self, var: Symbol, steep: &mut crate::types::Steep) -> Res<Vec<TypeId>> {
        let bounds = self.bounds(var)?.clone();
        Ok(if bounds.supers.is_empty() {
            bounds.skips
        } else if bounds.skips.is_empty() {
            bounds.supers
        } else {
            let skips: Vec<TypeId> = bounds
                .skips
                .iter()
                .map(|&t| steep.equality_key(t))
                .collect();
            bounds
                .supers
                .into_iter()
                .filter(|&t| !skips.contains(&steep.equality_key(t)))
                .collect()
        })
    }

    pub fn has_constraint(&self, var: Symbol, steep: &mut crate::types::Steep) -> Res<bool> {
        Ok(!self.upper_bound_types(var, steep)?.is_empty() || !self.bounds(var)?.subs.is_empty())
    }

    pub fn upper_bound(
        &self,
        var: Symbol,
        skip: bool,
        steep: &mut crate::types::Steep,
    ) -> Res<TypeId> {
        let types = if skip {
            self.upper_bound_types(var, steep)?
        } else {
            self.bounds(var)?.supers.clone()
        };
        Ok(match types.len() {
            0 => steep.base(steep.k.top),
            1 => types[0],
            _ => steep.intersection(&types),
        })
    }

    pub fn lower_bound(&self, var: Symbol, steep: &mut crate::types::Steep) -> Res<TypeId> {
        let types = self.bounds(var)?.subs.clone();
        Ok(match types.len() {
            0 => steep.base(steep.k.bot),
            1 => types[0],
            _ => steep.union(&types),
        })
    }
}

fn insert_set(set: &mut Vec<TypeId>, ty: TypeId, steep: &mut crate::types::Steep) {
    let key = steep.equality_key(ty);
    if !set.iter().any(|&t| steep.equality_key(t) == key) {
        set.push(ty);
    }
}

type CacheKey = (
    TypeId,
    TypeId,
    Option<TypeId>,
    Option<TypeId>,
    Option<TypeId>,
    Vec<(Symbol, TypeId)>,
);

/// One `Subtyping::Check` instance.
#[derive(Default)]
pub struct CheckState {
    self_type: Option<TypeId>,
    instance_type: Option<TypeId>,
    class_type: Option<TypeId>,
    constraints: Option<Rc<RefCell<Constraints>>>,
    assumptions: Option<HashSet<(TypeId, TypeId)>>,
    bounds: Vec<Vec<(Symbol, Option<TypeId>)>>,
    ground: HashMap<(TypeId, TypeId), R>,
    cache: HashMap<CacheKey, R>,
}

type Pairs = Vec<(TypeId, TypeId)>;

impl<'a> Builder<'a> {
    fn st(&mut self, c: usize) -> &mut CheckState {
        &mut self.checks[c]
    }

    fn constraints(&self, c: usize) -> Res<Rc<RefCell<Constraints>>> {
        self.checks[c]
            .constraints
            .clone()
            .ok_or_else(|| "no constraints".to_string())
    }

    fn check_self_type(&self, c: usize) -> Res<TypeId> {
        self.checks[c]
            .self_type
            .ok_or_else(|| "no self type".to_string())
    }

    fn check_instance_type(&mut self, c: usize) -> TypeId {
        match self.checks[c].instance_type {
            Some(t) => t,
            None => self.factory.steep.base(self.factory.steep.k.instance),
        }
    }

    fn check_class_type(&mut self, c: usize) -> TypeId {
        match self.checks[c].class_type {
            Some(t) => t,
            None => self.factory.steep.base(self.factory.steep.k.class),
        }
    }

    pub fn with_context<T>(
        &mut self,
        c: usize,
        self_type: TypeId,
        instance_type: TypeId,
        class_type: TypeId,
        constraints: Rc<RefCell<Constraints>>,
        body: impl FnOnce(&mut Self) -> Res<T>,
    ) -> Res<T> {
        {
            let st = self.st(c);
            st.self_type = Some(self_type);
            st.instance_type = Some(instance_type);
            st.class_type = Some(class_type);
            st.constraints = Some(constraints);
            st.assumptions = Some(HashSet::default());
        }
        let result = body(self);
        let st = self.st(c);
        st.self_type = None;
        st.instance_type = None;
        st.class_type = None;
        st.constraints = None;
        st.assumptions = None;
        result
    }

    /// Opens a scope of variable bounds; `pop_bounds` closes it.
    pub fn push_bounds(&mut self, c: usize, bounds: Vec<(Symbol, Option<TypeId>)>) {
        self.st(c).bounds.push(bounds);
    }

    pub fn pop_bounds(&mut self, c: usize) {
        self.st(c).bounds.pop();
    }

    /// How many bound frames context `c` holds, to `truncate_bounds` back to.
    pub fn bounds_depth(&mut self, c: usize) -> usize {
        self.st(c).bounds.len()
    }

    pub fn truncate_bounds(&mut self, c: usize, depth: usize) {
        self.st(c).bounds.truncate(depth);
    }

    pub fn push_variable_bounds<T>(
        &mut self,
        c: usize,
        bounds: Vec<(Symbol, Option<TypeId>)>,
        body: impl FnOnce(&mut Self) -> Res<T>,
    ) -> Res<T> {
        self.st(c).bounds.push(bounds);
        let result = body(self);
        self.st(c).bounds.pop();
        result
    }

    fn variable_upper_bound(&self, c: usize, name: Symbol) -> Option<TypeId> {
        for hash in self.checks[c].bounds.iter().rev() {
            if let Some(&(_, bound)) = hash.iter().find(|(n, _)| *n == name) {
                return bound;
            }
        }
        None
    }

    fn variable_upper_bounds(&self, c: usize) -> HashMap<Symbol, TypeId> {
        let mut merged: HashMap<Symbol, Option<TypeId>> = HashMap::default();
        for hash in &self.checks[c].bounds {
            for &(name, bound) in hash {
                merged.insert(name, bound);
            }
        }
        merged
            .into_iter()
            .filter_map(|(name, bound)| bound.map(|b| (name, b)))
            .collect()
    }

    /// `Check#check`.
    #[allow(clippy::too_many_arguments)]
    pub fn check(
        &mut self,
        c: usize,
        sub: TypeId,
        sup: TypeId,
        constraints: Rc<RefCell<Constraints>>,
        self_type: TypeId,
        instance_type: TypeId,
        class_type: TypeId,
    ) -> Res<R> {
        self.with_context(c, self_type, instance_type, class_type, constraints, |b| {
            b.check_type(c, sub, sup)
        })
    }

    /// `Check#subtype?`, run in a nested context that restores the outer one.
    pub fn subtype(&mut self, c: usize, sub: TypeId, sup: TypeId) -> Res<bool> {
        let st = &self.checks[c];
        let saved = (
            st.self_type,
            st.instance_type,
            st.class_type,
            st.constraints.clone(),
            st.assumptions.clone(),
        );
        let any = self.factory.steep.base(self.factory.steep.k.any);
        let result = self.check(
            c,
            sub,
            sup,
            Rc::new(RefCell::new(Constraints::default())),
            any,
            any,
            any,
        );
        let st = self.st(c);
        st.self_type = saved.0;
        st.instance_type = saved.1;
        st.class_type = saved.2;
        st.constraints = saved.3;
        st.assumptions = saved.4;
        Ok(result?.success())
    }

    fn covers_strictly(&mut self, c: usize, sup: TypeId, sub: TypeId) -> Res<bool> {
        if self.factory.steep.same(sup, sub) {
            return Ok(false);
        }
        Ok(self.subtype(c, sub, sup)? && !self.subtype(c, sup, sub)?)
    }

    /// `Check#simplify`.
    pub fn simplify(&mut self, c: usize, ty: TypeId) -> Res<TypeId> {
        let steep = &self.factory.steep;
        let kind = steep.kind(ty);
        let union = kind == steep.k.union;
        if !(union || kind == steep.k.intersection)
            || steep.kids(ty).len() <= 1
            || steep.has_free_variables(ty)
        {
            return Ok(ty);
        }
        let members = steep.kids(ty).to_vec();
        let mut kept: Vec<TypeId> = Vec::new();
        for candidate in members.iter().copied() {
            let mut dropped = false;
            for &k in &kept {
                let covered = if union {
                    self.covers_strictly(c, k, candidate)?
                } else {
                    self.covers_strictly(c, candidate, k)?
                };
                if covered {
                    dropped = true;
                    break;
                }
            }
            if dropped {
                continue;
            }
            let mut next = Vec::new();
            for &k in &kept {
                let covered = if union {
                    self.covers_strictly(c, candidate, k)?
                } else {
                    self.covers_strictly(c, k, candidate)?
                };
                if !covered {
                    next.push(k);
                }
            }
            kept = next;
            kept.push(candidate);
        }
        if kept.len() == members.len() {
            return Ok(ty);
        }
        Ok(if union {
            self.factory.steep.union(&kept)
        } else {
            self.factory.steep.intersection(&kept)
        })
    }

    fn free_var_names(&self, ty: TypeId, out: &mut Vec<Symbol>) {
        let steep = &self.factory.steep;
        if steep.kind(ty) == steep.k.var {
            let name = steep.atom(ty);
            if !out.contains(&name) {
                out.push(name);
            }
            return;
        }
        for &kid in steep.kids(ty) {
            self.free_var_names(kid, out);
        }
    }

    fn used_as_untyped(&self, ty: TypeId) -> bool {
        let steep = &self.factory.steep;
        let any = |t: TypeId| steep.kind(t) == steep.k.any;
        any(ty) || (steep.kind(ty) == steep.k.union && steep.kids(ty).iter().any(|&t| any(t)))
    }

    /// `Check#check_type`.
    pub fn check_type(&mut self, c: usize, sub: TypeId, sup: TypeId) -> Res<R> {
        let assumptions = self.checks[c]
            .assumptions
            .as_ref()
            .ok_or("no assumptions")?
            .len();
        if assumptions > ABORT_LIMIT {
            return Ok(R::fail(Rel::types(sub, sup), Why::LoopAbort));
        }
        let k = self.factory.steep.k;
        let (sub_kind, sup_kind) = (self.factory.steep.kind(sub), self.factory.steep.kind(sup));
        if self.factory.steep.same(sub, sup)
            || self.used_as_untyped(sub)
            || self.used_as_untyped(sup)
            || sup_kind == k.void
            || sup_kind == k.top
            || sub_kind == k.bot
        {
            return Ok(R::Success);
        }
        let key = (
            self.factory.steep.equality_key(sub),
            self.factory.steep.equality_key(sup),
        );
        let ground = !self.factory.steep.has_free_variables(sub)
            && !self.factory.steep.has_free_variables(sup);
        if ground {
            if let Some(cached) = self.checks[c].ground.get(&key) {
                return Ok(cached.clone());
            }
            if self.assumed(c, key) {
                return Ok(R::Success);
            }
            let result = self.assuming(c, key, |b| b.check_type0(c, sub, sup))?;
            self.st(c).ground.insert(key, cache_value(result.clone()));
            return Ok(result);
        }
        let mut fvs = Vec::new();
        self.free_var_names(sub, &mut fvs);
        self.free_var_names(sup, &mut fvs);
        let mut bounds: Vec<(Symbol, TypeId)> = Vec::new();
        for &var in &fvs {
            if let Some(bound) = self.variable_upper_bound(c, var) {
                bounds.push((var, self.factory.steep.equality_key(bound)));
            }
        }
        bounds.sort();
        let context = (
            self.checks[c].self_type,
            self.checks[c].instance_type,
            self.checks[c].class_type,
        );
        let context = (
            context.0.map(|t| self.factory.steep.equality_key(t)),
            context.1.map(|t| self.factory.steep.equality_key(t)),
            context.2.map(|t| self.factory.steep.equality_key(t)),
        );
        let cache_key: CacheKey = (key.0, key.1, context.0, context.1, context.2, bounds);
        let cached = self.checks[c].cache.get(&cache_key).cloned();
        let constraints = self.constraints(c)?;
        let unknown_free = fvs.iter().any(|&v| constraints.borrow().is_unknown(v));
        if let Some(cached) = cached {
            if !unknown_free {
                return Ok(cached);
            }
        }
        if self.assumed(c, key) {
            return Ok(R::Success);
        }
        let result = self.assuming(c, key, |b| b.check_type0(c, sub, sup))?;
        self.st(c)
            .cache
            .insert(cache_key, cache_value(result.clone()));
        Ok(result)
    }

    fn assumed(&self, c: usize, key: (TypeId, TypeId)) -> bool {
        self.checks[c]
            .assumptions
            .as_ref()
            .is_some_and(|a| a.contains(&key))
    }

    fn assuming(
        &mut self,
        c: usize,
        key: (TypeId, TypeId),
        body: impl FnOnce(&mut Self) -> Res<R>,
    ) -> Res<R> {
        if let Some(a) = self.st(c).assumptions.as_mut() {
            a.insert(key);
        }
        let result = body(self);
        if let Some(a) = self.st(c).assumptions.as_mut() {
            a.remove(&key);
        }
        result
    }

    fn hole_depth(&self, c: usize, ty: TypeId) -> Option<usize> {
        let steep = &self.factory.steep;
        if steep.kind(ty) == steep.k.var {
            let unknown = self.checks[c]
                .constraints
                .as_ref()
                .is_some_and(|cs| cs.borrow().is_unknown(steep.atom(ty)));
            return unknown.then_some(1);
        }
        steep
            .each_child(ty)
            .into_iter()
            .filter_map(|child| self.hole_depth(c, child).map(|d| d + 1))
            .min()
    }

    /// The members in the order `sort_by { hole_path }` tries them: those
    /// nearest an unknown variable first.
    fn by_hole_path(&self, c: usize, members: &[TypeId]) -> Vec<TypeId> {
        let mut keyed: Vec<(i64, TypeId)> = members
            .iter()
            .map(|&m| (self.hole_depth(c, m).map_or(i64::MIN, |d| -(d as i64)), m))
            .collect();
        keyed.sort_by_key(|&(key, _)| key);
        keyed.into_iter().map(|(_, m)| m).collect()
    }

    fn add_constraint(
        &mut self,
        c: usize,
        var: Symbol,
        sub: Option<TypeId>,
        sup: Option<TypeId>,
    ) -> Res<()> {
        let constraints = self.constraints(c)?;
        self.add_bound(&constraints, var, sub, sup, false)
    }

    /// `Constraints#add`: a lower and an upper bound of `var`, each with the
    /// unknowns it mentions eliminated; `skip` also records them as bounds
    /// `solution` leaves out where others exist.
    pub fn add_bound(
        &mut self,
        constraints: &Rc<RefCell<Constraints>>,
        var: Symbol,
        sub: Option<TypeId>,
        sup: Option<TypeId>,
        skip: bool,
    ) -> Res<()> {
        let k = self.factory.steep.k;
        let boolean = self.factory.steep.base(k.boolean);
        let logic = |b: &Self, t: TypeId| b.is_logic(b.factory.steep.kind(t));
        let sub = sub.map(|t| if logic(self, t) { boolean } else { t });
        let sup = sup.map(|t| if logic(self, t) { boolean } else { t });
        let mut cs = constraints.borrow_mut();
        let vars = cs.vars.clone();
        let steep = &mut self.factory.steep;
        let entry = cs
            .dictionary
            .iter_mut()
            .find(|(v, _)| *v == var)
            .map(|(_, b)| b)
            .ok_or("key not found")?;
        if let Some(sup) = sup.filter(|&t| steep.kind(t) != k.top) {
            let top = steep.base(k.top);
            let ty = eliminate_variable(steep, &vars, sup, top);
            insert_set(&mut entry.supers, ty, steep);
            if skip {
                insert_set(&mut entry.skips, ty, steep);
            }
        }
        if let Some(sub) = sub.filter(|&t| steep.kind(t) != k.bot) {
            let bot = steep.base(k.bot);
            let ty = eliminate_variable(steep, &vars, sub, bot);
            insert_set(&mut entry.subs, ty, steep);
            if skip {
                insert_set(&mut entry.skips, ty, steep);
            }
        }
        let (subs, supers) = (entry.subs.clone(), entry.supers.clone());
        let unknowns: Vec<Symbol> = cs.dictionary.iter().map(|(v, _)| *v).collect();
        drop(cs);
        let mentions = |b: &Self, types: &[TypeId]| {
            let mut names = Vec::new();
            for &t in types {
                b.free_var_names(t, &mut names);
            }
            names.iter().any(|n| unknowns.contains(n))
        };
        if mentions(self, &supers) && mentions(self, &subs) {
            return Err("UnsatisfiedInvariantError".to_string());
        }
        Ok(())
    }

    /// `Check#check_type0`.
    fn check_type0(&mut self, c: usize, sub: TypeId, sup: TypeId) -> Res<R> {
        let k = self.factory.steep.k;
        let kind = |b: &Self, t: TypeId| b.factory.steep.kind(t);
        let (sk, pk) = (kind(self, sub), kind(self, sup));
        let relation = Rel::types(sub, sup);
        let unknown_pair = || R::fail(relation.clone(), Why::UnknownPair);
        if self.same_type(c, sub, sup)? {
            return Ok(R::Success);
        }
        if sk == k.any || pk == k.any || pk == k.void || pk == k.top || sk == k.bot {
            return Ok(R::Success);
        }
        if pk == k.boolean {
            let tf = self.true_false();
            return Ok(R::expand(relation, self.check_type(c, sub, tf)?));
        }
        if sk == k.boolean || self.is_logic(sk) {
            let tf = self.true_false();
            return Ok(R::expand(relation, self.check_type(c, tf, sup)?));
        }
        let instance_type = self.check_instance_type(c);
        let instance_is_instance = kind(self, instance_type) == k.instance;
        if sk == k.instance && !instance_is_instance {
            return Ok(R::expand(relation, self.check_type(c, instance_type, sup)?));
        }
        if pk == k.instance && !instance_is_instance {
            return self.both_ways(c, relation, sub, instance_type);
        }
        let instance_is_class = kind(self, instance_type) == k.class;
        if sk == k.class && !instance_is_class {
            let class_type = self.check_class_type(c);
            return Ok(R::expand(relation, self.check_type(c, class_type, sup)?));
        }
        if pk == k.class && !instance_is_class {
            let class_type = self.check_class_type(c);
            return self.both_ways(c, relation, sub, class_type);
        }
        if sk == k.alias {
            let expanded = self.factory.expand_alias(sub)?;
            return Ok(R::expand(relation, self.check_type(c, expanded, sup)?));
        }
        if pk == k.alias {
            let expanded = self.factory.expand_alias(sup)?;
            return Ok(R::expand(relation, self.check_type(c, sub, expanded)?));
        }
        let constraints = self.constraints(c)?;
        if pk == k.var
            && constraints
                .borrow()
                .is_unknown(self.factory.steep.atom(sup))
        {
            let name = self.factory.steep.atom(sup);
            if let Some(ub) = self.variable_upper_bound(c, name) {
                let result = R::expand(relation, self.check_type(c, sub, ub)?);
                if result.success() {
                    self.add_constraint(c, name, Some(sub), None)?;
                }
                return Ok(result);
            }
            self.add_constraint(c, name, Some(sub), None)?;
            return Ok(R::Success);
        }
        if sk == k.var
            && constraints
                .borrow()
                .is_unknown(self.factory.steep.atom(sub))
        {
            let name = self.factory.steep.atom(sub);
            self.add_constraint(c, name, None, Some(sup))?;
            return Ok(R::Success);
        }
        if sk == k.var {
            if let Some(ub) = self.variable_upper_bound(c, self.factory.steep.atom(sub)) {
                return Ok(R::expand(relation, self.check_type(c, ub, sup)?));
            }
        }
        let sub_members = self.factory.steep.kids(sub).to_vec();
        let sup_members = self.factory.steep.kids(sup).to_vec();
        if sk == k.intersection && pk == k.union {
            let mut base = Any::default();
            for (expanding_super, members) in [(true, &sup_members), (false, &sub_members)] {
                if !base.running() {
                    break;
                }
                let mut any = Any::default();
                for member in self.by_hole_path(c, members) {
                    if !any.running() {
                        break;
                    }
                    let r = if expanding_super {
                        self.check_type(c, sub, member)?
                    } else {
                        self.check_type(c, member, sup)?
                    };
                    any.take(r);
                }
                base.take(any.result(|| relation.clone()));
            }
            return Ok(base.result(|| relation));
        }
        if pk == k.intersection {
            let mut all = All::default();
            for member in sup_members {
                if !all.running() {
                    break;
                }
                let r = self.check_type(c, sub, member)?;
                all.take(r);
            }
            return Ok(all.result(|| relation));
        }
        if sk == k.union {
            let mut all = All::default();
            for member in sub_members {
                if !all.running() {
                    break;
                }
                let r = self.check_type(c, member, sup)?;
                all.take(r);
            }
            return Ok(all.result(|| relation));
        }
        if sk == k.intersection {
            let mut any = Any::default();
            for member in self.by_hole_path(c, &sub_members) {
                if !any.running() {
                    break;
                }
                let r = self.check_type(c, member, sup)?;
                any.take(r);
            }
            return Ok(any.result(|| relation));
        }
        if pk == k.union {
            if sk == k.literal
                && !self.factory.steep.has_free_variables(sup)
                && sup_members
                    .iter()
                    .any(|&m| kind(self, m) == k.literal && m == sub)
            {
                return Ok(R::Success);
            }
            let mut any = Any::default();
            for member in self.by_hole_path(c, &sup_members) {
                if !any.running() {
                    break;
                }
                let r = self.check_type(c, sub, member)?;
                any.take(r);
            }
            if sk == k.self_type {
                let self_type = self.check_self_type(c)?;
                if kind(self, self_type) != k.self_type && any.running() {
                    let r = self.check_type(c, self_type, sup)?;
                    any.take(r);
                }
            }
            return Ok(any.result(|| relation));
        }
        if sk == k.self_type {
            let self_type = self.check_self_type(c)?;
            if kind(self, self_type) != k.self_type {
                return Ok(R::expand(relation, self.check_type(c, self_type, sup)?));
            }
        }
        if pk == k.interface {
            let Some((sub_shape, sup_shape)) = self.relation_shapes(c, sub, sup)? else {
                return Ok(unknown_pair());
            };
            let result = self.check_interface(c, &sub_shape, &sup_shape)?;
            return Ok(R::expand(relation, result));
        }
        let names = [k.name_instance, k.interface, k.singleton, k.alias];
        if names.contains(&sk) && names.contains(&pk) {
            let same_name = self.factory.steep.atom(sub) == self.factory.steep.atom(sup);
            if same_name && sk == pk {
                if self.arg_type(sub) && self.arg_type(sup) {
                    return self.check_type_arg(c, sub, sup);
                }
                return Ok(R::Success);
            }
            let possible = if sk == k.name_instance {
                self.super_types(sub, false)?
            } else if sk == k.singleton {
                self.super_types(sub, true)?
            } else {
                Vec::new()
            };
            if possible.is_empty() {
                return Ok(unknown_pair());
            }
            let mut any = Any::default();
            for candidate in possible {
                if !any.running() {
                    break;
                }
                let r = self.check_type(c, candidate, sup)?;
                any.take(r);
            }
            return Ok(any.result(|| relation));
        }
        if (sk == k.proc || sk == k.closed_proc) && (pk == k.proc || pk == k.closed_proc) {
            return self.check_proc(c, sub, sup);
        }
        if sk == k.tuple && pk == k.tuple {
            if sub_members.len() != sup_members.len() {
                return Ok(unknown_pair());
            }
            let mut all = All::default();
            for (&a, &b) in sub_members.iter().zip(&sup_members) {
                if !all.running() {
                    break;
                }
                let r = self.check_type(c, a, b)?;
                all.take(r);
            }
            return Ok(all.result(|| relation));
        }
        if sk == k.tuple && pk == k.name_instance && self.names(sup, "::Array") {
            let element = self.factory.steep.union(&sub_members);
            let arg = *sup_members.first().ok_or("Array without an argument")?;
            return Ok(R::expand(relation, self.check_type(c, element, arg)?));
        }
        if sk == k.tuple {
            let element = self.factory.steep.union(&sub_members);
            let array = self.instance_of("::Array", &[element]);
            return self.check_as_collection(c, relation, array, sub, sup);
        }
        if sk == k.record && pk == k.record {
            return self.check_records(c, sub, sup);
        }
        if sk == k.record {
            let fields = sub_members.clone();
            let keys: Vec<TypeId> = fields
                .iter()
                .map(|&f| {
                    let atom = self
                        .factory
                        .steep
                        .types
                        .text(self.factory.steep.atom(f))
                        .to_string();
                    self.factory.steep.record_key_type(&atom)
                })
                .collect();
            let values: Vec<TypeId> = fields
                .iter()
                .map(|&f| self.factory.steep.kids(f)[0])
                .collect();
            let key_type = self.factory.steep.union(&keys);
            let value_type = self.factory.steep.union(&values);
            let hash = self.instance_of("::Hash", &[key_type, value_type]);
            return self.check_as_collection(c, relation, hash, sub, sup);
        }
        if (sk == k.proc || sk == k.closed_proc)
            && pk == k.name_instance
            && self.names(sup, "::Proc")
        {
            return Ok(R::Success);
        }
        if pk == k.literal {
            let value = self
                .factory
                .steep
                .types
                .text(self.factory.steep.atom(sup))
                .to_string();
            let holds = (value == "b:true"
                && sk == k.name_instance
                && self.names(sub, "::TrueClass"))
                || (value == "b:false" && sk == k.name_instance && self.names(sub, "::FalseClass"));
            return Ok(if holds { R::Success } else { unknown_pair() });
        }
        if pk == k.nil && sk == k.name_instance && self.names(sub, "::NilClass") {
            return Ok(R::Success);
        }
        let back = if sk == k.object_state {
            Some(self.factory.steep.kids(sub)[0])
        } else if sk == k.anonymous_class {
            Some(
                self.factory
                    .steep
                    .intern(k.singleton, &self.names_text(sub), &[]),
            )
        } else if sk == k.finite_set {
            Some(self.finite_set_back_type(sub))
        } else if sk == k.literal || crate::types::not_in_rbs_leaf(&k, sk) {
            Some(self.literal_back_type(sub))
        } else {
            None
        };
        match back {
            Some(back) => Ok(R::expand(relation, self.check_type(c, back, sup)?)),
            None => Ok(unknown_pair()),
        }
    }

    /// `T <: instance` and `T <: class`, tested both ways.
    fn both_ways(&mut self, c: usize, relation: Rel, sub: TypeId, other: TypeId) -> Res<R> {
        let mut all = All::default();
        let r = self.check_type(c, sub, other)?;
        all.take(r);
        if all.running() {
            let r = self.check_type(c, other, sub)?;
            all.take(r);
        }
        Ok(all.result(|| relation))
    }

    /// A tuple or record checked as the array or hash it builds, then by
    /// the shapes.
    fn check_as_collection(
        &mut self,
        c: usize,
        relation: Rel,
        collection: TypeId,
        sub: TypeId,
        sup: TypeId,
    ) -> Res<R> {
        let mut any = Any::default();
        let r = self.check_type(c, collection, sup)?;
        any.take(r);
        if let Some((sub_shape, sup_shape)) = self.relation_shapes(c, sub, sup)? {
            if any.running() {
                let r = self.check_interface(c, &sub_shape, &sup_shape)?;
                any.take(r);
            }
        }
        Ok(any.result(|| relation))
    }

    fn names_text(&self, ty: TypeId) -> String {
        let steep = &self.factory.steep;
        steep.types.text(steep.atom(ty)).to_string()
    }

    fn names(&self, ty: TypeId, name: &str) -> bool {
        let steep = &self.factory.steep;
        steep.types.text(steep.atom(ty)) == name
    }

    fn true_false(&mut self) -> TypeId {
        let literal = self.factory.steep.k.literal;
        let t = self.factory.steep.intern(literal, "b:true", &[]);
        let f = self.factory.steep.intern(literal, "b:false", &[]);
        self.factory.steep.union(&[t, f])
    }

    fn arg_type(&self, ty: TypeId) -> bool {
        let steep = &self.factory.steep;
        let kind = steep.kind(ty);
        (kind == steep.k.name_instance || kind == steep.k.interface) && !steep.kids(ty).is_empty()
    }

    /// Both sides' public shapes, read with each side as `self`: `None` where
    /// either has none.
    fn relation_shapes(
        &mut self,
        c: usize,
        sub: TypeId,
        sup: TypeId,
    ) -> Res<Option<(Shape, Shape)>> {
        let mut shapes = Vec::new();
        for ty in [sub, sup] {
            let config = Config {
                self_type: Some(ty),
                variable_bounds: self.variable_upper_bounds(c),
                ..Config::default()
            };
            match self.shape(ty, &config)? {
                Some(shape) => shapes.push(shape.public_shape()),
                None => return Ok(None),
            }
        }
        let sup_shape = shapes.pop().expect("sup");
        let sub_shape = shapes.pop().expect("sub");
        Ok(Some((sub_shape, sup_shape)))
    }

    /// `Check#instance_super_types` / `#singleton_super_types`.
    fn super_types(&mut self, ty: TypeId, singleton: bool) -> Res<Vec<TypeId>> {
        let name: Name = Rc::from(self.factory.steep.types.text(self.factory.steep.atom(ty)));
        let normalized = self
            .factory
            .builder
            .env()
            .normalize_module_name(&name)
            .ok_or_else(|| format!("NoTypeFoundError: {name}"))?;
        let ancestors = self
            .factory
            .builder
            .direct_ancestors(&Rc::from(normalized.as_str()), singleton);
        let args = self.factory.steep.kids(ty).to_vec();
        let subst = if !singleton && !args.is_empty() {
            let params: Vec<Symbol> = self
                .factory
                .builder
                .env()
                .declared_params(&normalized)
                .unwrap_or_default()
                .iter()
                .map(|p| p.name())
                .collect::<Vec<_>>()
                .into_iter()
                .map(|p| {
                    let text = self.factory.builder.types().text(p).to_string();
                    self.factory.steep.types.symbol(&text)
                })
                .collect();
            Some(Substitution::build(&params, &args))
        } else {
            None
        };
        let mut out = Vec::new();
        for ancestor in ancestors {
            if ancestor.singleton {
                out.push(self.singleton_of(&ancestor.name));
                continue;
            }
            let mut converted = Vec::new();
            for arg in ancestor.args {
                let ty = self.factory.ty(arg);
                converted.push(match &subst {
                    Some(s) => self.factory.steep.apply(ty, s),
                    None => ty,
                });
            }
            let is_interface = ancestor
                .name
                .rsplit("::")
                .next()
                .is_some_and(|l| l.starts_with('_'));
            let kind = if is_interface {
                self.factory.steep.k.interface
            } else {
                self.factory.steep.k.name_instance
            };
            out.push(self.factory.steep.intern(kind, &ancestor.name, &converted));
        }
        Ok(out)
    }

    fn check_type_arg(&mut self, c: usize, sub: TypeId, sup: TypeId) -> Res<R> {
        let sub_args = self.factory.steep.kids(sub).to_vec();
        let sup_args = self.factory.steep.kids(sup).to_vec();
        let name = self
            .factory
            .steep
            .types
            .text(self.factory.steep.atom(sup))
            .to_string();
        let variances: Vec<&'static str> = self
            .factory
            .builder
            .env()
            .declared_params(&name)
            .ok_or_else(|| format!("NoTypeFoundError: {name}"))?
            .iter()
            .map(|p| p.variance())
            .collect();
        let mut all = All::default();
        for (index, &sub_arg) in sub_args.iter().enumerate() {
            let sup_arg = *sup_args.get(index).ok_or("missing argument")?;
            let variance = *variances.get(index).ok_or("missing parameter")?;
            let relations = match variance {
                "covariant" => vec![(sub_arg, sup_arg)],
                "contravariant" => vec![(sup_arg, sub_arg)],
                _ => vec![(sub_arg, sup_arg), (sup_arg, sub_arg)],
            };
            for (a, b) in relations {
                if !all.running() {
                    break;
                }
                let r = self.check_type(c, a, b)?;
                all.take(r);
            }
        }
        Ok(all.result(|| Rel::types(sub, sup)))
    }

    fn same_type(&mut self, c: usize, sub: TypeId, sup: TypeId) -> Res<bool> {
        let key = (
            self.factory.steep.equality_key(sub),
            self.factory.steep.equality_key(sup),
        );
        if self.assumed(c, key) && self.assumed(c, (key.1, key.0)) {
            return Ok(true);
        }
        let a = self.factory.normalize_type(sub);
        let b = self.factory.normalize_type(sup);
        Ok(match (a, b) {
            (Some(a), Some(b)) => self.factory.steep.same(a, b),
            (None, None) => true,
            _ => false,
        })
    }

    fn check_records(&mut self, c: usize, sub: TypeId, sup: TypeId) -> Res<R> {
        let field = |b: &Self, f: TypeId| {
            let steep = &b.factory.steep;
            (
                steep.atom(f),
                steep.kind(f) == steep.k.field,
                steep.kids(f)[0],
            )
        };
        let sub_fields: Vec<_> = self
            .factory
            .steep
            .kids(sub)
            .to_vec()
            .into_iter()
            .map(|f| field(self, f))
            .collect();
        let sup_fields: Vec<_> = self
            .factory
            .steep
            .kids(sup)
            .to_vec()
            .into_iter()
            .map(|f| field(self, f))
            .collect();
        let mut unchecked: Vec<Symbol> = sub_fields.iter().map(|f| f.0).collect();
        let mut all = All::default();
        for (key, required, sup_value) in sup_fields {
            let sub_value = sub_fields.iter().find(|f| f.0 == key).map(|f| f.2);
            let relation = if required {
                let nil = self.factory.steep.base(self.factory.steep.k.nil);
                Some((sub_value.unwrap_or(nil), sup_value))
            } else {
                sub_value.map(|s| (s, sup_value))
            };
            if let Some((a, b)) = relation {
                if all.running() {
                    let r = self.check_type(c, a, b)?;
                    all.take(r);
                }
            }
            unchecked.retain(|&k| k != key);
        }
        if !unchecked.is_empty() {
            return Ok(R::fail(Rel::types(sub, sup), Why::UnknownPair));
        }
        Ok(all.result(|| Rel::types(sub, sup)))
    }

    fn check_proc(&mut self, c: usize, sub: TypeId, sup: TypeId) -> Res<R> {
        let parts = |b: &Self, p: TypeId| {
            let steep = &b.factory.steep;
            let text = steep.types.text(steep.atom(p));
            let atom = text
                .split_once('|')
                .map_or(text, |(flags, _)| flags)
                .to_string();
            let kids = steep.kids(p).to_vec();
            let mut rest = kids[1..].iter();
            let block = atom.starts_with('1').then(|| *rest.next().unwrap());
            let self_type = atom.ends_with('1').then(|| *rest.next().unwrap());
            (kids[0], block, self_type)
        };
        let (sub_fn, sub_block, sub_self) = parts(self, sub);
        let (sup_fn, sup_block, sup_self) = parts(self, sup);
        let relation = Rel::types(sub, sup);
        let name = "__proc__";
        let mut all = All::default();
        let (sub_function, sup_function) = (
            self.factory.steep.read_function(sub_fn),
            self.factory.steep.read_function(sup_fn),
        );
        let r = self.check_function(c, name, &sub_function, &sup_function)?;
        all.take(r);
        if let Some(r) = self.check_self_type_binding(c, relation.clone(), sub_self, sup_self)? {
            all.take(r);
        }
        if all.running() {
            let blocks = (
                sub_block.map(|b| self.factory.steep.read_block(b)),
                sup_block.map(|b| self.factory.steep.read_block(b)),
            );
            let block_relation = Rel::Pair(sub_block, sup_block);
            match expand_block_given(&blocks.0, &blocks.1) {
                BlockGiven::Neither => {}
                BlockGiven::Failure => all.take(R::fail(block_relation, Why::BlockMismatch)),
                BlockGiven::Both(pair) => {
                    let r = self.check_block_pair(c, name, block_relation, &pair)?;
                    all.take(r);
                }
            }
        }
        Ok(all.result(|| relation))
    }

    /// The `All` over two given blocks: the self binding, then the
    /// functions the other way round.
    fn check_block_pair(
        &mut self,
        c: usize,
        name: &str,
        relation: Rel,
        pair: &(Block, Block),
    ) -> Res<R> {
        let (sub_b, sup_b) = pair;
        let mut inner = All::default();
        if let Some(r) =
            self.check_self_type_binding(c, relation.clone(), sup_b.self_type, sub_b.self_type)?
        {
            inner.take(r);
        }
        if inner.running() {
            let r = self.check_function(c, name, &sup_b.function, &sub_b.function)?;
            inner.take(r);
        }
        Ok(inner.result(|| relation))
    }

    fn check_interface(&mut self, c: usize, sub: &Shape, sup: &Shape) -> Res<R> {
        let mut pairs = Vec::new();
        for name in self.method_names(&sup.methods)? {
            let Some(sup_entry) = self.entry(&sup.methods, &name)? else {
                continue;
            };
            match self.entry(&sub.methods, &name)? {
                Some(sub_entry) => pairs.push((name, sub_entry, sup_entry)),
                None => {
                    let name = name.to_string();
                    return Ok(R::fail(Rel::shapes(sub, sup), Why::MethodMissing(name)));
                }
            }
        }
        let mut all = All::default();
        for (name, sub_entry, sup_entry) in pairs {
            if !all.running() {
                break;
            }
            let mut methods = All::default();
            for sup_overload in sup_entry.overloads.iter() {
                if !methods.running() {
                    break;
                }
                let mut any = Any::default();
                for sub_overload in sub_entry.overloads.iter() {
                    if !any.running() {
                        break;
                    }
                    let r = self.check_generic_method_type(
                        c,
                        &name,
                        sub_overload.method_type,
                        sup_overload.method_type,
                    )?;
                    any.take(r);
                }
                methods.take(any.result(|| {
                    Rel::EntryMethod(method_types(&sub_entry), sup_overload.method_type)
                }));
            }
            all.take(
                methods.result(|| Rel::Entry(method_types(&sub_entry), method_types(&sup_entry))),
            );
        }
        Ok(all.result(|| Rel::shapes(sub, sup)))
    }

    fn fresh_vars(&mut self, params: &[crate::iface::TypeParam]) -> Vec<TypeId> {
        params
            .iter()
            .map(|p| {
                let name = self.factory.steep.fresh_name(p.name);
                let var = self.factory.steep.k.var;
                self.factory.steep.types.intern(var, name, &[])
            })
            .collect()
    }

    /// `Check#check_generic_method_type`.
    fn check_generic_method_type(
        &mut self,
        c: usize,
        name: &str,
        sub_id: TypeId,
        sup_id: TypeId,
    ) -> Res<R> {
        let relation = Rel::types(sub_id, sup_id);
        let sub = self.factory.steep.read_method_type(sub_id);
        let sup = self.factory.steep.read_method_type(sup_id);
        let names =
            |mt: &MethodType| -> Vec<Symbol> { mt.type_params.iter().map(|p| p.name).collect() };
        let constraints = self.constraints(c)?;
        match (sub.type_params.is_empty(), sup.type_params.is_empty()) {
            (true, true) => self.check_method_type(c, name, &sub, &sup),
            (false, true) => {
                let args = self.fresh_vars(&sub.type_params);
                let s = Substitution::build(&names(&sub), &args);
                let sub_ = self.factory.steep.instantiate(&sub, &s);
                for &arg in &args {
                    constraints
                        .borrow_mut()
                        .unknown(self.factory.steep.atom(arg));
                }
                let mut all = All::default();
                for (&arg, param) in args.iter().zip(&sub.type_params) {
                    if let Some(ub) = param.upper_bound {
                        if all.running() {
                            let r = self.check_type(c, arg, ub)?;
                            all.take(r);
                        }
                    }
                }
                let result = match self.match_method_type_fails(c, &sub_, &sup)? {
                    Some(failure) => failure,
                    None => self.check_method_type(c, name, &sub_, &sup)?,
                };
                all.take(result);
                if all.running() {
                    let variables: Vec<Symbol> =
                        args.iter().map(|&a| self.factory.steep.atom(a)).collect();
                    if !self.constraints_satisfiable(c, &variables)? {
                        let instantiated = self.method_types_relation(&sub_, &sup);
                        all.take(R::fail(instantiated, Why::UnsatisfiedConstraints));
                    }
                }
                Ok(R::expand(
                    relation,
                    all.result(|| self.method_types_relation(&sub_, &sup)),
                ))
            }
            (true, false) => {
                let args = self.fresh_vars(&sup.type_params);
                let s = Substitution::build(&names(&sup), &args);
                let sup_ = self.factory.steep.instantiate(&sup, &s);
                let mut all = All::default();
                match self.match_method_type_fails(c, &sub, &sup_)? {
                    Some(failure) => all.take(failure),
                    None => {
                        for &arg in &args {
                            constraints
                                .borrow_mut()
                                .unknown(self.factory.steep.atom(arg));
                        }
                        let ret = self.check_method_type(c, name, &sub, &sup_)?;
                        let mut constrained = false;
                        for &arg in &args {
                            let var = self.factory.steep.atom(arg);
                            if constraints
                                .borrow()
                                .has_constraint(var, &mut self.factory.steep)?
                            {
                                constrained = true;
                            }
                        }
                        all.take(if ret.success() && !constrained {
                            ret
                        } else {
                            let instantiated = self.method_types_relation(&sub, &sup_);
                            R::fail(instantiated, Why::PolyMethodSubtyping)
                        });
                    }
                }
                Ok(all.result(|| relation))
            }
            (false, false) if sub.type_params.len() == sup.type_params.len() => {
                let args = self.fresh_vars(&sub.type_params);
                for &arg in &args {
                    constraints
                        .borrow_mut()
                        .unknown(self.factory.steep.atom(arg));
                }
                let mut upper_bounds: Vec<(Symbol, Option<TypeId>)> = Vec::new();
                let mut relations = Vec::new();
                let mut all = All::default();
                for ((&arg, sub_param), sup_param) in
                    args.iter().zip(&sub.type_params).zip(&sup.type_params)
                {
                    let var = self.factory.steep.atom(arg);
                    match (sub_param.upper_bound, sup_param.upper_bound) {
                        (Some(sub_ub), Some(sup_ub)) => {
                            upper_bounds.push((var, Some(sub_ub)));
                            relations.push((sub_ub, sup_ub));
                        }
                        (Some(sub_ub), None) => upper_bounds.push((var, Some(sub_ub))),
                        (None, Some(_)) => {
                            let k = self.factory.steep.k.var;
                            let param = self.factory.steep.types.intern(k, sub_param.name, &[]);
                            all.take(R::fail(
                                Rel::Pair(Some(param), None),
                                Why::PolyMethodSubtyping,
                            ));
                        }
                        (None, None) => {}
                    }
                }
                let (sub_names, sup_names) = (names(&sub), names(&sup));
                self.push_variable_bounds(c, upper_bounds, |b| {
                    let s1 = Substitution::build(&sub_names, &args);
                    let s2 = Substitution::build(&sup_names, &args);
                    let sub_ = b.factory.steep.instantiate(&sub, &s1);
                    let sup_ = b.factory.steep.instantiate(&sup, &s2);
                    for (x, y) in relations {
                        if all.running() {
                            let r = b.check_type(c, x, y)?;
                            all.take(r);
                        }
                    }
                    if all.running() {
                        let r = b.check_method_type(c, name, &sub_, &sup_)?;
                        all.take(r);
                    }
                    Ok(all.result(|| relation))
                })
            }
            _ => Ok(R::fail(relation, Why::PolyMethodSubtyping)),
        }
    }

    /// A relation between two method types the check made.
    fn method_types_relation(&mut self, sub: &MethodType, sup: &MethodType) -> Rel {
        Rel::Pair(
            Some(self.factory.steep.write_method_type(sub)),
            Some(self.factory.steep.write_method_type(sup)),
        )
    }

    /// `Check#check_constraints`: whether the constraints solve on a fresh
    /// check.
    fn constraints_satisfiable(&mut self, c: usize, variables: &[Symbol]) -> Res<bool> {
        let self_type = self.check_self_type(c)?;
        let instance_type = self.check_instance_type(c);
        let class_type = self.check_class_type(c);
        let constraints = self.constraints(c)?;
        self.checks.push(CheckState::default());
        let checker = self.checks.len() - 1;
        let result = self.solve(
            checker,
            &constraints,
            variables,
            self_type,
            instance_type,
            class_type,
        );
        self.checks.pop();
        Ok(result?.is_ok())
    }

    /// `Constraints#solution`, for whether it is satisfiable: which type it
    /// picks for each variable is not asked here.
    #[allow(clippy::too_many_arguments)]
    fn solve(
        &mut self,
        checker: usize,
        constraints: &Rc<RefCell<Constraints>>,
        variables: &[Symbol],
        self_type: TypeId,
        instance_type: TypeId,
        class_type: TypeId,
    ) -> Res<Result<(), Unsatisfiable>> {
        let vars: Vec<Symbol> = constraints
            .borrow()
            .dictionary
            .iter()
            .map(|(v, _)| *v)
            .collect();
        for var in vars {
            if !variables.contains(&var) {
                continue;
            }
            if !constraints
                .borrow()
                .has_constraint(var, &mut self.factory.steep)?
            {
                continue;
            }
            let lower = constraints
                .borrow()
                .lower_bound(var, &mut self.factory.steep)?;
            let upper = constraints
                .borrow()
                .upper_bound(var, false, &mut self.factory.steep)?;
            let empty = Rc::new(RefCell::new(Constraints::default()));
            let result = self.check(
                checker,
                lower,
                upper,
                empty,
                self_type,
                instance_type,
                class_type,
            )?;
            if !result.success() {
                return Ok(Err(Unsatisfiable));
            }
        }
        Ok(Ok(()))
    }

    /// `Check#check_method_type`.
    pub(crate) fn check_method_type(
        &mut self,
        c: usize,
        name: &str,
        sub: &MethodType,
        sup: &MethodType,
    ) -> Res<R> {
        if !sub.type_params.is_empty() || !sup.type_params.is_empty() {
            return Err("Expected monomorphic method type".to_string());
        }
        let mut all = All::default();
        match expand_block_given(&sub.block, &sup.block) {
            BlockGiven::Neither => {
                let r = self.check_function(c, name, &sub.function, &sup.function)?;
                all.take(r);
            }
            BlockGiven::Both(pair) => {
                let r = self.check_function(c, name, &sub.function, &sup.function)?;
                all.take(r);
                if all.running() {
                    let relation = self.blocks_relation(&sub.block, &sup.block);
                    let r = self.check_block_pair(c, name, relation, &pair)?;
                    all.take(r);
                }
            }
            BlockGiven::Failure => {
                let relation = self.blocks_relation(&sub.block, &sup.block);
                all.take(R::fail(relation, Why::BlockMismatch));
            }
        }
        Ok(all.result(|| self.method_types_relation(sub, sup)))
    }

    fn blocks_relation(&mut self, sub: &Option<Block>, sup: &Option<Block>) -> Rel {
        Rel::Pair(
            sub.as_ref().map(|b| self.factory.steep.write_block(b)),
            sup.as_ref().map(|b| self.factory.steep.write_block(b)),
        )
    }

    fn check_function(&mut self, c: usize, name: &str, sub: &Function, sup: &Function) -> Res<R> {
        let mut all = All::default();
        if let (Some(sub_params), Some(sup_params)) = (&sub.params, &sup.params) {
            let r = self.check_method_params(c, name, sub_params, sup_params)?;
            all.take(r);
        }
        if all.running() {
            let r = self.check_type(c, sub.return_type, sup.return_type)?;
            all.take(r);
        }
        Ok(all.result(|| {
            Rel::Pair(
                Some(self.factory.steep.write_function(sub)),
                Some(self.factory.steep.write_function(sup)),
            )
        }))
    }

    fn check_self_type_binding(
        &mut self,
        c: usize,
        relation: Rel,
        sub_self: Option<TypeId>,
        super_self: Option<TypeId>,
    ) -> Res<Option<R>> {
        Ok(match (sub_self, super_self) {
            (None, None) => None,
            (Some(sub_self), Some(super_self)) => Some(self.check_type(c, super_self, sub_self)?),
            (Some(sub_self), None)
                if self.factory.steep.kind(sub_self) == self.factory.steep.k.top =>
            {
                None
            }
            _ => Some(R::fail(relation, Why::SelfBindingMismatch)),
        })
    }

    pub fn check_method_params(
        &mut self,
        c: usize,
        _name: &str,
        sub: &Params,
        sup: &Params,
    ) -> Res<R> {
        let Some(pairs) = match_params(sub, sup) else {
            return Ok(R::fail(
                self.params_relation(sub, sup),
                Why::ParameterMismatch,
            ));
        };
        let mut all = All::default();
        for (sub_type, super_type) in pairs {
            if !all.running() {
                break;
            }
            let r = self.check_type(c, super_type, sub_type)?;
            all.take(r);
        }
        Ok(all.result(|| self.params_relation(sub, sup)))
    }

    fn params_relation(&mut self, sub: &Params, sup: &Params) -> Rel {
        Rel::Pair(
            Some(self.factory.steep.write_params(sub)),
            Some(self.factory.steep.write_params(sup)),
        )
    }

    fn match_method_type_fails(
        &mut self,
        _c: usize,
        t1: &MethodType,
        t2: &MethodType,
    ) -> Res<Option<R>> {
        if let (Some(p1), Some(p2)) = (&t1.function.params, &t2.function.params) {
            if match_params(p1, p2).is_none() {
                let relation = self.params_relation(p1, p2);
                return Ok(Some(R::fail(relation, Why::ParameterMismatch)));
            }
        }
        match expand_block_given(&t1.block, &t2.block) {
            BlockGiven::Failure => {
                let relation = self.blocks_relation(&t1.block, &t2.block);
                return Ok(Some(R::fail(relation, Why::BlockMismatch)));
            }
            BlockGiven::Both(pair) => {
                let (b1, b2) = *pair;
                if let (Some(p1), Some(p2)) = (&b1.function.params, &b2.function.params) {
                    if match_params(p1, p2).is_none() {
                        let relation = self.params_relation(p1, p2);
                        return Ok(Some(R::fail(relation, Why::ParameterMismatch)));
                    }
                }
            }
            BlockGiven::Neither => {}
        }
        Ok(None)
    }
}

fn cache_value(result: R) -> R {
    result
}

enum BlockGiven {
    Neither,
    Both(Box<(Block, Block)>),
    Failure,
}

/// `Check#expand_block_given`.
fn expand_block_given(sub: &Option<Block>, sup: &Option<Block>) -> BlockGiven {
    match (sub, sup) {
        (None, None) => BlockGiven::Neither,
        (Some(sub_b), Some(sup_b)) if sub_b.optional == sup_b.optional => {
            BlockGiven::Both(Box::new((sub_b.clone(), sup_b.clone())))
        }
        (Some(sub_b), _) if sub_b.optional => BlockGiven::Neither,
        _ => BlockGiven::Failure,
    }
}

/// `Params#required` / `#optional` / `#rest`.
fn required(params: &Params) -> Vec<TypeId> {
    params
        .positionals
        .iter()
        .take_while(|(pos, _)| *pos == Pos::Required)
        .map(|&(_, t)| t)
        .collect()
}

fn optional(params: &Params) -> Vec<TypeId> {
    let mut out = Vec::new();
    for &(pos, t) in &params.positionals {
        match pos {
            Pos::Required => {}
            Pos::Optional => out.push(t),
            Pos::Rest => break,
        }
    }
    out
}

fn rest(params: &Params) -> Option<TypeId> {
    params
        .positionals
        .iter()
        .find(|(pos, _)| *pos == Pos::Rest)
        .map(|&(_, t)| t)
}

/// `Check#match_params`: the pairs of parameter types to compare, or `None`
/// for a `ParameterMismatchError`.
fn match_params(sub: &Params, sup: &Params) -> Option<Pairs> {
    let flat = |p: &Params| -> Vec<(Pos, TypeId)> {
        p.positionals
            .iter()
            .copied()
            .filter(|(pos, _)| *pos != Pos::Rest)
            .collect()
    };
    let (mut sub_flat, mut sup_flat) = (flat(sub), flat(sup));
    sub_flat.reverse();
    sup_flat.reverse();
    let mut pairs = Vec::new();
    let (sub_rest, sup_rest) = (rest(sub), rest(sup));
    if let Some(sup_rest) = sup_rest {
        let sub_rest = sub_rest?;
        while let Some((_, sub_type)) = sub_flat.pop() {
            match sup_flat.pop() {
                Some((_, sup_type)) => pairs.push((sub_type, sup_type)),
                None => pairs.push((sub_type, sup_rest)),
            }
        }
        pairs.push((sub_rest, sup_rest));
    } else if let Some(sub_rest) = sub_rest {
        while let Some((_, sub_type)) = sub_flat.pop() {
            match sup_flat.pop() {
                Some((_, sup_type)) => pairs.push((sub_type, sup_type)),
                None => break,
            }
        }
        while let Some((_, sup_type)) = sup_flat.pop() {
            pairs.push((sub_rest, sup_type));
        }
    } else if required(sub).len() + optional(sub).len() >= required(sup).len() + optional(sup).len()
    {
        while let Some((pos, sub_type)) = sub_flat.pop() {
            match sup_flat.pop() {
                Some((_, sup_type)) => pairs.push((sub_type, sup_type)),
                None => {
                    if pos == Pos::Required {
                        return None;
                    }
                    break;
                }
            }
        }
    } else {
        return None;
    }
    let flat_keywords = |p: &Params| -> Vec<(Symbol, TypeId)> {
        let mut out = p.keywords.requireds.clone();
        out.extend(p.keywords.optionals.iter().copied());
        out
    };
    let (sub_kws, sup_kws) = (flat_keywords(sub), flat_keywords(sup));
    for &(name, sup_type) in &sup_kws {
        match sub_kws.iter().find(|(n, _)| *n == name) {
            Some(&(_, sub_type)) => pairs.push((sub_type, sup_type)),
            None => pairs.push((sub.keywords.rest?, sup_type)),
        }
    }
    for (name, _) in &sub.keywords.requireds {
        if !sup.keywords.requireds.iter().any(|(n, _)| n == name) {
            return None;
        }
    }
    if let (Some(a), Some(b)) = (sub.keywords.rest, sup.keywords.rest) {
        pairs.push((a, b));
    }
    Some(pairs)
}

/// `Constraints#eliminate_variable`.
fn eliminate_variable(
    steep: &mut crate::types::Steep,
    vars: &[Symbol],
    ty: TypeId,
    to: TypeId,
) -> TypeId {
    let k = steep.k;
    let kind = steep.kind(ty);
    let any = steep.base(k.any);
    if kind == k.var {
        return if vars.contains(&steep.atom(ty)) {
            to
        } else {
            ty
        };
    }
    let kids = steep.kids(ty).to_vec();
    if kind == k.name_instance
        || kind == k.interface
        || kind == k.alias
        || kind == k.tuple
        || kind == k.finite_set
    {
        let args: Vec<TypeId> = kids
            .iter()
            .map(|&t| eliminate_variable(steep, vars, t, any))
            .collect();
        let atom = steep.atom(ty);
        return steep.types.intern(kind, atom, &args);
    }
    if kind == k.union || kind == k.intersection {
        let members: Vec<TypeId> = kids
            .iter()
            .map(|&t| eliminate_variable(steep, vars, t, any))
            .collect();
        return if kind == k.union {
            steep.union(&members)
        } else {
            steep.intersection(&members)
        };
    }
    if kind == k.record || kind == k.proc || kind == k.closed_proc {
        return map_component_types(steep, ty, &mut |steep, t| {
            eliminate_variable(steep, vars, t, any)
        });
    }
    ty
}

/// `map_type` of a record or a proc: `f` applied to each type its fields,
/// parameters, block and return hold, through the nodes that only group them.
fn map_component_types(
    steep: &mut crate::types::Steep,
    ty: TypeId,
    f: &mut dyn FnMut(&mut crate::types::Steep, TypeId) -> TypeId,
) -> TypeId {
    let k = steep.k;
    let grouping = [
        k.field,
        k.optional_field,
        k.function,
        k.params,
        k.keywords,
        k.key,
        k.optional_key,
        k.block,
    ];
    let kind = steep.kind(ty);
    let atom = steep.atom(ty);
    let kids = steep.kids(ty).to_vec();
    let mapped: Vec<TypeId> = kids
        .into_iter()
        .map(|kid| {
            if grouping.contains(&steep.kind(kid)) {
                map_component_types(steep, kid, f)
            } else {
                f(steep, kid)
            }
        })
        .collect();
    steep.types.intern(kind, atom, &mapped)
}

/// `Subtyping::VariableVariance`.
#[derive(Default, Debug)]
pub struct Variance {
    pub covariants: Vec<Symbol>,
    pub contravariants: Vec<Symbol>,
}

impl Variance {
    pub fn covariant(&self, var: Symbol) -> bool {
        self.covariants.contains(&var) && !self.contravariants.contains(&var)
    }

    pub fn contravariant(&self, var: Symbol) -> bool {
        self.contravariants.contains(&var) && !self.covariants.contains(&var)
    }

    /// `VariableVariance.from_type`.
    pub fn from_type(steep: &crate::types::Steep, ty: TypeId) -> Variance {
        let mut v = Variance::default();
        v.add_type(steep, ty, Kind::Co, false);
        v
    }

    /// `VariableVariance.from_method_type`.
    pub fn from_method_type(
        steep: &crate::types::Steep,
        method_type: &crate::iface::MethodType,
    ) -> Variance {
        let mut v = Variance::default();
        if let Some(params) = &method_type.function.params {
            for t in params_types(params) {
                v.add_type(steep, t, Kind::Co, false);
            }
        }
        v.add_type(steep, method_type.function.return_type, Kind::Co, false);
        if let Some(block) = &method_type.block {
            if let Some(params) = &block.function.params {
                for t in params_types(params) {
                    v.add_type(steep, t, Kind::Contra, false);
                }
            }
            v.add_type(steep, block.function.return_type, Kind::Contra, false);
        }
        v
    }

    fn push(&mut self, var: Symbol, kind: Kind, flipped: bool) {
        let (co, contra) = if flipped {
            (&mut self.contravariants, &mut self.covariants)
        } else {
            (&mut self.covariants, &mut self.contravariants)
        };
        match kind {
            Kind::Co => co.push(var),
            Kind::Contra => contra.push(var),
            Kind::In => {
                co.push(var);
                contra.push(var);
            }
        }
    }

    /// `add_type`, where `flipped` swaps the two sets as Ruby swaps the
    /// `covariants:`/`contravariants:` arguments.
    fn add_type(&mut self, steep: &crate::types::Steep, ty: TypeId, kind: Kind, flipped: bool) {
        let k = steep.k;
        let tk = steep.kind(ty);
        if tk == k.var {
            self.push(steep.atom(ty), kind, flipped);
        } else if tk == k.proc || tk == k.closed_proc {
            let proc = steep.read_proc(ty);
            if let Some(params) = &proc.function.params {
                for t in params_types(params) {
                    self.add_type(steep, t, kind, !flipped);
                }
            }
            self.add_type(steep, proc.function.return_type, kind, flipped);
            if let Some(block) = &proc.block {
                if let Some(params) = &block.function.params {
                    for t in params_types(params) {
                        self.add_type(steep, t, kind, flipped);
                    }
                }
                self.add_type(steep, proc.function.return_type, kind, !flipped);
            }
        } else if tk == k.union || tk == k.intersection || tk == k.tuple || tk == k.finite_set {
            for &kid in steep.kids(ty) {
                self.add_type(steep, kid, kind, flipped);
            }
        } else if tk == k.interface || tk == k.name_instance || tk == k.alias {
            for &kid in steep.kids(ty) {
                self.add_type(steep, kid, Kind::In, flipped);
            }
        }
    }
}

#[derive(Clone, Copy)]
enum Kind {
    Co,
    Contra,
    In,
}

/// `Params#each_type`: positionals, then required and optional keywords,
/// then the keyword rest.
fn params_types(params: &crate::iface::Params) -> Vec<TypeId> {
    let mut out: Vec<TypeId> = params.positionals.iter().map(|&(_, t)| t).collect();
    out.extend(params.keywords.requireds.iter().map(|&(_, t)| t));
    out.extend(params.keywords.optionals.iter().map(|&(_, t)| t));
    out.extend(params.keywords.rest);
    out
}

/// `Constraints::UnsatisfiableConstraint`.
pub struct UnsatisfiableConstraint {
    pub var: Symbol,
    /// The relation that failed: the variable's lower bound, then its upper.
    pub sub_type: TypeId,
    pub super_type: TypeId,
    pub result: R,
}

impl<'a> Builder<'a> {
    /// `Constraints#solution`.
    #[allow(clippy::too_many_arguments)]
    pub fn solution(
        &mut self,
        constraints: &Rc<RefCell<Constraints>>,
        variables: &[Symbol],
        variance: &Variance,
        self_type: TypeId,
        instance_type: TypeId,
        class_type: TypeId,
    ) -> Res<Result<Substitution, UnsatisfiableConstraint>> {
        let mut vars = Vec::new();
        let mut types = Vec::new();
        let unknowns: Vec<Symbol> = constraints
            .borrow()
            .dictionary
            .iter()
            .map(|(v, _)| *v)
            .collect();
        for var in unknowns {
            if !variables.contains(&var) {
                continue;
            }
            let has = constraints
                .borrow()
                .has_constraint(var, &mut self.factory.steep)?;
            if !has {
                vars.push(var);
                types.push(self.factory.steep.base(self.factory.steep.k.any));
                continue;
            }
            let (lower, upper) = {
                let cs = constraints.borrow();
                (
                    cs.lower_bound(var, &mut self.factory.steep)?,
                    cs.upper_bound(var, false, &mut self.factory.steep)?,
                )
            };
            let empty = Rc::new(RefCell::new(Constraints::default()));
            let result =
                self.check(0, lower, upper, empty, self_type, instance_type, class_type)?;
            if !result.success() {
                return Ok(Err(UnsatisfiableConstraint {
                    var,
                    sub_type: lower,
                    super_type: upper,
                    result,
                }));
            }
            vars.push(var);
            let (upper, lower) = {
                let cs = constraints.borrow();
                (
                    cs.upper_bound(var, true, &mut self.factory.steep)?,
                    cs.lower_bound(var, &mut self.factory.steep)?,
                )
            };
            let ty = if variance.contravariant(var) {
                upper
            } else if variance.covariant(var) {
                lower
            } else {
                let join =
                    |levels: Vec<i64>| levels.iter().map(|l| l.to_string()).collect::<String>();
                let steep = &self.factory.steep;
                if join(steep.level(lower)) > join(steep.level(upper)) {
                    upper
                } else {
                    lower
                }
            };
            types.push(ty);
        }
        Ok(Ok(Substitution::build(&vars, &types)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::factory::Factory;
    use steep_rbs::definition::{Builder as DefinitionBuilder, Entries};
    use steep_rbs::{ast, env::Environment};
    use steep_types::Types;

    const CORE: &str = "class BasicObject\nend\nclass Object < BasicObject\n  include Kernel\nend\nmodule Kernel : BasicObject\n  def to_s: () -> String\nend\nclass Module\nend\nclass Class < Module\nend\nclass String\n  def size: () -> Integer\nend\nclass Integer\n  def +: (Integer) -> Integer\nend\nclass NilClass\nend\nclass Array[unchecked out E]\n  def first: () -> E?\nend\ninterface _Sized\n  def size: () -> Integer\nend\n";

    fn entries(types: &mut Types) -> Entries {
        let signature = ast::read(CORE, types).expect("parse");
        let mut environment = Environment::new();
        environment.insert(&signature);
        let resolved = environment.resolve(&signature, types).expect("resolve");
        Entries::build(&[resolved], types)
    }

    fn named(builder: &mut Builder<'_>, name: &str, args: &[TypeId]) -> TypeId {
        let k = builder.factory.steep.k;
        let kind = if name.contains("::_") {
            k.interface
        } else {
            k.name_instance
        };
        builder.factory.steep.intern(kind, name, args)
    }

    #[test]
    fn nominal_covariant_union_and_structural_relations() {
        let mut types = Types::new();
        let env = entries(&mut types);
        let mut builder = Builder::new(Factory::new(DefinitionBuilder::new(&env, types)), false);
        let integer = named(&mut builder, "::Integer", &[]);
        let string = named(&mut builder, "::String", &[]);
        let object = named(&mut builder, "::Object", &[]);
        let sized = named(&mut builder, "::_Sized", &[]);
        let integers = named(&mut builder, "::Array", &[integer]);
        let objects = named(&mut builder, "::Array", &[object]);
        let nil = builder.factory.steep.base(builder.factory.steep.k.nil);
        let optional = builder.factory.steep.union(&[integer, nil]);

        assert!(builder.subtype(0, integer, object).unwrap());
        assert!(!builder.subtype(0, object, integer).unwrap());
        assert!(builder.subtype(0, integers, objects).unwrap());
        assert!(!builder.subtype(0, objects, integers).unwrap());
        assert!(builder.subtype(0, integer, optional).unwrap());
        assert!(!builder.subtype(0, optional, integer).unwrap());
        assert!(builder.subtype(0, string, sized).unwrap());
        assert!(!builder.subtype(0, integer, sized).unwrap());
    }

    #[test]
    fn a_union_shape_keeps_the_methods_every_member_has() {
        let mut types = Types::new();
        let env = entries(&mut types);
        let mut builder = Builder::new(Factory::new(DefinitionBuilder::new(&env, types)), false);
        let integer = named(&mut builder, "::Integer", &[]);
        let string = named(&mut builder, "::String", &[]);
        let union = builder.factory.steep.union(&[integer, string]);

        let shape = builder.shape(union, &Config::default()).unwrap().unwrap();
        let names = builder.method_names(&shape.methods).unwrap();

        assert!(names.iter().any(|name| &**name == "to_s"));
        assert!(!names.iter().any(|name| &**name == "size" || &**name == "+"));
    }
}

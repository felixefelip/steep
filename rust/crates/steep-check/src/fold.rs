//! Reading a shape's methods, and the shapes of unions and intersections:
//! `Builder#union_shape`, `#intersection_shape`, `MethodType.union` and
//! `MethodType.intersection`.

use std::cell::RefCell;
use std::rc::Rc;

use steep_rbs::definition::{Name, Res};
use steep_types::TypeId;

use crate::builder::Builder;
use crate::iface::{MethodType, TypeParam};
use crate::shape::{Entry, MethodDef, Methods, Overload, Overloads, Shape, Slot, Source};
use crate::subtyping::Constraints;
use crate::types::Substitution;

/// Which of `MethodType.union` and `.intersection` a fold runs.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Combine {
    Union,
    Intersection,
}

impl<'a> Builder<'a> {
    /// `Shape#subst(s, type:)`.
    pub fn shape_subst(&mut self, shape: &Shape, s: Substitution, ty: Option<TypeId>) -> Shape {
        let ty = ty.unwrap_or_else(|| self.factory.steep.apply(shape.ty, &s));
        Shape {
            ty,
            private: shape.private,
            methods: shape.methods.push_substitution(s),
        }
    }

    fn methods_subst(&mut self, methods: &Methods) -> Substitution {
        if let Some(merged) = methods.merged.get() {
            return merged.clone();
        }
        let steep = &mut self.factory.steep;
        let mut merged = Substitution::empty(steep);
        for s in methods.substs.iter() {
            merged = merged
                .merge(s, true, steep)
                .expect("an overwriting merge does not fail");
        }
        let _ = methods.merged.set(merged.clone());
        merged
    }

    /// `Shape::Entry#force`: the overloads, computed once.
    pub fn force(&mut self, slot: &Rc<Slot>) -> Res<Option<Overloads>> {
        if let Some(forced) = slot.forced.get() {
            return Ok(forced.clone());
        }
        let overloads = match &slot.source {
            Source::Direct(overloads) => Some(overloads.clone()),
            Source::Merged(other, name) => self.entry(other, name)?.map(|e| e.overloads),
            Source::Union(overloadss) => self.fold_union(overloadss)?,
            Source::Intersection(old, new) => {
                let old = self.force(old)?.ok_or("no overloads")?;
                let new = self.force(new)?.ok_or("no overloads")?;
                Some(self.intersection_overloads(&old, &new)?)
            }
        };
        let _ = slot.forced.set(overloads.clone());
        Ok(overloads)
    }

    /// `Methods#key?`.
    pub fn has_method(&mut self, methods: &Methods, name: &str) -> Res<bool> {
        match methods.slot(name).cloned() {
            Some(slot) => Ok(self.force(&slot)?.is_some()),
            None => Ok(false),
        }
    }

    /// `Methods#each_name`.
    pub fn method_names(&mut self, methods: &Methods) -> Res<Vec<Name>> {
        let mut names = Vec::new();
        for name in methods.names().to_vec() {
            if self.has_method(methods, &name)? {
                names.push(name);
            }
        }
        Ok(names)
    }

    /// `Methods#[]`.
    pub fn entry(&mut self, methods: &Methods, name: &str) -> Res<Option<Entry>> {
        let Some(slot) = methods.slot(name).cloned() else {
            return Ok(None);
        };
        let Some(overloads) = self.force(&slot)? else {
            return Ok(None);
        };
        let s = self.methods_subst(methods);
        let overloads: Vec<Overload> = overloads
            .iter()
            .map(|overload| Overload {
                method_type: self.factory.steep.apply(overload.method_type, &s),
                defs: overload.defs.clone(),
            })
            .collect();
        Ok(Some(Entry {
            private: slot.private,
            overloads: overloads.into(),
        }))
    }

    /// `Methods#merge!(other)` without a block.
    pub fn merge_methods(&mut self, into: &mut Methods, other: &Methods) -> Res<()> {
        for name in other.names().to_vec() {
            if !self.has_method(other, &name)? {
                continue;
            }
            let private = other.slot(&name).expect("slot").private;
            into.put(
                name.clone(),
                Slot::new(private, Source::Merged(other.clone(), name)),
            );
        }
        Ok(())
    }

    /// `Builder#union_shape`.
    pub fn union_shape(&mut self, ty: TypeId, shapes: &[Shape]) -> Res<Shape> {
        let (first, rest) = shapes.split_first().ok_or("union of no shapes")?;
        let mut common = self.method_names(&first.methods)?;
        for shape in rest {
            let names = self.method_names(&shape.methods)?;
            common.retain(|name| names.contains(name));
        }
        let mut shape = Shape::new(ty, true);
        for name in common {
            let mut overloadss = Vec::new();
            let mut private = false;
            for member in shapes {
                let entry = self.entry(&member.methods, &name)?.ok_or("no entry")?;
                overloadss.push(entry.overloads);
                private = private || entry.private;
            }
            shape
                .methods
                .put(name, Slot::new(private, Source::Union(overloadss)));
        }
        Ok(shape)
    }

    fn same_method_types(&mut self, a: &[Overload], b: &[Overload]) -> bool {
        a.len() == b.len()
            && a.iter()
                .zip(b)
                .all(|(x, y)| self.factory.steep.same(x.method_type, y.method_type))
    }

    /// The call shape `[type_params, params, block]` an overload set is keyed by.
    fn call_shape(&mut self, method_type: TypeId) -> TypeId {
        let steep = &mut self.factory.steep;
        let mut read = steep.read_method_type(method_type);
        read.function.return_type = steep.base(steep.k.bot);
        let keyed = steep.write_method_type(&read);
        steep.equality_key(keyed)
    }

    /// The overloads of each member of a union, folded pairwise.
    fn fold_union(&mut self, overloadss: &[Overloads]) -> Res<Option<Overloads>> {
        let mut iter = overloadss.iter();
        let mut acc: Overloads = iter.next().ok_or("no members")?.clone();
        for next in iter {
            if self.same_method_types(&acc, next) {
                let defs1: Vec<MethodDef> =
                    acc.iter().flat_map(|o| o.defs.iter().cloned()).collect();
                let defs2: Vec<MethodDef> =
                    next.iter().flat_map(|o| o.defs.iter().cloned()).collect();
                if defs1 == defs2 {
                    continue;
                }
            }
            let mut keys: Vec<TypeId> = Vec::new();
            let mut defss: Vec<(TypeId, Vec<MethodDef>)> = Vec::new();
            for overload1 in acc.iter() {
                for overload2 in next.iter() {
                    let method_type = if self
                        .factory
                        .steep
                        .same(overload1.method_type, overload2.method_type)
                    {
                        overload1.method_type
                    } else {
                        match self.combine(
                            Combine::Union,
                            overload1.method_type,
                            overload2.method_type,
                        )? {
                            Some(t) => t,
                            None => continue,
                        }
                    };
                    let key = self.call_shape(method_type);
                    let index = match keys.iter().position(|&k| k == key) {
                        Some(index) => index,
                        None => {
                            keys.push(key);
                            defss.push((method_type, Vec::new()));
                            keys.len() - 1
                        }
                    };
                    defss[index].1.extend(overload1.defs.iter().cloned());
                    defss[index].1.extend(overload2.defs.iter().cloned());
                }
            }
            if defss.is_empty() {
                return Ok(None);
            }
            acc = defss
                .into_iter()
                .map(|(method_type, defs)| Overload::new(method_type, defs))
                .collect::<Vec<_>>()
                .into();
        }
        Ok(Some(acc))
    }

    /// `Builder#intersection_overloads`.
    fn intersection_overloads(
        &mut self,
        overloads1: &[Overload],
        overloads2: &[Overload],
    ) -> Res<Overloads> {
        let mut keys: Vec<TypeId> = Vec::new();
        let mut merged: Vec<Overload> = Vec::new();
        for overload in overloads1.iter().chain(overloads2) {
            let key = self.call_shape(overload.method_type);
            match keys.iter().position(|&k| k == key) {
                Some(index) => {
                    let existing = merged[index].clone();
                    if let Some(intersected) = self.combine(
                        Combine::Intersection,
                        existing.method_type,
                        overload.method_type,
                    )? {
                        let mut defs: Vec<MethodDef> = existing.defs.to_vec();
                        defs.extend(overload.defs.iter().cloned());
                        merged[index] = Overload::new(intersected, defs);
                    }
                }
                None => {
                    keys.push(key);
                    merged.push(overload.clone());
                }
            }
        }
        Ok(merged.into())
    }

    /// `Builder#intersection_shape`.
    pub fn intersection_shape(&mut self, ty: TypeId, shapes: &[Shape]) -> Res<Shape> {
        let mut shape = Shape::new(ty, true);
        for member in shapes {
            for name in member.methods.names().to_vec() {
                if !self.has_method(&member.methods, &name)? {
                    continue;
                }
                let private = member.methods.slot(&name).expect("slot").private;
                let entry = Slot::new(
                    private,
                    Source::Merged(member.methods.clone(), name.clone()),
                );
                let slot = match shape.methods.slot(&name).cloned() {
                    Some(old) if !old.private && private => old,
                    Some(old) if old.private && !private => entry,
                    Some(old) => Slot::new(old.private, Source::Intersection(old, entry)),
                    None => entry,
                };
                shape.methods.put(name, slot);
            }
        }
        Ok(shape)
    }

    /// `MethodType.union` / `.intersection`: `try_type_params` over `|` / `&`,
    /// each result's return type simplified.
    fn combine(&mut self, combine: Combine, type1: TypeId, type2: TypeId) -> Res<Option<TypeId>> {
        let t1 = self.factory.steep.read_method_type(type1);
        let t2 = self.factory.steep.read_method_type(type2);
        if self.equals_modulo_type_params(&t1, &t2) {
            return Ok(Some(type1));
        }
        let strip = |mt: &MethodType| MethodType {
            type_params: Vec::new(),
            ..mt.clone()
        };
        let result = match (t1.type_params.is_empty(), t2.type_params.is_empty()) {
            (true, true) => self.generate(combine, &t1, &t2)?,
            (true, false) => self.generate(combine, &t1, &strip(&t2))?.map(|mut mt| {
                mt.type_params = t2.type_params.clone();
                mt
            }),
            (false, true) => self.generate(combine, &strip(&t1), &t2)?.map(|mut mt| {
                mt.type_params = t1.type_params.clone();
                mt
            }),
            (false, false) if t1.type_params.len() == t2.type_params.len() => {
                self.generic_combine(combine, &t1, &t2)?
            }
            _ => None,
        };
        Ok(result.map(|mt| self.factory.steep.write_method_type(&mt)))
    }

    fn generate(
        &mut self,
        combine: Combine,
        t1: &MethodType,
        t2: &MethodType,
    ) -> Res<Option<MethodType>> {
        let combined = match combine {
            Combine::Union => self.factory.steep.method_type_union(t1, t2),
            Combine::Intersection => self.factory.steep.method_type_intersection(t1, t2),
        };
        let Some(mut combined) = combined else {
            return Ok(None);
        };
        let simplified = self.simplify(0, combined.function.return_type)?;
        if !self
            .factory
            .steep
            .same(simplified, combined.function.return_type)
        {
            combined.function.return_type = simplified;
        }
        Ok(Some(combined))
    }

    fn generic_combine(
        &mut self,
        combine: Combine,
        t1: &MethodType,
        t2: &MethodType,
    ) -> Res<Option<MethodType>> {
        let (params1, s1) = self.factory.steep.rename(&t1.type_params);
        let (params2, s2) = self.factory.steep.rename(&t2.type_params);
        let type1_ = self.factory.steep.instantiate(t1, &s1);
        let type2_ = self.factory.steep.instantiate(t2, &s2);
        let Some(mt) = self.generate(combine, &type1_, &type2_)? else {
            return Ok(None);
        };
        let bounds: Vec<_> = params1
            .iter()
            .chain(&params2)
            .map(|p| (p.name, p.upper_bound))
            .collect();
        let names1: Vec<_> = t1.type_params.iter().map(|p| p.name).collect();
        let names2: Vec<_> = t2.type_params.iter().map(|p| p.name).collect();
        let variables: Vec<_> = names1.iter().chain(&names2).copied().collect();
        let constraints = Rc::new(RefCell::new(Constraints::new(&variables)));
        let any = self.factory.steep.base(self.factory.steep.k.any);
        let strip = |mt: &MethodType| MethodType {
            type_params: Vec::new(),
            ..mt.clone()
        };
        self.push_variable_bounds(0, bounds, |b| {
            b.with_context(0, any, any, any, constraints.clone(), |b| {
                let (side1, side2) = (strip(t1), strip(t2));
                let (r1, r2) = match combine {
                    Combine::Union => (
                        b.check_method_type(0, "__method_on_type1", &side1, &mt)?,
                        b.check_method_type(0, "__method_on_type2", &side2, &mt)?,
                    ),
                    Combine::Intersection => (
                        b.check_method_type(0, "__method_on_type1", &mt, &side1)?,
                        b.check_method_type(0, "__method_on_type2", &mt, &side2)?,
                    ),
                };
                if !(r1.success() && r2.success()) {
                    return Ok(None);
                }
                for (&a, &bn) in names1.iter().zip(&names2) {
                    let cs = constraints.borrow();
                    let steep = &mut b.factory.steep;
                    let (ua, ub) = (
                        cs.upper_bound(a, false, steep)?,
                        cs.upper_bound(bn, false, steep)?,
                    );
                    let (la, lb) = (cs.lower_bound(a, steep)?, cs.lower_bound(bn, steep)?);
                    if !(steep.same(ua, ub) && steep.same(la, lb)) {
                        return Ok(None);
                    }
                }
                let (params2_, s2_) = b.factory.steep.rename_to(&t2.type_params, &names2, &names1);
                let type2_renamed = b.factory.steep.instantiate(t2, &s2_);
                let Some(mut mt_) = b.generate(combine, &strip(t1), &type2_renamed)? else {
                    return Ok(None);
                };
                mt_.type_params = t1
                    .type_params
                    .iter()
                    .enumerate()
                    .map(|(index, param1)| {
                        let param2: &TypeParam = &params2_[index];
                        match (param1.upper_bound, param2.upper_bound) {
                            (Some(u1), Some(u2)) => TypeParam {
                                upper_bound: Some(b.factory.steep.union(&[u1, u2])),
                                ..param1.clone()
                            },
                            (None, Some(u2)) => TypeParam {
                                upper_bound: Some(u2),
                                ..param1.clone()
                            },
                            _ => param1.clone(),
                        }
                    })
                    .collect();
                Ok(Some(mt_))
            })
        })
    }

    /// `MethodType#equals_modulo_type_params?`.
    fn equals_modulo_type_params(&mut self, a: &MethodType, b: &MethodType) -> bool {
        let steep = &mut self.factory.steep;
        if a.type_params.is_empty() && b.type_params.is_empty() {
            let (x, y) = (steep.write_method_type(a), steep.write_method_type(b));
            return steep.same(x, y);
        }
        if a.type_params.len() != b.type_params.len() {
            return false;
        }
        let names: Vec<_> = a.type_params.iter().map(|p| p.name).collect();
        let a_names: Vec<_> = names.clone();
        let b_names: Vec<_> = b.type_params.iter().map(|p| p.name).collect();
        let (a_params, a_s) = steep.rename_to(&a.type_params, &a_names, &names);
        let (b_params, b_s) = steep.rename_to(&b.type_params, &b_names, &names);
        let params_equal = a_params.len() == b_params.len()
            && a_params.iter().zip(&b_params).all(|(x, y)| {
                let (x, y) = (steep.write_type_param(x), steep.write_type_param(y));
                steep.same(x, y)
            });
        if !params_equal {
            return false;
        }
        let (ia, ib) = (steep.instantiate(a, &a_s), steep.instantiate(b, &b_s));
        let (x, y) = (steep.write_method_type(&ia), steep.write_method_type(&ib));
        steep.same(x, y)
    }
}

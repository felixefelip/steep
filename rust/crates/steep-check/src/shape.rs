//! `Steep::Interface::Shape`: the methods a type has, each resolved under
//! the substitutions pushed onto the shape since its methods were collected.

use std::cell::OnceCell;
use std::collections::HashMap;
use std::rc::Rc;

use steep_rbs::definition::Name;
use steep_types::TypeId;

use crate::types::{Steep, Substitution};

/// Where an overload's type is declared and implemented.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct MethodDef {
    pub defined_in: Name,
    pub implemented_in: Option<Name>,
}

#[derive(Clone, Debug)]
pub struct Overload {
    pub method_type: TypeId,
    pub defs: Rc<[MethodDef]>,
}

#[derive(Clone, Debug)]
pub struct Entry {
    pub private: bool,
    pub overloads: Rc<[Overload]>,
}

#[derive(Clone)]
enum Source {
    Direct(Rc<[Overload]>),
    /// `Methods#merge!`: the entry another set of methods resolves by this name.
    Merged(Rc<Methods>),
}

#[derive(Clone)]
struct Slot {
    private: bool,
    source: Source,
}

/// `Shape::Methods`.
#[derive(Clone, Default)]
pub struct Methods {
    names: Rc<Vec<Name>>,
    slots: Rc<HashMap<Name, Slot>>,
    substs: Rc<Vec<Substitution>>,
    merged: OnceCell<Substitution>,
}

impl Methods {
    pub fn names(&self) -> &[Name] {
        &self.names
    }

    pub fn contains(&self, name: &str) -> bool {
        self.slots.contains_key(name)
    }

    /// `methods[name] = entry`: a name already there keeps its place.
    pub fn set(&mut self, name: Name, entry: Entry) {
        self.put(
            name,
            Slot {
                private: entry.private,
                source: Source::Direct(entry.overloads),
            },
        );
    }

    fn put(&mut self, name: Name, slot: Slot) {
        if !self.slots.contains_key(&name) {
            Rc::make_mut(&mut self.names).push(name.clone());
        }
        Rc::make_mut(&mut self.slots).insert(name, slot);
        self.merged = OnceCell::new();
    }

    /// `merge!(other)` without a block: every method of `other`, resolved
    /// under `other`'s substitutions when it is read.
    pub fn merge(&mut self, other: &Methods) {
        let other = Rc::new(other.clone());
        for name in other.names.iter() {
            let private = other.slots[name].private;
            self.put(
                name.clone(),
                Slot {
                    private,
                    source: Source::Merged(other.clone()),
                },
            );
        }
    }

    pub fn push_substitution(&self, s: Substitution) -> Methods {
        let mut substs = (*self.substs).clone();
        substs.push(s);
        Methods {
            names: self.names.clone(),
            slots: self.slots.clone(),
            substs: Rc::new(substs),
            merged: OnceCell::new(),
        }
    }

    /// `Methods#subst`: every pushed substitution merged into the empty one.
    fn subst(&self, steep: &mut Steep) -> Substitution {
        if let Some(merged) = self.merged.get() {
            return merged.clone();
        }
        let mut merged = Substitution::empty(steep);
        for s in self.substs.iter() {
            merged = merged
                .merge(s, true, steep)
                .expect("an overwriting merge does not fail");
        }
        let _ = self.merged.set(merged.clone());
        merged
    }

    /// `methods[name]`.
    pub fn get(&self, name: &str, steep: &mut Steep) -> Option<Entry> {
        let slot = self.slots.get(name)?;
        let overloads = match &slot.source {
            Source::Direct(overloads) => overloads.clone(),
            Source::Merged(other) => other.get(name, steep)?.overloads,
        };
        let s = self.subst(steep);
        let overloads: Vec<Overload> = overloads
            .iter()
            .map(|overload| Overload {
                method_type: steep.apply(overload.method_type, &s),
                defs: overload.defs.clone(),
            })
            .collect();
        Some(Entry {
            private: slot.private,
            overloads: overloads.into(),
        })
    }
}

/// `Interface::Shape`.
#[derive(Clone)]
pub struct Shape {
    pub ty: TypeId,
    pub private: bool,
    pub methods: Methods,
}

impl Shape {
    pub fn new(ty: TypeId, private: bool) -> Shape {
        Shape {
            ty,
            private,
            methods: Methods::default(),
        }
    }

    /// `Shape#subst(s, type:)`: the shape's own type substituted too, unless
    /// `ty` names the one it becomes.
    pub fn subst(&self, s: Substitution, ty: Option<TypeId>, steep: &mut Steep) -> Shape {
        let ty = ty.unwrap_or_else(|| steep.apply(self.ty, &s));
        Shape {
            ty,
            private: self.private,
            methods: self.methods.push_substitution(s),
        }
    }

    pub fn update(&self, ty: TypeId) -> Shape {
        Shape {
            ty,
            private: self.private,
            methods: self.methods.clone(),
        }
    }
}

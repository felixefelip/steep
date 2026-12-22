//! `Steep::Interface::Shape`: the methods a type has, each resolved under
//! the substitutions pushed onto the shape since its methods were collected.
//! An entry is either written out or computed on its first read (an entry
//! `merge!` copies, or one a union or an intersection folds), and keeps what
//! it computed, as `Shape::Entry#force` does. Reading entries goes through
//! `Builder`, which folds them.

use std::cell::OnceCell;
use std::rc::Rc;
use steep_types::collections::HashMap;

use steep_rbs::definition::Name;
use steep_types::TypeId;

use crate::types::Substitution;

/// A `RBS::Definition::Method::TypeDef` an overload comes from: where it is
/// declared and implemented, its RBS method type, its member, and which
/// `RBS::MethodType` object its type is (`TypeDef#identity`). Two are `==` by
/// value; `MethodOverload` drops a def only where its type is the same
/// object too, as `uniq!` does in Ruby, where `RBS::MethodType` has no
/// `hash` of its own.
#[derive(Clone, Debug)]
pub struct MethodDef {
    pub defined_in: Name,
    pub implemented_in: Option<Name>,
    pub rbs_type: TypeId,
    pub member: usize,
    pub origin: u64,
    /// The member's own name (`initialize` for `new`), and whether it is
    /// declared on the singleton: what `MethodDecl#method_name` reads.
    pub member_name: Option<Name>,
    pub singleton_member: bool,
    /// `each_annotation`: the member's, then the overload's.
    pub annotations: Rc<[Name]>,
    /// `TypeDef::attr_ivar`.
    pub attr_ivar: Option<Option<Name>>,
    /// `defn.type.location`'s buffer and position.
    pub location: Option<(Name, (u32, u32))>,
}

impl PartialEq for MethodDef {
    fn eq(&self, other: &MethodDef) -> bool {
        self.defined_in == other.defined_in
            && self.implemented_in == other.implemented_in
            && self.rbs_type == other.rbs_type
            && self.member == other.member
    }
}

#[derive(Clone, Debug)]
pub struct Overload {
    pub method_type: TypeId,
    pub defs: Rc<[MethodDef]>,
}

impl Overload {
    /// `MethodOverload.new(type, defs)`: defs in the order their types are
    /// written, without repeats.
    pub fn new(method_type: TypeId, mut defs: Vec<MethodDef>) -> Overload {
        if defs.len() > 1 {
            defs.sort_by(|a, b| {
                let key = |def: &MethodDef| match &def.location {
                    Some((buffer, start)) => (buffer.to_string(), Some(*start)),
                    None => (String::new(), None),
                };
                key(a).cmp(&key(b))
            });
        }
        let mut unique: Vec<MethodDef> = Vec::new();
        for def in defs {
            if !unique
                .iter()
                .any(|kept| kept.origin == def.origin && *kept == def)
            {
                unique.push(def);
            }
        }
        Overload {
            method_type,
            defs: unique.into(),
        }
    }
}

pub type Overloads = Rc<[Overload]>;

#[derive(Clone, Debug)]
pub struct Entry {
    pub private: bool,
    pub overloads: Overloads,
}

pub enum Source {
    Direct(Overloads),
    /// `Methods#merge!`: the entry another set of methods resolves by this name.
    Merged(Methods, Name),
    /// `Builder#union_shape`: each member's overloads, folded pairwise.
    Union(Vec<Overloads>),
    /// `Builder#intersection_shape`: two entries' overloads, merged.
    Intersection(Rc<Slot>, Rc<Slot>),
}

pub struct Slot {
    pub private: bool,
    pub source: Source,
    pub forced: OnceCell<Option<Overloads>>,
}

impl Slot {
    pub fn new(private: bool, source: Source) -> Rc<Slot> {
        Rc::new(Slot {
            private,
            source,
            forced: OnceCell::new(),
        })
    }
}

/// `Shape::Methods`.
#[derive(Clone, Default)]
pub struct Methods {
    pub names: Rc<Vec<Name>>,
    pub slots: Rc<HashMap<Name, Rc<Slot>>>,
    pub substs: Rc<Vec<Substitution>>,
    pub merged: Rc<OnceCell<Substitution>>,
}

impl Methods {
    pub fn names(&self) -> &[Name] {
        &self.names
    }

    pub fn slot(&self, name: &str) -> Option<&Rc<Slot>> {
        self.slots.get(name)
    }

    /// `methods[name] = entry`: a name already there keeps its place.
    pub fn set(&mut self, name: Name, entry: Entry) {
        self.put(
            name,
            Slot::new(entry.private, Source::Direct(entry.overloads)),
        );
    }

    pub fn put(&mut self, name: Name, slot: Rc<Slot>) {
        if !self.slots.contains_key(&name) {
            Rc::make_mut(&mut self.names).push(name.clone());
        }
        Rc::make_mut(&mut self.slots).insert(name, slot);
        self.merged = Rc::new(OnceCell::new());
    }

    pub fn push_substitution(&self, s: Substitution) -> Methods {
        let mut substs = (*self.substs).clone();
        substs.push(s);
        Methods {
            names: self.names.clone(),
            slots: self.slots.clone(),
            substs: Rc::new(substs),
            merged: Rc::new(OnceCell::new()),
        }
    }

    /// `Methods#public_methods`.
    pub fn public_methods(&self) -> Methods {
        let names: Vec<Name> = self
            .names
            .iter()
            .filter(|name| !self.slots[*name].private)
            .cloned()
            .collect();
        let slots = names
            .iter()
            .map(|name| (name.clone(), self.slots[name].clone()))
            .collect();
        Methods {
            names: Rc::new(names),
            slots: Rc::new(slots),
            substs: self.substs.clone(),
            merged: Rc::new(OnceCell::new()),
        }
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

    pub fn update(&self, ty: TypeId) -> Shape {
        Shape {
            ty,
            private: self.private,
            methods: self.methods.clone(),
        }
    }

    /// `Shape#public_shape`.
    pub fn public_shape(&self) -> Shape {
        if !self.private {
            return self.clone();
        }
        Shape {
            ty: self.ty,
            private: false,
            methods: self.methods.public_methods(),
        }
    }
}

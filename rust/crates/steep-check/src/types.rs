//! `Steep::AST::Types` and the `Steep::Interface` values built from them
//! (functions, blocks, method types, type parameters), interned in their own
//! `steep_types::Types` store.
//!
//! A node's kind is the Ruby class's name below `Steep::AST::Types` or
//! `Steep::Interface`, so `rust/scripts/steep_canon.rb` renders the Ruby side
//! the same way. A function's parameters, a keyword and a record field are
//! nodes of their own (`Params`, `Keywords`, `Key`, `OptionalKey`, `Field`,
//! `OptionalField`).

use std::collections::{HashMap, HashSet};

use steep_types::{Subst, Symbol, TypeId, Types};

pub struct Kinds {
    pub any: Symbol,
    pub class: Symbol,
    pub instance: Symbol,
    pub self_type: Symbol,
    pub top: Symbol,
    pub bot: Symbol,
    pub boolean: Symbol,
    pub void: Symbol,
    pub nil: Symbol,
    pub var: Symbol,
    pub singleton: Symbol,
    pub name_instance: Symbol,
    pub interface: Symbol,
    pub alias: Symbol,
    pub union: Symbol,
    pub intersection: Symbol,
    pub literal: Symbol,
    pub tuple: Symbol,
    pub record: Symbol,
    pub field: Symbol,
    pub optional_field: Symbol,
    pub proc: Symbol,
    pub function: Symbol,
    pub params: Symbol,
    pub keywords: Symbol,
    pub key: Symbol,
    pub optional_key: Symbol,
    pub block: Symbol,
    pub method_type: Symbol,
    pub type_param: Symbol,
    pub empty: Symbol,
}

impl Kinds {
    fn new(types: &mut Types) -> Kinds {
        let mut s = |text: &str| types.symbol(text);
        Kinds {
            any: s("Any"),
            class: s("Class"),
            instance: s("Instance"),
            self_type: s("Self"),
            top: s("Top"),
            bot: s("Bot"),
            boolean: s("Boolean"),
            void: s("Void"),
            nil: s("Nil"),
            var: s("Var"),
            singleton: s("Name::Singleton"),
            name_instance: s("Name::Instance"),
            interface: s("Name::Interface"),
            alias: s("Name::Alias"),
            union: s("Union"),
            intersection: s("Intersection"),
            literal: s("Literal"),
            tuple: s("Tuple"),
            record: s("Record"),
            field: s("Field"),
            optional_field: s("OptionalField"),
            proc: s("Proc"),
            function: s("Function"),
            params: s("Params"),
            keywords: s("Keywords"),
            key: s("Key"),
            optional_key: s("OptionalKey"),
            block: s("Block"),
            method_type: s("MethodType"),
            type_param: s("TypeParam"),
            empty: s(""),
        }
    }
}

pub struct Steep {
    pub types: Types,
    pub k: Kinds,
    equality: HashMap<TypeId, TypeId>,
}

impl Default for Steep {
    fn default() -> Self {
        Steep::new()
    }
}

impl Steep {
    pub fn new() -> Steep {
        let mut types = Types::new();
        let k = Kinds::new(&mut types);
        Steep {
            types,
            k,
            equality: HashMap::new(),
        }
    }

    pub fn kind(&self, id: TypeId) -> Symbol {
        self.types.node(id).kind
    }

    pub fn atom(&self, id: TypeId) -> Symbol {
        self.types.node(id).atom
    }

    pub fn kids(&self, id: TypeId) -> &[TypeId] {
        &self.types.node(id).kids
    }

    pub fn is(&self, id: TypeId, kind: Symbol) -> bool {
        self.kind(id) == kind
    }

    pub fn intern(&mut self, kind: Symbol, atom: &str, kids: &[TypeId]) -> TypeId {
        let atom = self.types.symbol(atom);
        self.types.intern(kind, atom, kids)
    }

    /// One of the types with neither atom nor children (`Any`, `Nil`, …).
    pub fn base(&mut self, kind: Symbol) -> TypeId {
        let empty = self.k.empty;
        self.types.intern(kind, empty, &[])
    }

    pub fn canonical(&self, id: TypeId, out: &mut String) {
        self.types.canonical(id, out);
    }

    /// The id every type Steep's `==` holds equal to `id` shares. A union is a
    /// set of members, and a record's fields and a function's keywords are
    /// hashes, so their order does not count.
    pub fn equality_key(&mut self, id: TypeId) -> TypeId {
        if let Some(&key) = self.equality.get(&id) {
            return key;
        }
        let kind = self.kind(id);
        let kids: Vec<TypeId> = self.kids(id).to_vec();
        let mut keys: Vec<TypeId> = kids.iter().map(|&kid| self.equality_key(kid)).collect();
        if kind == self.k.union || kind == self.k.record {
            keys.sort();
            keys.dedup();
        } else if kind == self.k.keywords {
            let named = keys
                .iter()
                .take_while(|&&key| {
                    let kind = self.kind(key);
                    kind == self.k.key || kind == self.k.optional_key
                })
                .count();
            keys[..named].sort();
        }
        let key = if keys == kids {
            id
        } else {
            let atom = self.atom(id);
            self.types.intern(kind, atom, &keys)
        };
        self.equality.insert(id, key);
        self.equality.insert(key, key);
        key
    }

    pub fn same(&mut self, a: TypeId, b: TypeId) -> bool {
        a == b || self.equality_key(a) == self.equality_key(b)
    }

    /// `Union.build`.
    pub fn union(&mut self, types: &[TypeId]) -> TypeId {
        match types {
            [] => return self.base(self.k.bot),
            [only] => return *only,
            _ => {}
        }
        let mut members = Vec::new();
        let mut seen = HashSet::new();
        for &ty in types {
            let flat: Vec<TypeId> = if self.is(ty, self.k.union) {
                self.kids(ty).to_vec()
            } else {
                vec![ty]
            };
            for member in flat {
                let kind = self.kind(member);
                if kind == self.k.top {
                    return self.base(self.k.top);
                }
                if kind == self.k.bot {
                    continue;
                }
                if seen.insert(self.equality_key(member)) {
                    members.push(member);
                }
            }
        }
        match members.len() {
            0 => self.base(self.k.bot),
            1 => members[0],
            _ => {
                let union = self.k.union;
                self.intern(union, "", &members)
            }
        }
    }

    /// `Intersection.build`.
    pub fn intersection(&mut self, types: &[TypeId]) -> TypeId {
        let mut members = Vec::new();
        let mut seen = HashSet::new();
        for &ty in types {
            let flat: Vec<TypeId> = if self.is(ty, self.k.intersection) {
                self.kids(ty).to_vec()
            } else {
                vec![ty]
            };
            for member in flat {
                let kind = self.kind(member);
                if kind == self.k.any || kind == self.k.bot {
                    return self.base(kind);
                }
                if kind == self.k.top {
                    continue;
                }
                if seen.insert(self.equality_key(member)) {
                    members.push(member);
                }
            }
        }
        match members.len() {
            0 => self.base(self.k.top),
            1 => members[0],
            _ => {
                let intersection = self.k.intersection;
                self.intern(intersection, "", &members)
            }
        }
    }

    /// `type.subst(s)` for a substitution of type variables alone: unions
    /// and intersections are built again, and a method type's own
    /// parameters are left as they are beneath it.
    pub fn subst(&mut self, id: TypeId, subst: &Subst) -> TypeId {
        if subst.is_empty() {
            return id;
        }
        let kind = self.kind(id);
        if kind == self.k.var {
            return subst.get(self.atom(id)).unwrap_or(id);
        }
        let inner;
        let subst = if kind == self.k.method_type {
            inner = subst.without(&self.method_type_params(id));
            &inner
        } else {
            subst
        };
        let kids: Vec<TypeId> = self.kids(id).to_vec();
        if kids.is_empty() {
            return id;
        }
        let replaced: Vec<TypeId> = kids.iter().map(|&kid| self.subst(kid, subst)).collect();
        if kind == self.k.union {
            return self.union(&replaced);
        }
        if kind == self.k.intersection {
            return self.intersection(&replaced);
        }
        if replaced == kids {
            return id;
        }
        let atom = self.atom(id);
        self.types.intern(kind, atom, &replaced)
    }

    /// The names a `MethodType` node binds, from its atom (`names|block`).
    pub fn method_type_params(&mut self, method_type: TypeId) -> Vec<Symbol> {
        let atom = self.types.text(self.atom(method_type)).to_string();
        let names = atom.split('|').next().unwrap_or("");
        names
            .split(',')
            .filter(|name| !name.is_empty())
            .map(|name| self.types.symbol(name))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn instance(steep: &mut Steep, name: &str) -> TypeId {
        let kind = steep.k.name_instance;
        steep.intern(kind, name, &[])
    }

    fn render(steep: &Steep, id: TypeId) -> String {
        let mut out = String::new();
        steep.canonical(id, &mut out);
        out
    }

    #[test]
    fn union_build_flattens_drops_bot_and_keeps_first_occurrences() {
        let mut steep = Steep::new();
        let (a, b, c) = (
            instance(&mut steep, "::A"),
            instance(&mut steep, "::B"),
            instance(&mut steep, "::C"),
        );
        let bot = steep.base(steep.k.bot);
        let ab = steep.union(&[a, b]);
        let all = steep.union(&[c, ab, bot, a]);

        assert_eq!(
            render(&steep, all),
            "(Union  (Name::Instance ::C) (Name::Instance ::A) (Name::Instance ::B))"
        );
        let top = steep.base(steep.k.top);
        assert_eq!(steep.union(&[a, top]), top);
        assert_eq!(steep.union(&[bot, bot]), bot);
    }

    #[test]
    fn unions_in_another_order_are_one_member() {
        let mut steep = Steep::new();
        let (a, b) = (instance(&mut steep, "::A"), instance(&mut steep, "::B"));
        let tuple = steep.k.tuple;
        let ab = steep.union(&[a, b]);
        let ba = steep.union(&[b, a]);
        let first = steep.intern(tuple, "", &[ab]);
        let second = steep.intern(tuple, "", &[ba]);

        assert_ne!(first, second);
        assert_eq!(steep.union(&[first, second]), first);
    }

    #[test]
    fn intersection_build_returns_the_first_absorbing_member() {
        let mut steep = Steep::new();
        let a = instance(&mut steep, "::A");
        let (any, bot, top) = (
            steep.base(steep.k.any),
            steep.base(steep.k.bot),
            steep.base(steep.k.top),
        );

        assert_eq!(steep.intersection(&[a, bot, any]), bot);
        assert_eq!(steep.intersection(&[any, bot]), any);
        assert_eq!(steep.intersection(&[top, a, a]), a);
        assert_eq!(steep.intersection(&[]), top);
    }

    #[test]
    fn substitution_rebuilds_unions() {
        let mut steep = Steep::new();
        let (a, b) = (instance(&mut steep, "::A"), instance(&mut steep, "::B"));
        let var = steep.k.var;
        let t = steep.intern(var, "T", &[]);
        let union = steep.union(&[t, a]);
        let ab = steep.union(&[a, b]);
        let mut subst = Subst::default();
        let name = steep.types.symbol("T");
        subst.add(name, ab);

        let replaced = steep.subst(union, &subst);

        assert_eq!(steep.kids(replaced), &[a, b]);
        let ba = steep.union(&[b, a]);
        assert!(steep.same(replaced, ba));
    }
}

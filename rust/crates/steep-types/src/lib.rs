//! Type trees for the Rust port of the Steep fork (felixefelip/steep#818).
//!
//! Every type lives once in a [`Types`] store: building a tree that already
//! exists hands back its [`TypeId`], so two types are equal exactly when their
//! ids are, and hashing one is hashing an integer.

pub mod collections;
pub mod table;

use crate::collections::HashMap;

/// An interned string: a type's kind, atom, or a name.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Symbol(u32);

/// A type in a [`Types`] store.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct TypeId(u32);

#[derive(PartialEq, Eq, Hash)]
struct Key {
    kind: Symbol,
    atom: Symbol,
    kids: Box<[TypeId]>,
}

/// One node: what kind of type it is, what it carries besides its children
/// (a name, a literal), and its children.
pub struct Node {
    pub kind: Symbol,
    pub atom: Symbol,
    pub kids: Box<[TypeId]>,
}

#[derive(Default)]
pub struct Types {
    strings: Vec<Box<str>>,
    symbols: HashMap<Box<str>, Symbol>,
    nodes: Vec<Node>,
    index: HashMap<Key, TypeId>,
}

impl Types {
    pub fn new() -> Types {
        Types::default()
    }

    pub fn symbol(&mut self, text: &str) -> Symbol {
        if let Some(&symbol) = self.symbols.get(text) {
            return symbol;
        }
        let symbol = Symbol(self.strings.len() as u32);
        self.strings.push(text.into());
        self.symbols.insert(text.into(), symbol);
        symbol
    }

    /// The symbol for `text`, where one was made.
    pub fn find_symbol(&self, text: &str) -> Option<Symbol> {
        self.symbols.get(text).copied()
    }

    pub fn text(&self, symbol: Symbol) -> &str {
        &self.strings[symbol.0 as usize]
    }

    pub fn intern(&mut self, kind: Symbol, atom: Symbol, kids: &[TypeId]) -> TypeId {
        let key = Key {
            kind,
            atom,
            kids: kids.into(),
        };
        if let Some(&id) = self.index.get(&key) {
            return id;
        }
        let id = TypeId(self.nodes.len() as u32);
        self.nodes.push(Node {
            kind,
            atom,
            kids: key.kids.clone(),
        });
        self.index.insert(key, id);
        id
    }

    pub fn node(&self, id: TypeId) -> &Node {
        &self.nodes[id.0 as usize]
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// `(kind atom kid kid …)`, the rendering the Ruby oracles write.
    pub fn canonical(&self, id: TypeId, out: &mut String) {
        let node = self.node(id);
        out.push('(');
        out.push_str(self.text(node.kind));
        out.push(' ');
        out.push_str(self.text(node.atom));
        for &kid in node.kids.iter() {
            out.push(' ');
            self.canonical(kid, out);
        }
        out.push(')');
    }

    /// Reads back the text `canonical` writes, interning every node.
    pub fn parse_canonical(&mut self, text: &str) -> Result<TypeId, String> {
        let bytes = text.as_bytes();
        let mut at = 0;
        let id = self.parse_node(bytes, &mut at)?;
        if at != bytes.len() {
            return Err(format!("trailing text in {text}"));
        }
        Ok(id)
    }

    fn parse_node(&mut self, bytes: &[u8], at: &mut usize) -> Result<TypeId, String> {
        let word = |at: &mut usize, stop: &[u8]| {
            let start = *at;
            while *at < bytes.len() && !stop.contains(&bytes[*at]) {
                *at += 1;
            }
            String::from_utf8_lossy(&bytes[start..*at]).into_owned()
        };
        if bytes.get(*at) != Some(&b'(') {
            return Err(format!("expected a type at {at}"));
        }
        *at += 1;
        let kind = word(at, b" ");
        *at += 1;
        // An atom may hold balanced parentheses: a fresh variable is `A(12)`.
        let start = *at;
        let mut depth = 0;
        while *at < bytes.len() {
            match bytes[*at] {
                b'\\' => *at += 1,
                b'(' => depth += 1,
                b')' if depth == 0 => break,
                b')' => depth -= 1,
                b' ' if depth == 0 => break,
                _ => {}
            }
            *at += 1;
        }
        let atom = String::from_utf8_lossy(&bytes[start..*at]).into_owned();
        let mut kids = Vec::new();
        while bytes.get(*at) == Some(&b' ') {
            *at += 1;
            kids.push(self.parse_node(bytes, at)?);
        }
        if bytes.get(*at) != Some(&b')') {
            return Err(format!("expected `)` at {at}"));
        }
        *at += 1;
        let (kind, atom) = (self.symbol(&kind), self.symbol(&atom));
        Ok(self.intern(kind, atom, &kids))
    }

    /// `id` with each type variable `subst` maps replaced, leaving the names a
    /// binding node binds (`binders.bound`) as they are beneath it.
    pub fn substitute(&mut self, id: TypeId, subst: &Subst, binders: &Binders) -> TypeId {
        if subst.is_empty() {
            return id;
        }
        let (kind, atom) = (self.node(id).kind, self.node(id).atom);
        if kind == binders.variable {
            return subst.get(atom).unwrap_or(id);
        }
        if let Some(bound) = (binders.bound)(self, id) {
            let inner = subst.without(&bound);
            return self.substitute_kids(id, &inner, binders);
        }
        self.substitute_kids(id, subst, binders)
    }

    fn substitute_kids(&mut self, id: TypeId, subst: &Subst, binders: &Binders) -> TypeId {
        if subst.is_empty() || self.node(id).kids.is_empty() {
            return id;
        }
        let kids: Vec<TypeId> = self.node(id).kids.to_vec();
        let replaced: Vec<TypeId> = kids
            .iter()
            .map(|&kid| self.substitute(kid, subst, binders))
            .collect();
        if replaced == kids {
            return id;
        }
        let (kind, atom) = (self.node(id).kind, self.node(id).atom);
        self.intern(kind, atom, &replaced)
    }
}

/// Type variables, by name, to types.
#[derive(Clone, Default, Debug)]
pub struct Subst {
    mapping: Vec<(Symbol, TypeId)>,
}

impl Subst {
    pub fn is_empty(&self) -> bool {
        self.mapping.is_empty()
    }

    pub fn add(&mut self, from: Symbol, to: TypeId) {
        match self.mapping.iter_mut().find(|(name, _)| *name == from) {
            Some(slot) => slot.1 = to,
            None => self.mapping.push((from, to)),
        }
    }

    pub fn get(&self, name: Symbol) -> Option<TypeId> {
        self.mapping
            .iter()
            .find(|(from, _)| *from == name)
            .map(|&(_, to)| to)
    }

    pub fn without(&self, names: &[Symbol]) -> Subst {
        Subst {
            mapping: self
                .mapping
                .iter()
                .filter(|(from, _)| !names.contains(from))
                .copied()
                .collect(),
        }
    }
}

/// What substitution needs to know about a type system: the kind whose atom
/// names a type variable, and which nodes bind names of their own.
pub struct Binders {
    pub variable: Symbol,
    pub bound: fn(&Types, TypeId) -> Option<Vec<Symbol>>,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_text_reads_back_into_the_same_node() {
        let mut types = Types::new();
        let text = "(Union  (Name::Instance ::Array (Any )) (Nil ))";
        let id = types.parse_canonical(text).unwrap();
        let mut out = String::new();
        types.canonical(id, &mut out);
        assert_eq!(out, text);
        assert_eq!(types.parse_canonical(text).unwrap(), id);
    }

    fn generic_binders(types: &mut Types) -> Binders {
        Binders {
            variable: types.symbol("Variable"),
            bound: |types, id| {
                let node = types.node(id);
                (types.text(node.kind) == "Generic").then(|| {
                    types
                        .text(node.atom)
                        .split(',')
                        .filter_map(|name| types.find_symbol(name))
                        .collect()
                })
            },
        }
    }

    #[test]
    fn a_tree_built_twice_is_one_type() {
        let mut types = Types::new();
        let (instance, array, integer) = (
            types.symbol("ClassInstance"),
            types.symbol("::Array"),
            types.symbol("::Integer"),
        );
        let int = types.intern(instance, integer, &[]);
        let first = types.intern(instance, array, &[int]);
        let int_again = types.intern(instance, integer, &[]);
        let second = types.intern(instance, array, &[int_again]);

        assert_eq!(first, second);
        assert_ne!(first, int);
        assert_eq!(types.len(), 2);
        let mut out = String::new();
        types.canonical(first, &mut out);
        assert_eq!(out, "(ClassInstance ::Array (ClassInstance ::Integer))");
    }

    #[test]
    fn substitution_replaces_free_variables_and_leaves_bound_ones() {
        let mut types = Types::new();
        let binders = generic_binders(&mut types);
        let (variable, instance, generic, tuple) = (
            types.symbol("Variable"),
            types.symbol("ClassInstance"),
            types.symbol("Generic"),
            types.symbol("Tuple"),
        );
        let (t, u, integer, empty) = (
            types.symbol("T"),
            types.symbol("U"),
            types.symbol("::Integer"),
            types.symbol(""),
        );
        let var_t = types.intern(variable, t, &[]);
        let var_u = types.intern(variable, u, &[]);
        let int = types.intern(instance, integer, &[]);
        let pair = types.intern(tuple, empty, &[var_t, var_u]);
        let generic_t = types.intern(generic, t, &[pair]);
        let mut subst = Subst::default();
        subst.add(t, int);
        subst.add(u, int);

        let free = types.substitute(pair, &subst, &binders);
        let under_binder = types.substitute(generic_t, &subst, &binders);

        assert_eq!(free, types.intern(tuple, empty, &[int, int]));
        let only_u = types.intern(tuple, empty, &[var_t, int]);
        assert_eq!(under_binder, types.intern(generic, t, &[only_u]));
    }
}

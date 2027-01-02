//! `Steep::AST::Types` and the `Steep::Interface` values built from them
//! (functions, blocks, method types, type parameters), interned in their own
//! `steep_types::Types` store.
//!
//! A node's kind is the Ruby class's name below `Steep::AST::Types` or
//! `Steep::Interface`, so `rust/scripts/steep_canon.rb` renders the Ruby side
//! the same way. A function's parameters, a keyword and a record field are
//! nodes of their own (`Params`, `Keywords`, `Key`, `OptionalKey`, `Field`,
//! `OptionalField`).

use steep_types::collections::{HashMap, HashSet};

use steep_types::{Subst, Symbol, TypeId, Types};

#[derive(Clone, Copy)]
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
    /// `RegexpLiteral`: atom `<options>:<escaped source>`.
    pub regexp_literal: Symbol,
    /// `RangeLiteral`: atom `<first>|<last>|<exclusive>`, an absent bound
    /// empty and `exclusive` `0` or `1`.
    pub range_literal: Symbol,
    /// `MethodObject`: atom `<unbound><singleton>|<type name>|<escaped
    /// method name>`, each flag `0` or `1`.
    pub method_object: Symbol,
    /// `MetaClass`: atom the module whose singleton class it is.
    pub meta_class: Symbol,
    /// `FiniteSet`: kids its members, in the order Ruby sorts them
    /// (`to_s`), which every fold that builds one hands over.
    pub finite_set: Symbol,
    /// `AnonymousClass`: atom the class it is a subclass of.
    pub anonymous_class: Symbol,
    /// `ObjectState`: atom `<has contents>|<ivar names, comma separated>`;
    /// kids its `back_type`, then its contents record where it has one,
    /// then each ivar's value.
    pub object_state: Symbol,
    pub tuple: Symbol,
    pub record: Symbol,
    pub field: Symbol,
    pub optional_field: Symbol,
    pub proc: Symbol,
    /// `ClosedProc`: atom `<proc flags>|<digest>`, kids a `Proc`'s; its
    /// block's source and captures are in `Steep::closed_sources`.
    pub closed_proc: Symbol,
    pub function: Symbol,
    pub params: Symbol,
    pub keywords: Symbol,
    pub key: Symbol,
    pub optional_key: Symbol,
    pub block: Symbol,
    pub method_type: Symbol,
    pub type_param: Symbol,
    pub receiver_is_arg: Symbol,
    pub receiver_is_nil: Symbol,
    pub not: Symbol,
    pub arg_is_receiver: Symbol,
    pub arg_equals_receiver: Symbol,
    pub arg_is_ancestor: Symbol,
    /// `Logic::Env`: atom an id for its envs, which the store does not hold;
    /// one kid, its type.
    pub logic_env: Symbol,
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
            regexp_literal: s("RegexpLiteral"),
            range_literal: s("RangeLiteral"),
            method_object: s("MethodObject"),
            meta_class: s("MetaClass"),
            finite_set: s("FiniteSet"),
            anonymous_class: s("AnonymousClass"),
            object_state: s("ObjectState"),
            tuple: s("Tuple"),
            record: s("Record"),
            field: s("Field"),
            optional_field: s("OptionalField"),
            proc: s("Proc"),
            closed_proc: s("ClosedProc"),
            function: s("Function"),
            params: s("Params"),
            keywords: s("Keywords"),
            key: s("Key"),
            optional_key: s("OptionalKey"),
            block: s("Block"),
            method_type: s("MethodType"),
            type_param: s("TypeParam"),
            receiver_is_arg: s("Logic::ReceiverIsArg"),
            receiver_is_nil: s("Logic::ReceiverIsNil"),
            not: s("Logic::Not"),
            arg_is_receiver: s("Logic::ArgIsReceiver"),
            arg_equals_receiver: s("Logic::ArgEqualsReceiver"),
            arg_is_ancestor: s("Logic::ArgIsAncestor"),
            logic_env: s("Logic::Env"),
            empty: s(""),
        }
    }
}

/// A closed block a `ClosedProc` was made from: its source, and what each
/// outer local it reads held.
#[derive(Clone, Debug, PartialEq)]
pub struct ClosedSource {
    pub source: String,
    pub captures: Vec<(String, TypeId)>,
}

pub struct Steep {
    pub types: Types,
    pub k: Kinds,
    /// Each `ClosedProc`'s block, by digest.
    pub closed_sources: HashMap<String, ClosedSource>,
    equality: HashMap<TypeId, TypeId>,
    pub(crate) fresh: u64,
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
            closed_sources: HashMap::default(),
            equality: HashMap::default(),
            fresh: 0,
        }
    }

    /// `Record.key_type`: the type a record field's key is, a class key's
    /// (`c:<name>`) its class object.
    pub fn record_key_type(&mut self, atom: &str) -> TypeId {
        match atom.strip_prefix("c:") {
            Some(name) => {
                let k = self.k.singleton;
                self.intern(k, name, &[])
            }
            None => {
                let k = self.k.literal;
                self.intern(k, atom, &[])
            }
        }
    }

    /// `is_a?(Proc)`: a proc, closed or not.
    pub fn is_proc(&self, id: TypeId) -> bool {
        let kind = self.kind(id);
        kind == self.k.proc || kind == self.k.closed_proc
    }

    /// `ClosedProc.of(proc, source, captures)`.
    pub fn closed_proc(
        &mut self,
        proc: TypeId,
        source: &str,
        captures: Vec<(String, TypeId)>,
    ) -> TypeId {
        let digest = self.closed_digest(source, &captures);
        let flags = self.types.text(self.atom(proc)).to_string();
        let kids = self.kids(proc).to_vec();
        self.closed_sources.insert(
            digest.clone(),
            ClosedSource {
                source: source.to_string(),
                captures,
            },
        );
        let k = self.k.closed_proc;
        self.intern(k, &format!("{flags}|{digest}"), &kids)
    }

    /// `ClosedProc#plain`.
    pub fn plain_proc(&mut self, id: TypeId) -> TypeId {
        if self.kind(id) != self.k.closed_proc {
            return id;
        }
        let atom = self.types.text(self.atom(id));
        let flags = atom
            .split_once('|')
            .map_or(atom, |(flags, _)| flags)
            .to_string();
        let kids = self.kids(id).to_vec();
        let k = self.k.proc;
        self.intern(k, &flags, &kids)
    }

    /// A `ClosedProc`'s digest.
    pub fn closed_proc_digest(&self, id: TypeId) -> Option<&str> {
        (self.kind(id) == self.k.closed_proc)
            .then(|| {
                self.types
                    .text(self.atom(id))
                    .split_once('|')
                    .map(|(_, d)| d)
            })
            .flatten()
    }

    /// `Yields.digest`: a closed block's name, from its source with each run
    /// of whitespace as one space, and its captures.
    pub fn closed_digest(&self, source: &str, captures: &[(String, TypeId)]) -> String {
        let mut text = String::new();
        let mut space = false;
        for c in source.chars() {
            if c.is_ascii_whitespace() || c == '\x0b' {
                if !space {
                    text.push(' ');
                }
                space = true;
            } else {
                text.push(c);
                space = false;
            }
        }
        if !captures.is_empty() {
            let mut sorted: Vec<&(String, TypeId)> = captures.iter().collect();
            sorted.sort_by(|a, b| a.0.cmp(&b.0));
            let key: Vec<String> = sorted
                .iter()
                .map(|(name, ty)| format!("{name}: {}", crate::type_text::to_s(self, *ty)))
                .collect();
            text.push_str(" with ");
            text.push_str(&key.join(", "));
        }
        crate::sha256::hexdigest(text.as_bytes())[..16].to_string()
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

    /// A `Logic::Base`.
    pub fn is_logic(&self, id: TypeId) -> bool {
        let k = &self.k;
        [
            k.receiver_is_arg,
            k.receiver_is_nil,
            k.not,
            k.arg_is_receiver,
            k.arg_equals_receiver,
            k.arg_is_ancestor,
            k.logic_env,
        ]
        .contains(&self.kind(id))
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

    /// The canonical text of `id`, an object state's origin left out as
    /// the Ruby's canonical form leaves it.
    pub fn canonical(&self, id: TypeId, out: &mut String) {
        if !self.carries_origin(id) {
            self.types.canonical(id, out);
            return;
        }
        let atom = self.types.text(self.atom(id));
        out.push('(');
        out.push_str(self.types.text(self.kind(id)));
        out.push(' ');
        out.push_str(atom.split_once('#').map_or(atom, |(base, _)| base));
        for &kid in self.kids(id) {
            out.push(' ');
            self.canonical(kid, out);
        }
        out.push(')');
    }

    fn carries_origin(&self, id: TypeId) -> bool {
        (self.kind(id) == self.k.object_state && self.types.text(self.atom(id)).contains('#'))
            || self.kids(id).iter().any(|&kid| self.carries_origin(kid))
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
        let atom = self.atom(id);
        let stripped = (kind == self.k.object_state)
            .then(|| {
                self.types
                    .text(atom)
                    .split_once('#')
                    .map(|(base, _)| base.to_string())
            })
            .flatten();
        let key = match stripped {
            Some(base) => {
                let atom = self.types.symbol(&base);
                self.types.intern(kind, atom, &keys)
            }
            None if keys == kids => id,
            None => self.types.intern(kind, atom, &keys),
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
        let mut seen = HashSet::default();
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

    /// Whether `untyped` is one of the arms of the union `ty`.
    pub fn open_union(&self, ty: TypeId) -> bool {
        self.is(ty, self.k.union) && self.kids(ty).iter().any(|&arm| self.is(arm, self.k.any))
    }

    /// `Intersection.build`.
    pub fn intersection(&mut self, types: &[TypeId]) -> TypeId {
        let mut members = Vec::new();
        let mut seen = HashSet::default();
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

    /// `type.subst(s)` for an `Interface::Substitution`. A parameter's type,
    /// a function, a block or a method type that comes out `==` to what it
    /// was stays what it was, as Ruby's `subst` returns `self` there.
    pub fn apply(&mut self, id: TypeId, s: &Substitution) -> TypeId {
        let kind = self.kind(id);
        let k = &self.k;
        if kind == k.var {
            return s.get(self.atom(id)).unwrap_or(id);
        }
        if kind == k.self_type {
            return s.self_type.unwrap_or(id);
        }
        if kind == k.instance {
            return s.instance_type.unwrap_or(id);
        }
        if kind == k.class {
            return s.module_type.unwrap_or(id);
        }
        let inner;
        let s = if kind == k.method_type {
            let bound = self.method_type_params(id);
            if bound.iter().any(|name| s.get(*name).is_some()) {
                inner = s.except(&bound);
                &inner
            } else {
                s
            }
        } else {
            s
        };
        let kids: Vec<TypeId> = self.kids(id).to_vec();
        if kids.is_empty() {
            return id;
        }
        if (kind == self.k.method_type || kind == self.k.params || kind == self.k.keywords)
            && !self.each_type(id).into_iter().any(|ty| self.applies(ty, s))
        {
            return id;
        }
        if kind == self.k.params {
            return self.apply_params(id, &kids, s);
        }
        let kept = if kind == self.k.method_type {
            kids.iter()
                .take_while(|&&kid| self.kind(kid) == self.k.type_param)
                .count()
        } else {
            0
        };
        let k = self.k;
        let keeps_equal_kids =
            kind == k.params || kind == k.keywords || kind == k.key || kind == k.optional_key;
        let replaced: Vec<TypeId> = kids
            .iter()
            .enumerate()
            .map(|(index, &kid)| {
                if index < kept {
                    return kid;
                }
                let applied = self.apply(kid, s);
                let structural = [k.keywords, k.key, k.optional_key].contains(&self.kind(kid));
                if keeps_equal_kids && !structural && self.same(applied, kid) {
                    kid
                } else {
                    applied
                }
            })
            .collect();
        if kind == k.union {
            return self.union(&replaced);
        }
        if kind == k.intersection {
            return self.intersection(&replaced);
        }
        if replaced == kids {
            return id;
        }
        let atom = self.atom(id);
        let applied = self.types.intern(kind, atom, &replaced);
        if (kind == k.function || kind == k.block || kind == k.method_type)
            && self.same(applied, id)
        {
            return id;
        }
        applied
    }

    /// `Params#subst`: the positional and the keyword parameters are each
    /// left as they are where no type among them `apply?`.
    fn apply_params(&mut self, id: TypeId, kids: &[TypeId], s: &Substitution) -> TypeId {
        let (positionals, keywords) = kids.split_at(kids.len() - 1);
        let positionals_apply = positionals.iter().any(|&ty| self.applies(ty, s));
        let mut replaced: Vec<TypeId> = positionals
            .iter()
            .map(|&ty| {
                if !positionals_apply {
                    return ty;
                }
                let applied = self.apply(ty, s);
                if self.same(applied, ty) {
                    ty
                } else {
                    applied
                }
            })
            .collect();
        replaced.push(self.apply(keywords[0], s));
        if replaced == kids {
            return id;
        }
        let (kind, atom) = (self.kind(id), self.atom(id));
        self.types.intern(kind, atom, &replaced)
    }

    /// The types `each_type` yields: for a method type, its function's
    /// parameter and return types and its block's self, parameter and return
    /// types; for parameters, each parameter's type.
    pub fn each_type(&self, id: TypeId) -> Vec<TypeId> {
        let kind = self.kind(id);
        let k = &self.k;
        let mut out = Vec::new();
        if kind == k.method_type {
            for &kid in self.kids(id) {
                let kid_kind = self.kind(kid);
                if kid_kind == k.function {
                    out.extend(self.each_type(kid));
                } else if kid_kind == k.block {
                    let block = self.kids(kid);
                    out.extend(block.get(1).copied());
                    out.extend(self.each_type(block[0]));
                }
            }
        } else if kind == k.function {
            let kids = self.kids(id);
            if kids.len() == 2 {
                out.extend(self.each_type(kids[0]));
            }
            out.extend(kids.last().copied());
        } else if kind == k.params || kind == k.keywords {
            for &kid in self.kids(id) {
                let kid_kind = self.kind(kid);
                if kid_kind == k.keywords {
                    out.extend(self.each_type(kid));
                } else if kid_kind == k.key || kid_kind == k.optional_key {
                    out.push(self.kids(kid)[0]);
                } else {
                    out.push(kid);
                }
            }
        }
        out
    }

    /// `Substitution#apply?`.
    pub fn applies(&self, id: TypeId, s: &Substitution) -> bool {
        let kind = self.kind(id);
        let k = &self.k;
        let replaces = |to: Option<TypeId>, own: Symbol| {
            to.is_none_or(|to| self.kind(to) != own || self.atom(to) != k.empty)
        };
        if kind == k.var {
            return s.get(self.atom(id)).is_some();
        }
        if kind == k.self_type {
            return replaces(s.self_type, k.self_type);
        }
        if kind == k.instance {
            return replaces(s.instance_type, k.instance);
        }
        if kind == k.class {
            return replaces(s.module_type, k.class);
        }
        self.each_child(id)
            .into_iter()
            .any(|child| self.applies(child, s))
    }

    /// `each_child`: a proc's are its function's and its block's types and
    /// its self type's children, not the self type itself.
    pub fn each_child(&self, id: TypeId) -> Vec<TypeId> {
        let kind = self.kind(id);
        let k = &self.k;
        if kind == k.proc || kind == k.closed_proc {
            let mut out = Vec::new();
            for &kid in self.kids(id) {
                let kid_kind = self.kind(kid);
                if kid_kind == k.function {
                    out.extend(self.each_type(kid));
                } else if kid_kind == k.block {
                    out.extend(self.each_type(self.kids(kid)[0]));
                } else {
                    out.extend(self.each_child(kid));
                }
            }
            return out;
        }
        if kind == k.record {
            return self
                .kids(id)
                .iter()
                .map(|&field| self.kids(field)[0])
                .collect();
        }
        if kind == k.function || kind == k.params || kind == k.keywords || kind == k.method_type {
            return self.each_type(id);
        }
        self.kids(id).to_vec()
    }

    /// Whether `free_variables` of `id` is not empty: it holds a type
    /// variable, `self`, `instance` or `class` that nothing in it binds.
    pub fn has_free_variables(&self, id: TypeId) -> bool {
        self.has_free_besides(id, &[])
    }

    fn has_free_besides(&self, id: TypeId, bound: &[&str]) -> bool {
        let kind = self.kind(id);
        let k = &self.k;
        if kind == k.var {
            return !bound.contains(&self.types.text(self.atom(id)));
        }
        if kind == k.self_type || kind == k.instance || kind == k.class {
            return true;
        }
        if kind == k.method_type {
            let atom = self.types.text(self.atom(id));
            let mut inner: Vec<&str> = bound.to_vec();
            inner.extend(
                atom.split('|')
                    .next()
                    .unwrap_or("")
                    .split(',')
                    .filter(|n| !n.is_empty()),
            );
            return self
                .kids(id)
                .iter()
                .any(|&kid| self.has_free_besides(kid, &inner));
        }
        self.kids(id)
            .iter()
            .any(|&kid| self.has_free_besides(kid, bound))
    }

    /// Whether `self` is among the free variables of `id`.
    pub fn mentions_self(&self, id: TypeId) -> bool {
        self.kind(id) == self.k.self_type
            || self.kids(id).iter().any(|&kid| self.mentions_self(kid))
    }

    pub fn mentions_untyped(&self, id: TypeId) -> bool {
        self.kind(id) == self.k.any || self.kids(id).iter().any(|&kid| self.mentions_untyped(kid))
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

/// `Interface::Substitution`: type variables, by name, to types, and what
/// `instance`, `class` and `self` become. `None` leaves that one as it is.
#[derive(Clone, Default, Debug)]
pub struct Substitution {
    pub dictionary: Vec<(Symbol, TypeId)>,
    pub instance_type: Option<TypeId>,
    pub module_type: Option<TypeId>,
    pub self_type: Option<TypeId>,
}

impl Substitution {
    /// `Substitution.empty`: each of `instance`, `class` and `self` to itself.
    pub fn empty(steep: &mut Steep) -> Substitution {
        Substitution {
            dictionary: Vec::new(),
            instance_type: Some(steep.base(steep.k.instance)),
            module_type: Some(steep.base(steep.k.class)),
            self_type: Some(steep.base(steep.k.self_type)),
        }
    }

    pub fn build(vars: &[Symbol], types: &[TypeId]) -> Substitution {
        Substitution {
            dictionary: vars.iter().copied().zip(types.iter().copied()).collect(),
            ..Substitution::default()
        }
    }

    pub fn get(&self, name: Symbol) -> Option<TypeId> {
        self.dictionary
            .iter()
            .find(|(var, _)| *var == name)
            .map(|&(_, ty)| ty)
    }

    pub fn except(&self, names: &[Symbol]) -> Substitution {
        Substitution {
            dictionary: self
                .dictionary
                .iter()
                .filter(|(var, _)| !names.contains(var))
                .copied()
                .collect(),
            ..self.clone()
        }
    }

    /// `merge!(s, overwrite:)`: what this one maps, with `s` applied, then
    /// what `s` maps. A variable both map differently is `s`'s with
    /// `overwrite`, and an error without it.
    pub fn merge(
        &self,
        s: &Substitution,
        overwrite: bool,
        steep: &mut Steep,
    ) -> Result<Substitution, String> {
        let mut dictionary: Vec<(Symbol, TypeId)> = self
            .dictionary
            .iter()
            .map(|&(var, ty)| (var, steep.apply(ty, s)))
            .collect();
        for &(var, ty) in &s.dictionary {
            match dictionary.iter_mut().find(|(name, _)| *name == var) {
                Some(slot) => {
                    if !steep.same(slot.1, ty) {
                        if !overwrite {
                            return Err(format!(
                                "Duplicated key on merge!: {}",
                                steep.types.text(var)
                            ));
                        }
                        slot.1 = ty;
                    }
                }
                None => dictionary.push((var, ty)),
            }
        }
        let mut applied = |ty: Option<TypeId>| ty.map(|ty| steep.apply(ty, s));
        Ok(Substitution {
            dictionary,
            instance_type: applied(self.instance_type),
            module_type: applied(self.module_type),
            self_type: applied(self.self_type),
        })
    }
}

/// A leaf the fork's `NotInRBS` types answer as their `back_type` for, the
/// way `raw_shape` reads a `Literal`.
pub fn not_in_rbs_leaf(k: &Kinds, kind: Symbol) -> bool {
    kind == k.literal
        || kind == k.regexp_literal
        || kind == k.range_literal
        || kind == k.method_object
        || kind == k.meta_class
}

/// `NotInRBS#back_type` of the types that are not literals: the class RBS
/// spells each as. `None` for any other type.
pub fn not_in_rbs_back_type(steep: &mut Steep, ty: TypeId) -> Option<TypeId> {
    let kind = steep.kind(ty);
    let k = steep.k.name_instance;
    if kind == steep.k.regexp_literal {
        return Some(steep.intern(k, "::Regexp", &[]));
    }
    if kind == steep.k.range_literal {
        let integer = steep.intern(k, "::Integer", &[]);
        return Some(steep.intern(k, "::Range", &[integer]));
    }
    if kind == steep.k.meta_class {
        return Some(steep.intern(k, "::Class", &[]));
    }
    if kind == steep.k.method_object {
        let unbound = steep.types.text(steep.atom(ty)).starts_with('1');
        let class = if unbound {
            "::UnboundMethod"
        } else {
            "::Method"
        };
        return Some(steep.intern(k, class, &[]));
    }
    if kind == steep.k.finite_set {
        let members = steep.kids(ty).to_vec();
        let element = steep.union(&members);
        return Some(steep.intern(k, "::Set", &[element]));
    }
    if kind == steep.k.anonymous_class {
        let name = steep.types.text(steep.atom(ty)).to_string();
        let singleton = steep.k.singleton;
        return Some(steep.intern(singleton, &name, &[]));
    }
    None
}

/// `ObjectStates.state_in`: the state a type is, or holds as a member of
/// an intersection.
pub fn state_in(steep: &Steep, ty: TypeId) -> Option<TypeId> {
    let kind = steep.kind(ty);
    if kind == steep.k.object_state {
        return Some(ty);
    }
    if kind == steep.k.intersection {
        return steep
            .kids(ty)
            .iter()
            .copied()
            .find(|&t| steep.kind(t) == steep.k.object_state);
    }
    None
}

/// `ty`, where it is an instance of a generic class, with each object its
/// arguments name read as its class: nothing follows what such a container
/// is given later.
pub fn untracked_elements(steep: &mut Steep, ty: TypeId) -> TypeId {
    let k = &steep.k;
    let (union, generic) = (k.union, k.name_instance);
    let kind = steep.kind(ty);
    if (kind != union && kind != generic) || steep.kids(ty).is_empty() {
        return ty;
    }
    crate::specializations_runner::map_children(steep, ty, |steep, child| {
        if kind == union {
            untracked_elements(steep, child)
        } else {
            without_state(steep, child)
        }
    })
}

fn without_state(steep: &mut Steep, ty: TypeId) -> TypeId {
    let kind = steep.kind(ty);
    if kind == steep.k.object_state {
        return steep.kids(ty)[0];
    }
    if kind == steep.k.union {
        return crate::specializations_runner::map_children(steep, ty, without_state);
    }
    untracked_elements(steep, ty)
}

/// `HashMutation.contents_state?`.
pub fn contents_state(steep: &Steep, ty: TypeId) -> bool {
    steep.kind(ty) == steep.k.object_state && steep.types.text(steep.atom(ty)).starts_with('1')
}

/// An `ObjectState`'s contents record, where it has one.
pub fn state_contents(steep: &Steep, state: TypeId) -> Option<TypeId> {
    contents_state(steep, state).then(|| steep.kids(state)[1])
}

/// An `ObjectState`'s ivars, by name, with what each holds.
pub fn state_ivars(steep: &Steep, state: TypeId) -> Vec<(String, TypeId)> {
    let atom = steep.types.text(steep.atom(state));
    let names = atom.split_once('|').map_or("", |(_, names)| names);
    let names = names.split_once('#').map_or(names, |(names, _)| names);
    let skip = if contents_state(steep, state) { 2 } else { 1 };
    names
        .split(',')
        .filter(|name| !name.is_empty())
        .map(str::to_string)
        .zip(steep.kids(state)[skip..].iter().copied())
        .collect()
}

/// `ObjectState.new(back_type:, ivars:, contents:)`, its ivars sorted by
/// name; the class itself where it holds nothing known
/// (`ivars.empty? ? back_type : ...` at every place one is built).
pub fn object_state(
    steep: &mut Steep,
    back_type: TypeId,
    contents: Option<TypeId>,
    mut ivars: Vec<(String, TypeId)>,
) -> TypeId {
    if ivars.is_empty() && contents.is_none() {
        return back_type;
    }
    ivars.sort_by(|a, b| a.0.cmp(&b.0));
    let names: Vec<&str> = ivars.iter().map(|(name, _)| name.as_str()).collect();
    let mut kids = vec![back_type];
    kids.extend(contents);
    kids.extend(ivars.iter().map(|(_, value)| *value));
    let flag = if contents.is_some() { 1 } else { 0 };
    let k = steep.k.object_state;
    steep.intern(k, &format!("{flag}|{}", names.join(",")), &kids)
}

/// `ObjectState#with_contents`.
pub fn with_contents(steep: &mut Steep, state: TypeId, contents: TypeId) -> TypeId {
    let atom = steep.types.text(steep.atom(state)).to_string();
    let ivars = atom
        .split_once('|')
        .map_or("", |(_, ivars)| ivars)
        .to_string();
    let mut kids = steep.kids(state).to_vec();
    if contents_state(steep, state) {
        kids[1] = contents;
    } else {
        kids.insert(1, contents);
    }
    let k = steep.k.object_state;
    steep.intern(k, &format!("1|{ivars}"), &kids)
}

/// `ObjectState#origin`: the `Aliases::Id` the state carries, written
/// after a `#` in its atom. Steep's `==` leaves it out (`equality_key`).
pub fn state_origin(steep: &Steep, state: TypeId) -> Option<String> {
    let atom = steep.types.text(steep.atom(state));
    atom.split_once('#').map(|(_, origin)| origin.to_string())
}

/// `ObjectState#with_origin`.
pub fn with_origin(steep: &mut Steep, state: TypeId, origin: Option<&str>) -> TypeId {
    let atom = steep.types.text(steep.atom(state)).to_string();
    let base = atom.split_once('#').map_or(atom.as_str(), |(base, _)| base);
    let atom = match origin {
        Some(origin) => format!("{base}#{origin}"),
        None => base.to_string(),
    };
    let kids = steep.kids(state).to_vec();
    let k = steep.k.object_state;
    steep.intern(k, &atom, &kids)
}

/// `ObjectState#with_ivars`: the same state, origin and contents kept,
/// holding `ivars`.
pub fn with_state_ivars(steep: &mut Steep, state: TypeId, ivars: Vec<(String, TypeId)>) -> TypeId {
    let back = steep.kids(state)[0];
    let contents = state_contents(steep, state);
    let origin = state_origin(steep, state);
    let rebuilt = object_state(steep, back, contents, ivars);
    if steep.kind(rebuilt) != steep.k.object_state {
        let k = steep.k.object_state;
        let empty = steep.intern(k, "0|", &[back]);
        return with_origin(steep, empty, origin.as_deref());
    }
    with_origin(steep, rebuilt, origin.as_deref())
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

//! `ObjectStates::KeyedMemo`: a hash's own method that stores under its key
//! what it holds nothing under yet, the keyed form of `@ivar ||= value`:
//!
//! ```ruby
//! class Fallbacks < Hash
//!   def [](locale) = super || store(locale, compute(locale))
//! end
//! ```
//!
//! The call answers what it stores, whether the key was filled or not: the
//! memo's read of its own entries adds nothing to its value, so it answers
//! `nil`. Also `KeyedMemo.settled?`, which `SettledMemo` reads.

use std::collections::BTreeSet;

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::construction::{sym, CallKind, Construction, Context};
use crate::constructor_bindings::canon::Sym;
use crate::constructor_bindings::Body;
use crate::method_effects::Effect;

const HASH: &str = "::Hash";

const DEFAULT_WRITERS: &[&str] = &["default=", "default_proc="];

/// `TypeInference::OutsideReads::OUTSIDE`.
const OUTSIDE: &[&str] = &["gvar", "nth_ref", "back_ref"];

/// What may be called on `self` without changing the hash's entries:
/// `CollectionReaders::METHODS`, the key queries but the stores, and
/// `raise`.
const READERS: &[&str] = &[
    "join",
    "size",
    "length",
    "empty?",
    "count",
    "include?",
    "intersect?",
    "+",
    "-",
    "&",
    "|",
    "to_set",
    "flatten",
    "uniq",
    "compact",
    "first",
    "last",
    "fetch",
    "[]",
    "key?",
    "has_key?",
    "member?",
    "keys",
    "raise",
    "fail",
];

/// `[instance, method]` pairs a walk has entered.
type Visiting = BTreeSet<(TypeId, String)>;

fn nodes(node: &Tree) -> impl Iterator<Item = &Tree> {
    node.children.iter().filter_map(|child| match child {
        Child::Node(node) => Some(node),
        _ => None,
    })
}

/// `OutsideReads.own_class?`: `self.class`.
fn own_class(node: &Tree) -> bool {
    node.kind == "send"
        && sym(node.children.get(1)).as_deref() == Some("class")
        && node.node(0).is_some_and(|r| r.kind == "self")
}

/// `KeyedMemo.same_node?`: the registry parses the file apart from the
/// check, so the same node is another tree there.
fn same_node(read: &Tree, node: &Tree) -> bool {
    let range = |tree: &Tree| {
        tree.loc
            .as_ref()
            .and_then(|l| l.expression)
            .map(|r| (r.begin, r.end))
    };
    read.kind == node.kind && range(read).is_some() && range(read) == range(node)
}

fn hash_method(call: Option<(CallKind, &[String])>, name: &str) -> bool {
    let Some((_, decl_names)) = call.filter(|(kind, _)| *kind == CallKind::Typed) else {
        return false;
    };
    let mut names: Vec<&str> = decl_names.iter().map(String::as_str).collect();
    names.sort_unstable();
    names.dedup();
    names == [format!("{HASH}#{name}").as_str()]
}

impl Construction<'_, '_> {
    fn receiver_of(&self, ty: TypeId) -> (String, bool) {
        let steep = &self.builder.factory.steep;
        (
            steep.types.text(steep.atom(ty)).to_string(),
            steep.kind(ty) == steep.k.singleton,
        )
    }

    /// `KeyedMemo.read_type`: `nil` where `node` is the memo's read of its
    /// own entries.
    pub(crate) fn keyed_memo_read_type(
        &mut self,
        ctx: &Context,
        node: &Tree,
        call: Option<(CallKind, &[String])>,
    ) -> Res<Option<TypeId>> {
        let Some(method_name) = ctx.method.as_ref().map(|m| m.name.clone()) else {
            return Ok(None);
        };
        let instance = ctx.self_type();
        if !self.is_kind(instance, |k| k.name_instance) || !self.keyed_hash_read(ctx, node, call)? {
            return Ok(None);
        }
        let class = self.atom_text(instance);
        let Some((_, body)) = self.resolved_body(&class, false, &method_name) else {
            return Ok(None);
        };
        let Some(nodes) = body.keyed_memo_nodes.clone() else {
            return Ok(None);
        };
        if !same_node(&nodes.0, node) || !self.keyed_memo_kept(ctx, instance, &method_name)? {
            return Ok(None);
        }
        Ok(Some(self.base_of(|k| k.nil)))
    }

    fn keyed_hash_read(
        &mut self,
        ctx: &Context,
        node: &Tree,
        call: Option<(CallKind, &[String])>,
    ) -> Res<bool> {
        match node.kind {
            "super" | "zsuper" => {
                if ctx.method.as_ref().is_none_or(|m| m.name != "[]") {
                    return Ok(false);
                }
                Ok(self.super_implemented_in(ctx)?.is_some_and(|owners| {
                    owners.iter().all(|owner| owner.as_deref() == Some(HASH))
                }))
            }
            "send" => Ok(hash_method(call, "[]")),
            _ => Ok(false),
        }
    }

    /// `KeyedMemo.effect`: a call of the memo reads its object.
    pub(crate) fn keyed_memo_effect(
        &mut self,
        ctx: &Context,
        instance: &str,
        singleton: bool,
        body: &Body,
    ) -> Res<Option<Effect>> {
        let instance = if singleton {
            let k = self.builder.factory.steep.k.singleton;
            self.builder.factory.steep.intern(k, instance, &[])
        } else {
            self.instance(instance)
        };
        Ok(self.keyed_memo_reads(ctx, instance, body)?.then(|| Effect {
            bindings: Default::default(),
            writes: BTreeSet::new(),
            reads_only: true,
            reader: None,
        }))
    }

    /// `KeyedMemo.kept?`.
    fn keyed_memo_kept(&mut self, ctx: &Context, instance: TypeId, method_name: &str) -> Res<bool> {
        let class = self.atom_text(instance);
        let Some((_, body)) = self.resolved_body(&class, false, method_name) else {
            return Ok(false);
        };
        Ok(body.keyed_memo.is_some()
            && self.keyed_memo_reads(ctx, instance, &body)?
            && self.without_default(&class)
            && self.built_by_memos(ctx, instance)?)
    }

    /// `KeyedMemo.read?`.
    fn keyed_memo_reads(&mut self, ctx: &Context, instance: TypeId, body: &Body) -> Res<bool> {
        let Some(nodes) = body.keyed_memo_nodes.clone() else {
            return Ok(false);
        };
        if !body.writes.is_empty() {
            return Ok(false);
        }
        let names: Vec<String> = body
            .self_sends
            .iter()
            .filter(|name| name.as_str() != "store")
            .map(|name| name.as_str().to_string())
            .collect();
        Ok(self.entries_left(ctx, instance, &names, &BTreeSet::new())?
            && self.keyed_settled(ctx, instance, &nodes.1)?)
    }

    /// `KeyedMemo.entries_left?`: no method of `names`, or one they call on
    /// `self`, writes the entries.
    fn entries_left(
        &mut self,
        ctx: &Context,
        instance: TypeId,
        names: &[String],
        visiting: &BTreeSet<String>,
    ) -> Res<bool> {
        let (class, singleton) = self.receiver_of(instance);
        for name in names {
            if visiting.contains(name) {
                continue;
            }
            let Some((_, callee)) = self.resolved_body(&class, singleton, name) else {
                if !(READERS.contains(&name.as_str())
                    || self.keyed_answers_from_arguments(ctx, instance, name)?)
                {
                    return Ok(false);
                }
                continue;
            };
            let mut deeper = visiting.clone();
            deeper.insert(name.clone());
            let sends: Vec<String> = callee
                .self_sends
                .iter()
                .map(|s| s.as_str().to_string())
                .collect();
            if !self.entries_left(ctx, instance, &sends, &deeper)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `LiteralIntrinsics.answers_from_arguments?`.
    fn keyed_answers_from_arguments(&mut self, ctx: &Context, ty: TypeId, name: &str) -> Res<bool> {
        let keys = self.method_keys(ctx, ty, name, true)?;
        Ok(keys.len() == 1 && self.self_independent(&keys[0]))
    }

    /// `KeyedMemo.without_default?`: a missing key reads `nil`.
    fn without_default(&mut self, class: &str) -> bool {
        let Some(bodies) = self.ancestor_bodies(class, Some(HASH)) else {
            return false;
        };
        bodies.iter().all(|(name, bodies)| {
            name.as_str() != "default"
                && bodies.iter().all(|body| {
                    body.as_ref().is_some_and(|body| {
                        !(name.as_str() == "initialize" && body.super_args.is_some())
                            && !body
                                .self_sends
                                .iter()
                                .any(|s| DEFAULT_WRITERS.contains(&s.as_str()))
                    })
                })
        })
    }

    /// `KeyedMemo.ancestor_bodies`: every body the instance's ancestors
    /// write, above `below`.
    fn ancestor_bodies(
        &mut self,
        class: &str,
        below: Option<&str>,
    ) -> Option<Vec<(Sym, Vec<Option<Body>>)>> {
        self.builder
            .factory
            .builder
            .build_instance(&class.into())
            .ok()?;
        let ancestors = self
            .builder
            .factory
            .builder
            .instance_ancestor_names(class)?;
        let bindings = self.bindings.borrow();
        let mut found = Vec::new();
        for ancestor in ancestors
            .iter()
            .take_while(|a| below.is_none_or(|b| a.as_ref() != b))
        {
            for (name, bodies) in bindings.methods_of(ancestor).into_iter().flatten() {
                found.push((name.clone(), bodies.clone()));
            }
        }
        Some(found)
    }

    /// `KeyedMemo.built_by_memos?`: every `Klass.new` is the one of a memo
    /// the project follows.
    fn built_by_memos(&mut self, ctx: &Context, instance: TypeId) -> Res<bool> {
        let mut calls = Vec::new();
        for name in ["new", "allocate"] {
            let found = self.bindings.borrow().calls_of(name).to_vec();
            for call in found {
                if self.builds(&call, instance)?
                    && !self.inside_unreached(ctx, &call, &BTreeSet::new())?
                {
                    calls.push(call);
                }
            }
        }
        if calls.is_empty() {
            return Ok(false);
        }
        for call in calls {
            let owner = call.owner.clone().unwrap_or_default();
            if call.kind.as_ref().is_some_and(|k| k.as_str() == "escape")
                || call.called.as_ref().is_none_or(|c| c.as_str() != "new")
                || call.at.is_none()
                || call.singleton != Some(true)
                || owner.is_empty()
            {
                return Ok(false);
            }
            let Some(enclosing) = call.enclosing.clone() else {
                return Ok(false);
            };
            let tracked = self.tracked(
                ctx,
                &format!("::{owner}"),
                enclosing.as_str(),
                instance,
                None,
            )?;
            if !tracked.is_some_and(|(_, _, wrapped)| !wrapped) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `KeyedMemo.builds?`: a call of `new` may build an object of
    /// `instance`'s class: one of a class that descends from it, made on it
    /// or, bare, in it. A receiver typed `untyped` is taken as none of them.
    fn builds(&mut self, call: &crate::constructor_bindings::Use, instance: TypeId) -> Res<bool> {
        if call.kind.as_ref().is_some_and(|k| k.as_str() == "escape") {
            return Ok(true);
        }
        let classes: Vec<String> = match &call.at {
            Some(site) => {
                let Some(ty) = self
                    .specializations
                    .receiver_type(site, &mut self.builder.factory)?
                else {
                    return Ok(true);
                };
                if self.used_as_untyped(ty) {
                    return Ok(false);
                }
                let steep = &self.builder.factory.steep;
                let members = if steep.kind(ty) == steep.k.union {
                    steep.kids(ty).to_vec()
                } else {
                    vec![ty]
                };
                let mut classes = Vec::new();
                for member in members {
                    if steep.kind(member) != steep.k.singleton {
                        return Ok(true);
                    }
                    classes.push(steep.types.text(steep.atom(member)).to_string());
                }
                classes
            }
            None => {
                let owner = call.owner.clone().unwrap_or_default();
                if owner.is_empty() {
                    return Ok(true);
                }
                vec![format!("::{owner}")]
            }
        };
        let ancestor = self.atom_text(instance);
        Ok(classes
            .iter()
            .any(|name| self.keyed_descends(name, &ancestor)))
    }

    fn keyed_descends(&mut self, name: &str, ancestor: &str) -> bool {
        let builder = &mut self.builder.factory.builder;
        if builder.build_instance(&name.into()).is_err() {
            return true;
        }
        builder
            .instance_ancestor_names(name)
            .is_none_or(|ancestors| ancestors.iter().any(|a| a.as_ref() == ancestor))
    }

    /// `KeyedMemo.settled?`: what `value` reads stays as it was once the
    /// object is built.
    pub(crate) fn keyed_settled(
        &mut self,
        ctx: &Context,
        instance: TypeId,
        value: &Tree,
    ) -> Res<bool> {
        let mut ivars = BTreeSet::new();
        if !self.reads_settled(ctx, instance, value, &mut ivars, &Visiting::new())? {
            return Ok(false);
        }
        let building = self.building_methods(ctx, instance)?;
        let class = self.atom_text(instance);
        for ivar in ivars {
            if !self.written_while_built(ctx, &class, &ivar, &building)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn reads_settled(
        &mut self,
        ctx: &Context,
        instance: TypeId,
        node: &Tree,
        ivars: &mut BTreeSet<String>,
        visiting: &Visiting,
    ) -> Res<bool> {
        if OUTSIDE.contains(&node.kind) || matches!(node.kind, "const" | "cvar") {
            return Ok(false);
        }
        if node.kind == "send" && node.node(0).is_some_and(own_class) {
            let name = sym(node.children.get(1)).ok_or("method name")?;
            if !self.own_class_settled(ctx, instance, &name, visiting)? {
                return Ok(false);
            }
            for argument in nodes(node).skip(1) {
                if !self.reads_settled(ctx, instance, argument, ivars, visiting)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        if own_class(node) {
            return Ok(false);
        }
        if node.kind == "ivar" {
            ivars.extend(sym(node.children.first()));
        }
        if node.kind == "send" && node.node(0).is_none_or(|r| r.kind == "self") {
            let name = sym(node.children.get(1)).ok_or("method name")?;
            if !self.method_settled(ctx, instance, &name, ivars, visiting)? {
                return Ok(false);
            }
        }
        for child in nodes(node) {
            if !self.reads_settled(ctx, instance, child, ivars, visiting)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn method_settled(
        &mut self,
        ctx: &Context,
        instance: TypeId,
        method_name: &str,
        ivars: &mut BTreeSet<String>,
        visiting: &Visiting,
    ) -> Res<bool> {
        if visiting.contains(&(instance, method_name.to_string())) {
            return Ok(true);
        }
        let (class, singleton) = self.receiver_of(instance);
        if method_name == "new" && singleton {
            return self.built_settled(ctx, &class, visiting);
        }
        let Some((_, body)) = self.resolved_body(&class, singleton, method_name) else {
            return self.keyed_answers_from_arguments(ctx, instance, method_name);
        };
        if body.outside_state || body.super_args.is_some() || !self.outside_settled(&body) {
            return Ok(false);
        }
        let mut visiting = visiting.clone();
        visiting.insert((instance, method_name.to_string()));
        ivars.extend(
            body.ivars
                .iter()
                .flatten()
                .map(|ivar| ivar.as_str().to_string()),
        );
        ivars.extend(body.returns.iter().map(|ivar| ivar.as_str().to_string()));
        for (names, name) in &body.const_sends {
            if !self.class_method_settled(ctx, names, name.as_str(), &visiting)? {
                return Ok(false);
            }
        }
        for name in &body.own_class_sends {
            if !self.own_class_settled(ctx, instance, name.as_str(), &visiting)? {
                return Ok(false);
            }
        }
        for name in body
            .self_sends
            .iter()
            .filter(|name| name.as_str() != "class")
        {
            if !self.method_settled(ctx, instance, name.as_str(), ivars, &visiting)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `KeyedMemo.outside_settled?`: a constant naming a class or module
    /// names it for good, and a class variable stays as it is where no
    /// method that may assign it is called.
    fn outside_settled(&mut self, body: &Body) -> bool {
        if !body
            .const_reads
            .iter()
            .all(|names| self.module_named(names).is_some())
        {
            return false;
        }
        let bindings = self.bindings.borrow();
        bindings
            .cvar_writes_of(Some(&body.cvars))
            .iter()
            .all(|(_, writer, memo)| {
                *memo
                    || writer
                        .as_ref()
                        .is_none_or(|w| bindings.uses_of(w.as_str()).is_empty())
            })
    }

    fn class_method_settled(
        &mut self,
        ctx: &Context,
        names: &[String],
        method_name: &str,
        visiting: &Visiting,
    ) -> Res<bool> {
        let Some(singleton) = self.module_named(names) else {
            return Ok(false);
        };
        self.singleton_settled(ctx, singleton, method_name, visiting)
    }

    /// `KeyedMemo.built_settled?`: a `new` answers an object of its own,
    /// holding what its `initialize` chain sets from the arguments.
    fn built_settled(&mut self, ctx: &Context, class: &str, visiting: &Visiting) -> Res<bool> {
        let instance = self.instance(class);
        let Some(chain) = self.initialize_chain(class) else {
            return Ok(false);
        };
        for (_, body) in chain {
            let Some(body) = body else { return Ok(false) };
            if body.outside_state || !self.outside_settled(&body) {
                return Ok(false);
            }
            for name in &body.self_sends {
                if !self.method_settled(
                    ctx,
                    instance,
                    name.as_str(),
                    &mut BTreeSet::new(),
                    visiting,
                )? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn singleton_settled(
        &mut self,
        ctx: &Context,
        singleton: TypeId,
        method_name: &str,
        visiting: &Visiting,
    ) -> Res<bool> {
        let mut class_ivars = BTreeSet::new();
        Ok(
            self.method_settled(ctx, singleton, method_name, &mut class_ivars, visiting)?
                && class_ivars.is_empty(),
        )
    }

    /// `KeyedMemo.own_class_settled?`: `self.class.m(…)` runs the `m` of
    /// whichever class the object is, so no class below `instance` may
    /// define its own.
    fn own_class_settled(
        &mut self,
        ctx: &Context,
        instance: TypeId,
        method_name: &str,
        visiting: &Visiting,
    ) -> Res<bool> {
        if !self.is_kind(instance, |k| k.name_instance) {
            return Ok(false);
        }
        let class = self.atom_text(instance);
        let owners = self.bindings.borrow().owners_of(&Sym::new(method_name));
        for (owner, singleton) in owners {
            let name = format!("::{owner}");
            if singleton && name != class && self.keyed_descends(&name, &class) {
                return Ok(false);
            }
        }
        let k = self.builder.factory.steep.k.singleton;
        let singleton = self.builder.factory.steep.intern(k, &class, &[]);
        self.singleton_settled(ctx, singleton, method_name, visiting)
    }

    /// `KeyedMemo.module_named`: the class object the first of `names`
    /// that names a constant resolves to, none where that one is a value.
    fn module_named(&mut self, names: &[String]) -> Option<TypeId> {
        let env = self.builder.factory.builder.env();
        for name in names {
            let type_name = format!("::{name}");
            let module = env.contains_class(&type_name) || env.alias_target(&type_name).is_some();
            if !module && env.constant(&type_name).is_none() {
                continue;
            }
            let normalized = if module {
                env.normalize_module_name(&type_name)
            } else {
                None
            };
            let normalized = normalized?;
            let k = self.builder.factory.steep.k.singleton;
            return Some(self.builder.factory.steep.intern(k, &normalized, &[]));
        }
        None
    }

    /// `KeyedMemo.building_methods`: `initialize`, and each method only
    /// ever called on `self` while one of these runs.
    fn building_methods(&mut self, ctx: &Context, instance: TypeId) -> Res<BTreeSet<String>> {
        let mut building: BTreeSet<String> = ["initialize".to_string()].into();
        let class = self.atom_text(instance);
        let names: Vec<String> = self
            .bindings
            .borrow()
            .keyed_memo_names()
            .into_iter()
            .map(|name| name.as_str().to_string())
            .filter(|name| name != "new" && name != "allocate")
            .collect();
        loop {
            let mut grown = Vec::new();
            for name in &names {
                if building.contains(name) {
                    continue;
                }
                let mut all = true;
                for call in self.calls_on(ctx, name, &class, false)?.iter() {
                    let owner = call.owner.clone().unwrap_or_default();
                    let related = self.related_classes(&owner);
                    let literal = self
                        .bindings
                        .borrow()
                        .literal_receiver_related(&call, &|c: &str| related.contains(c));
                    let inside = call.kind.as_ref().is_none_or(|k| k.as_str() != "escape")
                        && call.at.is_none()
                        && call.singleton == Some(false)
                        && call
                            .enclosing
                            .as_ref()
                            .is_some_and(|e| building.contains(e.as_str()));
                    if !(literal || inside) {
                        all = false;
                        break;
                    }
                }
                if all {
                    grown.push(name.clone());
                }
            }
            if grown.is_empty() {
                return Ok(building);
            }
            building.extend(grown);
        }
    }

    fn written_while_built(
        &mut self,
        ctx: &Context,
        class: &str,
        ivar: &str,
        building: &BTreeSet<String>,
    ) -> Res<bool> {
        let Some(bodies) = self.ancestor_bodies(class, None) else {
            return Ok(false);
        };
        for (name, bodies) in bodies {
            if building.contains(name.as_str()) {
                continue;
            }
            for body in bodies {
                let Some(body) = body else { return Ok(false) };
                if body.writes.contains(&Sym::new(ivar))
                    || !self.keyed_reads_only(ctx, class, ivar, &body, name.as_str())?
                {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// `KeyedMemo.unchangeable?`: values no call changes, including a
    /// type that says nothing about which value it is.
    fn unchangeable(&self, ty: TypeId) -> bool {
        const UNCHANGEABLE: &[&str] = &[
            "::Symbol",
            "::Integer",
            "::Float",
            "::NilClass",
            "::TrueClass",
            "::FalseClass",
        ];
        let steep = &self.builder.factory.steep;
        if steep.kind(ty) == steep.k.union {
            return steep
                .kids(ty)
                .iter()
                .all(|&member| self.unchangeable(member));
        }
        self.fixed(ty)
            || (steep.kind(ty) == steep.k.name_instance
                && UNCHANGEABLE.contains(&steep.types.text(steep.atom(ty))))
    }

    fn keyed_reads_only(
        &mut self,
        ctx: &Context,
        class: &str,
        ivar: &str,
        body: &Body,
        name: &str,
    ) -> Res<bool> {
        let Some(uses) = body.ivar_uses.get(&Sym::new(ivar)).cloned() else {
            return Ok(true);
        };
        let held = self
            .builder
            .factory
            .builder
            .build_instance(&class.into())
            .ok()
            .and_then(|definition| {
                definition
                    .variable_types()
                    .into_iter()
                    .find(|(tag, held, _)| *tag == "IV" && held.as_ref() == ivar)
                    .map(|(_, _, ty)| ty)
            });
        if let Some(held) = held {
            let held = self.builder.factory.ty(held);
            if self.unchangeable(held) {
                return Ok(true);
            }
        }
        self.reads_ivar(
            ctx,
            class,
            ivar,
            &uses,
            &[(class.to_string(), name.to_string())],
        )
    }

    /// The implementing class of each def of the method a `super` in the
    /// current method runs.
    fn super_implemented_in(&mut self, ctx: &Context) -> Res<Option<Vec<Option<String>>>> {
        let Some(Some(overloads)) = self.super_overloads(ctx)? else {
            return Ok(None);
        };
        Ok(Some(
            overloads
                .iter()
                .flat_map(|overload| {
                    overload
                        .defs
                        .iter()
                        .map(|def| def.implemented_in.as_ref().map(|n| n.to_string()))
                })
                .collect(),
        ))
    }
}

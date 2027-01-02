//! What an ivar of an object holds, by what the object holds for good.
//! `@records` is declared as the union of what every `Relation` stores in
//! it; on one whose `@model` is `Comment`, and stays `Comment`, each method
//! that writes `@records` writes what its body does for `Comment`. A body
//! checked under such a receiver reads the ivar as the union of those writes.

use std::collections::BTreeSet;

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::arguments::{Arguments, Ivars};
use crate::construction::{sym, Construction, Context};
use crate::constructor_bindings::{Body, Use};
use crate::iface::MethodType;
use crate::local_assignments::each_node;
use crate::specializations::Value;

/// The core methods that put an element in the array or hash they are
/// called on.
const ELEMENT_WRITERS: &[&str] = &[
    "<<",
    "[]=",
    "append",
    "collect!",
    "concat",
    "fill",
    "insert",
    "map!",
    "merge!",
    "prepend",
    "push",
    "replace",
    "store",
    "transform_keys!",
    "transform_values!",
    "unshift",
    "update",
];

/// The ones a body's own writes are followed through (`element_written`),
/// as `hash[key] = value` and `hash[key] ||= value` are written.
const FOLLOWED_WRITERS: &[&str] = &["[]=", "[]"];

/// A method that stores in an ivar, or under a key of the hash it holds: the body's key, its class and its name.
struct Writer {
    key: String,
    owner: String,
    name: String,
}

impl Construction<'_, '_> {
    /// `ctx`, where a body checked under `arguments` starts, with each ivar
    /// it reads declared as what an object holding those ivars keeps in it,
    /// one of them still holding what it does at the start.
    pub(crate) fn ivars_by_state(
        &mut self,
        ctx: Context,
        arguments: &Arguments,
        def_node: &Tree,
    ) -> Res<Context> {
        let steep = &self.builder.factory.steep;
        if arguments.self_ivars.is_empty() || steep.kind(ctx.self_type()) != steep.k.name_instance {
            return Ok(ctx);
        }
        let instance = steep.types.text(steep.atom(ctx.self_type())).to_string();
        let read: Vec<(String, TypeId)> = ivars_read(def_node)
            .into_iter()
            .filter_map(|ivar| {
                let declared = ctx.env.declared_ivar(&ivar)?;
                self.narrowable(declared).then_some((ivar, declared))
            })
            .collect();
        if read.is_empty() {
            return Ok(ctx);
        }
        let mut lasting = Vec::new();
        for (ivar, ty) in &arguments.self_ivars {
            if self.fixed(*ty) && self.never_rewritten(&ctx, &instance, ivar)? {
                lasting.push((ivar.clone(), *ty));
            }
        }
        if lasting.is_empty() {
            return Ok(ctx);
        }
        let mut narrowed = Vec::new();
        for (ivar, declared) in read {
            if let Some(ty) = self.kept_under(&ctx, &instance, &ivar, declared, &lasting)? {
                narrowed.push((ivar, ty));
            }
        }
        if narrowed.is_empty() {
            return Ok(ctx);
        }
        let env = ctx.env.redeclare_ivars(&narrowed);
        let facts: Vec<(String, TypeId)> = narrowed
            .iter()
            .filter_map(|(ivar, _)| {
                let held = ctx.env.name(ivar)?;
                (ctx.env.declared_ivar(ivar) != Some(held)).then(|| (ivar.clone(), held))
            })
            .collect();
        let ctx = ctx.with_env(env);
        let (mut held, facts): (Vec<_>, Vec<_>) = facts
            .into_iter()
            .partition(|(ivar, _)| arguments.self_ivars.iter().any(|(known, _)| known == ivar));
        held.extend(self.facts_by_state(&ctx, facts)?);
        let env = ctx.env.refine_types(&[], &held, &[]);
        Ok(ctx.with_env(env))
    }

    /// `facts`, what a postcondition says each ivar holds for any object,
    /// as what it says of this one: the arms of the ivar's type here that
    /// the fact leaves.
    pub(crate) fn facts_by_state(
        &mut self,
        ctx: &Context,
        facts: Vec<(String, TypeId)>,
    ) -> Res<Vec<(String, TypeId)>> {
        let mut known = Vec::new();
        for (ivar, fact) in facts {
            let declared = ctx
                .env
                .declared_ivar(&ivar)
                .filter(|_| ctx.env.declared_by_state.contains(&ivar));
            let Some(declared) = declared else {
                known.push((ivar, fact));
                continue;
            };
            let steep = &self.builder.factory.steep;
            let arms = if steep.kind(declared) == steep.k.union {
                steep.kids(declared).to_vec()
            } else {
                vec![declared]
            };
            let mut left = Vec::new();
            for arm in arms {
                if self.check_relation(ctx, arm, fact)?.success() {
                    left.push(arm);
                }
            }
            let ty = if left.is_empty() {
                fact
            } else {
                self.builder.factory.steep.union(&left)
            };
            known.push((ivar, ty));
        }
        Ok(known)
    }

    /// Whether knowing the object could say more of an ivar than `declared`:
    /// it is open, or it or what it holds is one of several classes.
    fn narrowable(&self, declared: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(declared);
        if kind == steep.k.any {
            return true;
        }
        let parts = steep.kids(declared);
        if kind == steep.k.union {
            let classes = parts.iter().filter(|&&arm| !self.fixed(arm)).count();
            return classes > 1 || parts.iter().any(|&arm| self.narrowable(arm));
        }
        kind == steep.k.name_instance && parts.iter().any(|&part| self.narrowable(part))
    }

    /// The union of what `ivar`'s writers store in it on an object holding
    /// `lasting`, where that is narrower than `declared`.
    fn kept_under(
        &mut self,
        ctx: &Context,
        instance: &str,
        ivar: &str,
        declared: TypeId,
        lasting: &Ivars,
    ) -> Res<Option<TypeId>> {
        let Some(writers) = self.ivar_writers(ctx, instance, ivar)? else {
            return Ok(None);
        };
        let nil = self.base_of(|k| k.nil);
        let mut written = Vec::new();
        for writer in writers {
            let Some(mut arguments) = self.any_call_of(&writer)? else {
                return Ok(None);
            };
            arguments.self_ivars = lasting.clone();
            let exit =
                self.specializations
                    .exit_ivars(self.builder, &writer.key, &arguments, true)?;
            let Some(writes) = exit.and_then(|exit| exit.writes) else {
                return Ok(None);
            };
            match writes.iter().find(|(name, _)| name == ivar) {
                Some((_, Value::Type(ty))) => written.push(*ty),
                Some((_, Value::Unrepresentable)) => return Ok(None),
                None => {}
            }
        }
        if written.is_empty() {
            return Ok(None);
        }
        let mut written = self.merged_hashes(written);
        let steep = &mut self.builder.factory.steep;
        if steep.kind(declared) == steep.k.union && steep.kids(declared).contains(&nil) {
            written.push(nil);
        }
        let kept = steep.union(&written);
        if steep.same(kept, declared) || steep.mentions_untyped(kept) || steep.mentions_self(kept) {
            return Ok(None);
        }
        let narrower = self.check_relation(ctx, kept, declared)?.success();
        Ok(narrower.then_some(kept))
    }

    /// `written`, the hashes among them as the one the ivar holds.
    fn merged_hashes(&mut self, written: Vec<TypeId>) -> Vec<TypeId> {
        let steep = &mut self.builder.factory.steep;
        let (mut keys, mut values, mut kept) = (Vec::new(), Vec::new(), Vec::new());
        let mut pending = written.clone();
        while let Some(ty) = pending.pop() {
            let kind = steep.kind(ty);
            if kind == steep.k.union {
                pending.extend(steep.kids(ty));
            } else if kind == steep.k.name_instance && steep.types.text(steep.atom(ty)) == "::Hash"
            {
                keys.push(steep.kids(ty)[0]);
                values.push(steep.kids(ty)[1]);
            } else if kind != steep.k.record || !steep.kids(ty).is_empty() {
                kept.push(ty);
            }
        }
        if keys.is_empty() {
            return written;
        }
        let hash = [steep.union(&keys), steep.union(&values)];
        kept.push(steep.intern(steep.k.name_instance, "::Hash", &hash));
        kept
    }

    /// Every method that stores in `ivar` on an `instance` the project runs,
    /// `None` where one is not read, or where an element may be put in what
    /// the ivar holds.
    fn ivar_writers(
        &mut self,
        ctx: &Context,
        instance: &str,
        ivar: &str,
    ) -> Res<Option<Vec<Writer>>> {
        let Some(ancestors) = self.builder.factory.builder.ancestor_chain(instance, false) else {
            return Ok(None);
        };
        let mut classes: Vec<String> = ancestors
            .into_iter()
            .map(|(name, _)| name.to_string())
            .collect();
        classes.extend(
            self.descendants
                .primary_subclasses(instance)
                .iter()
                .map(|name| name.to_string()),
        );
        let mut writers = Vec::new();
        for class in classes {
            let bodies = self.bindings.borrow().possible_bodies(&class);
            let assigning = self.postconditions.may_write_methods(&class, ivar);
            if assigning
                .iter()
                .any(|name| !bodies.iter().any(|(known, _)| known.as_str() == name))
            {
                return Ok(None);
            }
            for (name, bodies) in bodies {
                let may_write = assigning.contains(name.as_str());
                let touches = |body: &Option<Body>| match body {
                    Some(body) => touched(body, ivar),
                    None => may_write,
                };
                if !bodies.iter().any(touches) || !self.may_run(name.as_str()) {
                    continue;
                }
                let [Some(body)] = bodies.as_slice() else {
                    return Ok(None);
                };
                if self.may_put_element(ctx, instance, ivar, name.as_str(), body)? {
                    return Ok(None);
                }
                let keyed = body
                    .ivar_uses
                    .iter()
                    .filter(|(used, _)| used.as_str() == ivar)
                    .any(|(_, uses)| uses.iter().any(follows_element));
                if keyed || body.writes.iter().any(|written| written.as_str() == ivar) {
                    writers.push(Writer {
                        key: format!("{}#{}", class.trim_start_matches("::"), name.as_str()),
                        owner: class.clone(),
                        name: name.as_str().to_string(),
                    });
                }
            }
        }
        Ok(Some(writers))
    }

    fn may_put_element(
        &mut self,
        ctx: &Context,
        instance: &str,
        ivar: &str,
        name: &str,
        body: &Body,
    ) -> Res<bool> {
        let own = body
            .ivar_uses
            .iter()
            .filter(|(used, _)| used.as_str() == ivar)
            .flat_map(|(_, uses)| uses);
        if own
            .into_iter()
            .any(|usage| puts_element(usage) && !follows_element(usage))
        {
            return Ok(true);
        }
        let let_out = body
            .returns
            .iter()
            .chain(&body.handed)
            .any(|name| name.as_str() == ivar);
        if !let_out {
            return Ok(false);
        }
        if !self.bindings.borrow().used_name(name) {
            return Ok(true);
        }
        Ok(self
            .uses_on(ctx, name, instance, false)?
            .iter()
            .any(puts_element))
    }

    /// A call of `writer` passing what its parameters are declared to take.
    fn any_call_of(&mut self, writer: &Writer) -> Res<Option<Arguments>> {
        let definition = self
            .builder
            .factory
            .builder
            .build_instance(&writer.owner.as_str().into())?;
        let Some(method_type) = self.definition_method_type(&definition, &writer.name) else {
            return Ok(None);
        };
        let Some(mut arguments) = self.declared_arguments(&method_type) else {
            return Ok(None);
        };
        if method_type.block.is_some() {
            arguments.block_return = Some(self.base_of(|k| k.any));
        }
        Ok(Some(arguments))
    }

    fn declared_arguments(&self, method_type: &MethodType) -> Option<Arguments> {
        let params = method_type.function.params.as_ref()?;
        if params.keywords.rest.is_some()
            || params
                .positionals
                .iter()
                .any(|(pos, _)| matches!(pos, crate::iface::Pos::Rest))
        {
            return None;
        }
        let steep = &self.builder.factory.steep;
        Some(Arguments {
            positionals: params.positionals.iter().map(|(_, ty)| *ty).collect(),
            keywords: params
                .keywords
                .requireds
                .iter()
                .chain(&params.keywords.optionals)
                .map(|(name, ty)| (steep.types.text(*name).to_string(), *ty))
                .collect(),
            ..Arguments::default()
        })
    }

    /// `{}` or `[]`: what is declared types a literal with no element, which
    /// holds none.
    fn empty_collection(&mut self, value: &Tree) -> Option<TypeId> {
        if !value.children.is_empty() {
            return None;
        }
        let steep = &mut self.builder.factory.steep;
        let kind = match value.kind {
            "hash" => steep.k.record,
            "array" => steep.k.tuple,
            _ => return None,
        };
        Some(steep.intern(kind, "", &[]))
    }

    /// What the body `def_node` stores in each ivar it assigns, whatever
    /// else the object goes through; `None` where one is assigned a value
    /// the check does not type.
    pub(crate) fn ivars_written(
        &mut self,
        ctx: &Context,
        def_node: &Tree,
    ) -> Res<Option<Vec<(String, Value)>>> {
        let Some(body) = crate::exits::pair_body(def_node) else {
            return Ok(Some(Vec::new()));
        };
        let mut stores = Vec::new();
        each_store(body, &mut |store| stores.push(store));
        let mut assigned: Vec<(String, TypeId)> = Vec::new();
        let mut untyped = false;
        for store in stores {
            if self.flow_dead(store.value) {
                continue;
            }
            let empty = self.empty_collection(store.value);
            let typing = self.typing.borrow();
            let key = store.key.map(|key| typing.type_of(key));
            let value = empty.or_else(|| typing.type_of(store.value));
            drop(typing);
            match (key, value) {
                (None, Some(value)) => assigned.push((store.ivar, value)),
                (Some(Some(key)), Some(value)) => {
                    let steep = &mut self.builder.factory.steep;
                    let hash = steep.intern(steep.k.name_instance, "::Hash", &[key, value]);
                    assigned.push((store.ivar, hash));
                }
                _ => untyped = true,
            }
        }
        if untyped {
            return Ok(None);
        }
        let mut written: Vec<(String, Vec<TypeId>)> = Vec::new();
        for (name, ty) in assigned {
            let ty = self.settled(ctx, ty)?;
            match written.iter_mut().find(|(known, _)| *known == name) {
                Some((_, types)) => types.push(ty),
                None => written.push((name, vec![ty])),
            }
        }
        let steep = &mut self.builder.factory.steep;
        Ok(Some(
            written
                .into_iter()
                .map(|(name, types)| (name, Value::Type(steep.union(&types))))
                .collect(),
        ))
    }
}

fn touched(body: &Body, ivar: &str) -> bool {
    body.writes.iter().any(|name| name.as_str() == ivar)
        || body.handed.iter().any(|name| name.as_str() == ivar)
        || body.ivar_uses.keys().any(|name| name.as_str() == ivar)
        || body
            .returns
            .as_ref()
            .is_some_and(|name| name.as_str() == ivar)
}

/// Whether an element may be put in the value used: by a call of its own,
/// or by the method it is an argument of.
fn puts_element(usage: &Use) -> bool {
    usage.handed_to.is_some()
        || usage
            .called
            .as_ref()
            .is_some_and(|called| ELEMENT_WRITERS.contains(&called.as_str()))
}

/// Whether the use is one of a body's own that may store under a key.
fn follows_element(usage: &Use) -> bool {
    usage.handed_to.is_none()
        && usage
            .called
            .as_ref()
            .is_some_and(|called| FOLLOWED_WRITERS.contains(&called.as_str()))
}

fn ivars_read(def_node: &Tree) -> BTreeSet<String> {
    let mut read = BTreeSet::new();
    if let Some(body) = crate::exits::pair_body(def_node) {
        each_node(body, &mut |node| {
            if node.kind == "ivar" {
                read.extend(sym(node.children.first()));
            }
        });
    }
    read
}

/// A value a body stores in an ivar, or under a key of the hash it holds.
struct Store<'t> {
    ivar: String,
    key: Option<&'t Tree>,
    value: &'t Tree,
}

/// Each store `node` makes outside a nested `def`. What `||=` and `&&=`
/// store is their right side; the value another operator computes is the
/// whole assignment's, and a target of a multiple assignment stands for
/// its own.
fn each_store<'t>(node: &'t Tree, found: &mut dyn FnMut(Store<'t>)) {
    if matches!(node.kind, "def" | "defs" | "class" | "module" | "sclass") {
        return;
    }
    let target = match node.kind {
        "or_asgn" | "and_asgn" => node.node(0).zip(node.node(1)),
        "op_asgn" => node.node(0).map(|target| (target, node)),
        "ivasgn" => Some((node, node.node(1).unwrap_or(node))),
        "send" => stored_by_key(node)
            .then(|| node.node(3).map(|value| (node, value)))
            .flatten(),
        _ => None,
    };
    if let Some((target, value)) = target {
        if target.kind == "ivasgn" {
            if let Some(ivar) = sym(target.children.first()) {
                found(Store {
                    ivar,
                    key: None,
                    value,
                });
            }
        } else if target.kind == "send" {
            let held = target.node(0).filter(|receiver| receiver.kind == "ivar");
            if let Some(ivar) = held.and_then(|held| sym(held.children.first())) {
                found(Store {
                    ivar,
                    key: target.node(2),
                    value,
                });
            }
        }
    }
    let assigns = matches!(node.kind, "or_asgn" | "and_asgn" | "op_asgn");
    for (index, child) in node.children.iter().enumerate() {
        if let Child::Node(child) = child {
            if !(assigns && index == 0) {
                each_store(child, found);
            }
        }
    }
}

fn stored_by_key(node: &Tree) -> bool {
    sym(node.children.get(1)).as_deref() == Some("[]=") && node.children.len() == 4
}

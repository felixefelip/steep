//! `Specializations::Receivers`: the type the checker gave the receiver of
//! each call naming a reader, by the call's site.

use std::collections::BTreeSet;

use indexmap::IndexMap;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::construction::{sym, Construction};
use crate::constructor_bindings::SourceText;
use crate::type_text::to_s;
use crate::types::{Steep, Substitution};

/// What `collect` found: each site's receiver type as RBS, `None` where the
/// checker did not type it or RBS cannot spell it.
pub type Found = IndexMap<String, Option<String>>;

const SENDS: &[&str] = &["send", "csend"];
const LAMBDA_BODIES: &[&str] = &["block", "numblock", "itblock"];
/// `ClassMemoAnalyzer::METHOD_OBJECTS`.
const METHOD_OBJECTS: &[&str] = &["method", "public_method"];
const UNTYPED: &str = "untyped";

/// `Receivers.collect`: each call in `node` naming one of `names`, and each
/// whose block makes one, with the receiver's type as RBS: on `self`, the
/// type `self` has where the call is made (`call`, which a call with a block
/// is recorded on). A site the checker typed but RBS cannot spell is kept in
/// `unwritten`.
pub fn collect(
    c: &mut Construction,
    node: &Tree,
    names: &BTreeSet<String>,
    unwritten: &mut IndexMap<String, String>,
) -> Found {
    let text = SourceText::new(&c.source.path, c.source.code);
    let mut found = Found::new();
    visit(c, &text, node, node, names, unwritten, &mut found);
    found
}

fn visit(
    c: &mut Construction,
    text: &SourceText,
    node: &Tree,
    call: &Tree,
    names: &BTreeSet<String>,
    unwritten: &mut IndexMap<String, String>,
    found: &mut Found,
) {
    if SENDS.contains(&node.kind)
        && (sym(node.children.get(1)).is_some_and(|name| names.contains(&name))
            || method_object(node, names))
    {
        if let Some(site) = text.site(node) {
            let written = receiver_written(c, node.node(0), call, &site, unwritten);
            found.insert(site, written);
        }
    }
    if LAMBDA_BODIES.contains(&node.kind) {
        if let Some(send) = node.node(0).filter(|send| SENDS.contains(&send.kind)) {
            if names_any(node.children.iter().skip(1), names) {
                if let Some(site) = text.site(send) {
                    let written = receiver_written(c, send.node(0), node, &site, unwritten);
                    found.insert(site, written);
                }
            }
        }
    }
    for (index, child) in node.children.iter().enumerate() {
        let Child::Node(child) = child else { continue };
        let call = if LAMBDA_BODIES.contains(&node.kind) && index == 0 {
            node
        } else {
            child
        };
        visit(c, text, child, call, names, unwritten, found);
    }
}

fn method_object(node: &Tree, names: &BTreeSet<String>) -> bool {
    sym(node.children.get(1)).is_some_and(|name| METHOD_OBJECTS.contains(&name.as_str()))
        && node.node(2).is_some_and(|name| {
            matches!(name.kind, "sym" | "str")
                && match name.children.first() {
                    Some(Child::Sym(value)) | Some(Child::Str(value)) => {
                        names.contains(String::from_utf8_lossy(value).as_ref())
                    }
                    _ => false,
                }
        })
}

fn names_any<'t>(nodes: impl Iterator<Item = &'t Child>, names: &BTreeSet<String>) -> bool {
    nodes.into_iter().any(|child| {
        let Child::Node(node) = child else {
            return false;
        };
        (SENDS.contains(&node.kind)
            && sym(node.children.get(1)).is_some_and(|name| names.contains(&name)))
            || names_any(node.children.iter(), names)
    })
}

fn receiver_written(
    c: &mut Construction,
    receiver: Option<&Tree>,
    call: &Tree,
    site: &str,
    unwritten: &mut IndexMap<String, String>,
) -> Option<String> {
    let typing = c.typing.borrow();
    let self_type = typing.facts_of(call).map(|facts| facts.self_type);
    let ty = match receiver {
        None => self_type,
        Some(receiver) if receiver.kind == "self" => self_type,
        Some(receiver) => typing.type_of(receiver),
    }?;
    drop(typing);
    let steep = &mut c.builder.factory.steep;
    let written = written(steep, ty, self_type);
    if written.is_none() {
        unwritten.insert(site.to_string(), to_s(steep, ty));
    }
    written
}

fn written(steep: &mut Steep, ty: TypeId, self_type: Option<TypeId>) -> Option<String> {
    let ty = readable(steep, ty);
    let ty = super::rbs_writable(steep, ty);
    let placed = placed(steep, self_type);
    let ty = steep.apply(ty, &placed);
    let ty = classes_only(steep, ty);
    (!steep.has_free_variables(ty)).then(|| to_s(steep, ty))
}

/// `self` and `instance` as the call they were typed at was checked under.
fn placed(steep: &mut Steep, self_type: Option<TypeId>) -> Substitution {
    let instance = self_type.and_then(|ty| instance_of(steep, ty));
    let module = instance.and_then(|ty| singleton_of(steep, ty));
    Substitution {
        dictionary: Vec::new(),
        self_type: Some(self_type.unwrap_or_else(|| steep.base(steep.k.self_type))),
        instance_type: Some(instance.unwrap_or_else(|| steep.base(steep.k.instance))),
        module_type: Some(module.unwrap_or_else(|| steep.base(steep.k.class))),
    }
}

fn instance_of(steep: &mut Steep, ty: TypeId) -> Option<TypeId> {
    let kind = steep.kind(ty);
    if kind == steep.k.singleton {
        let name = steep.types.text(steep.atom(ty)).to_string();
        return Some(steep.intern(steep.k.name_instance, &name, &[]));
    }
    if kind == steep.k.name_instance {
        return Some(ty);
    }
    if kind == steep.k.union {
        let members = steep.kids(ty).to_vec();
        let mapped: Option<Vec<TypeId>> =
            members.into_iter().map(|m| instance_of(steep, m)).collect();
        return mapped.map(|members| steep.union(&members));
    }
    None
}

fn singleton_of(steep: &mut Steep, ty: TypeId) -> Option<TypeId> {
    let kind = steep.kind(ty);
    if kind == steep.k.name_instance {
        let name = steep.types.text(steep.atom(ty)).to_string();
        return Some(steep.intern(steep.k.singleton, &name, &[]));
    }
    if kind == steep.k.union {
        let members = steep.kids(ty).to_vec();
        let mapped: Option<Vec<TypeId>> = members
            .into_iter()
            .map(|m| singleton_of(steep, m))
            .collect();
        return mapped.map(|members| steep.union(&members));
    }
    None
}

/// What a value of a class may be depends neither on the class's
/// parameters nor, for a proc, on its signature. A type variable may be a
/// value of any class.
fn classes_only(steep: &mut Steep, ty: TypeId) -> TypeId {
    let kind = steep.kind(ty);
    if kind == steep.k.proc || kind == steep.k.closed_proc {
        return steep.intern(steep.k.name_instance, "::Proc", &[]);
    }
    if kind == steep.k.var {
        return steep.intern(steep.k.name_instance, "::BasicObject", &[]);
    }
    if kind == steep.k.name_instance || kind == steep.k.interface {
        let mut variables = Vec::new();
        type_variables(steep, ty, &mut variables);
        let any = steep.base(steep.k.any);
        let types = vec![any; variables.len()];
        return steep.apply(ty, &Substitution::build(&variables, &types));
    }
    map_kids(steep, ty, classes_only)
}

fn type_variables(steep: &Steep, ty: TypeId, found: &mut Vec<steep_types::Symbol>) {
    if steep.kind(ty) == steep.k.var {
        let name = steep.atom(ty);
        if !found.contains(&name) {
            found.push(name);
        }
    }
    for &kid in steep.kids(ty) {
        type_variables(steep, kid, found);
    }
}

fn readable(steep: &mut Steep, ty: TypeId) -> TypeId {
    if steep.is_logic(ty) {
        return steep.base(steep.k.boolean);
    }
    map_kids(steep, ty, readable)
}

/// `map_type`: `ty` with `f` applied to each of its children.
fn map_kids(steep: &mut Steep, ty: TypeId, f: fn(&mut Steep, TypeId) -> TypeId) -> TypeId {
    let kids = steep.kids(ty).to_vec();
    if kids.is_empty() {
        return ty;
    }
    let mapped: Vec<TypeId> = kids.iter().map(|&kid| f(steep, kid)).collect();
    if mapped == kids {
        return ty;
    }
    let kind = steep.kind(ty);
    if kind == steep.k.union {
        return steep.union(&mapped);
    }
    if kind == steep.k.intersection {
        return steep.intersection(&mapped);
    }
    let atom = steep.types.text(steep.atom(ty)).to_string();
    steep.intern(kind, &atom, &mapped)
}

/// `Receivers::Record`: what a run recorded of the receivers, the
/// whole-file checks' and the specialized checks' of each body.
/// `receivers` is what a store reads: the whole-file record, with a site
/// it left unknown or `untyped` filled in from the specialized checks of
/// its body, when a tuple covers every call of the body and every one of
/// them typed the site.
#[derive(Default)]
pub struct Record {
    pub receivers: IndexMap<String, Vec<String>>,
    pub unwritten: IndexMap<String, String>,
    whole: IndexMap<String, Vec<String>>,
    unknown: BTreeSet<String>,
    received: IndexMap<String, Vec<Found>>,
    untupled: BTreeSet<String>,
}

impl Record {
    pub fn untupled(&mut self, key: &str) {
        self.untupled.insert(key.to_string());
    }

    /// The sites whose receiver the checker typed but the record holds as
    /// `untyped`, with that type.
    pub fn unrecorded(&self) -> impl Iterator<Item = (&String, &String)> {
        self.unwritten.iter().filter(|(site, _)| {
            self.receivers
                .get(*site)
                .is_none_or(|types| types.len() == 1 && types[0] == UNTYPED)
        })
    }

    /// `Receivers.record` into the whole-file record: a site read by two
    /// targets keeps what both typed it as, and one a target could not type
    /// is `untyped` for good.
    pub fn record(&mut self, found: Found) -> bool {
        for (site, ty) in found {
            match ty {
                Some(ty) if !self.unknown.contains(&site) => {
                    let types = self.whole.entry(site).or_default();
                    if !types.contains(&ty) {
                        types.push(ty);
                    }
                }
                _ => {
                    self.unknown.insert(site.clone());
                    self.whole.insert(site, vec![UNTYPED.to_string()]);
                }
            }
        }
        self.adopt(IndexMap::new())
    }

    /// `received`: what a generation's specialized checks found in each
    /// body, one per tuple. Whether `receivers` moved.
    pub fn adopt(&mut self, received: IndexMap<String, Vec<Found>>) -> bool {
        self.received.extend(received);
        let mut receivers = self.whole.clone();
        for (key, founds) in &self.received {
            if self.untupled.contains(key) {
                continue;
            }
            let mut sites: Vec<&String> = Vec::new();
            for found in founds {
                for site in found.keys() {
                    if !sites.contains(&site) {
                        sites.push(site);
                    }
                }
            }
            for site in sites {
                let untyped = receivers
                    .get(site)
                    .is_none_or(|types| types.len() == 1 && types[0] == UNTYPED);
                if !untyped {
                    continue;
                }
                let types: Option<Vec<String>> = founds
                    .iter()
                    .map(|found| found.get(site).cloned().flatten())
                    .collect();
                if let Some(types) = types {
                    let mut unique: Vec<String> = Vec::new();
                    for ty in types {
                        if !unique.contains(&ty) {
                            unique.push(ty);
                        }
                    }
                    receivers.insert(site.clone(), unique);
                }
            }
        }
        if receivers == self.receivers {
            return false;
        }
        self.receivers = receivers;
        true
    }
}

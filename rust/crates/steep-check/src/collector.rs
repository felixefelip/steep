//! `Specializations::Collector.definitions`: every `def` of a file, keyed as
//! a call site resolving to it keys itself.

use std::collections::BTreeSet;
use steep_types::collections::HashMap;

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::annotation::Annotation;
use crate::construction::{CallKind, CallRecord};
use crate::returned_values::LAMBDA_BODIES;

type Id = *const Tree;

fn kids(node: &Tree) -> impl Iterator<Item = &Tree> {
    node.children.iter().filter_map(|child| match child {
        Child::Node(tree) => Some(tree),
        _ => None,
    })
}

fn name_at(node: &Tree, index: usize) -> Option<String> {
    match node.children.get(index) {
        Some(Child::Sym(name)) => Some(String::from_utf8_lossy(name).into_owned()),
        _ => None,
    }
}

/// `Collector.definitions` read as each `def` node's key: an `initialize`
/// is keyed as the constructor its class's `new` runs.
pub(crate) fn definition_keys(
    tree: &Tree,
    annotations: &HashMap<Id, Vec<Annotation>>,
) -> HashMap<Id, String> {
    let mut ordered: Vec<(String, Id)> = Vec::new();
    walk_defs(tree, &[], annotations, &mut |key, node| match ordered
        .iter_mut()
        .find(|(known, _)| *known == key)
    {
        Some(slot) => slot.1 = node,
        None => ordered.push((key, node)),
    });
    let constructors: Vec<(String, Id)> = ordered
        .iter()
        .filter_map(|(key, node)| {
            key.strip_suffix("#initialize")
                .map(|owner| (format!("{owner}.new"), *node))
        })
        .collect();
    for (key, node) in constructors {
        if !ordered.iter().any(|(known, _)| *known == key) {
            ordered.push((key, node));
        }
    }
    ordered.into_iter().map(|(key, node)| (node, key)).collect()
}

/// `Collector.each_definition`: each definition's key and node.
pub(crate) fn each_definition(
    tree: &Tree,
    annotations: &HashMap<Id, Vec<Annotation>>,
    found: &mut dyn FnMut(String, Id),
) {
    walk_defs(tree, &[], annotations, found);
}

fn walk_defs(
    node: &Tree,
    nesting: &[String],
    annotations: &HashMap<Id, Vec<Annotation>>,
    found: &mut dyn FnMut(String, Id),
) {
    match node.kind {
        "class" | "module" => {
            let name = node.node(0).and_then(const_name);
            let inner: Vec<String> = match name {
                Some(name) => nesting.iter().cloned().chain([name]).collect(),
                None => nesting.to_vec(),
            };
            let body = node.node(if node.kind == "class" { 2 } else { 1 });
            if let Some(body) = body {
                walk_defs(body, &inner, annotations, found);
            }
        }
        "block" => {
            let literal = if nesting.is_empty() {
                None
            } else {
                defined_literal(node)
            };
            match literal {
                Some((name, singleton)) => {
                    let separator = if singleton { "." } else { "#" };
                    found(
                        format!("{}{separator}{name}", nesting.join("::")),
                        node as Id,
                    );
                }
                None => walk_block_defs(node, nesting, annotations, found),
            }
        }
        "def" => {
            if let (false, Some(name)) = (nesting.is_empty(), name_at(node, 0)) {
                found(format!("{}#{name}", nesting.join("::")), node as Id);
            }
        }
        "defs" => {
            if let (false, Some(name)) = (nesting.is_empty(), name_at(node, 1)) {
                found(format!("{}.{name}", nesting.join("::")), node as Id);
            }
        }
        "sclass" => {
            if node.node(0).is_some_and(|target| target.kind == "self") {
                if let Some(body) = node.node(1) {
                    walk_defs(body, nesting, annotations, &mut |key: String, def| {
                        if !key.contains('.') {
                            found(key.replacen('#', ".", 1), def);
                        }
                    });
                }
            }
        }
        _ => {
            for child in kids(node) {
                walk_defs(child, nesting, annotations, found);
            }
        }
    }
}

/// `Collector.walk_block_defs`: a DSL block whose body has a definee of its
/// own, named by an `@implements` annotation.
fn walk_block_defs(
    node: &Tree,
    nesting: &[String],
    annotations: &HashMap<Id, Vec<Annotation>>,
    found: &mut dyn FnMut(String, Id),
) {
    let modules: Vec<(String, bool)> = annotations
        .get(&(node as Id))
        .into_iter()
        .flatten()
        .filter_map(|annotation| match annotation {
            Annotation::Implements(modules) => Some(modules),
            _ => None,
        })
        .flatten()
        .map(|module| {
            (
                module.name.trim_start_matches("::").to_string(),
                module.singleton,
            )
        })
        .collect();
    if modules.is_empty() {
        for child in kids(node) {
            walk_defs(child, nesting, annotations, found);
        }
        return;
    }
    for (name, singleton) in modules {
        if let Some(body) = node.node(2) {
            walk_defs(body, &[name], annotations, &mut |key: String, def| {
                found(
                    if singleton {
                        key.replacen('#', ".", 1)
                    } else {
                        key
                    },
                    def,
                );
            });
        }
    }
}

fn const_name(node: &Tree) -> Option<String> {
    if node.kind != "const" {
        return None;
    }
    let name = name_at(node, 1)?;
    match node.node(0) {
        None => Some(name),
        Some(parent) if parent.kind == "cbase" => Some(name),
        Some(parent) => Some(format!("{}::{name}", const_name(parent)?)),
    }
}

/// `DefinedMethods.literal`: a `define_method` block on `self` or its
/// singleton class, with a literal name, plain parameters and a body that
/// reads only its own locals.
pub(crate) fn defined_literal(node: &Tree) -> Option<(String, bool)> {
    let send = node.node(0)?;
    if send.kind != "send" || name_at(send, 1).as_deref() != Some("define_method") {
        return None;
    }
    let singleton = match send.node(0) {
        None => false,
        Some(receiver) if receiver.kind == "self" => false,
        Some(receiver)
            if receiver.kind == "send"
                && name_at(receiver, 1).as_deref() == Some("singleton_class")
                && receiver.children.len() == 2 =>
        {
            match receiver.node(0) {
                None => true,
                Some(inner) if inner.kind == "self" => true,
                _ => return None,
            }
        }
        Some(_) => return None,
    };
    let arguments: Vec<&Tree> = kids(send)
        .skip(usize::from(send.node(0).is_some()))
        .collect();
    let [argument] = arguments.as_slice() else {
        return None;
    };
    if !matches!(argument.kind, "sym" | "str") {
        return None;
    }
    let name = match argument.children.first() {
        Some(Child::Sym(name)) | Some(Child::Str(name)) => {
            String::from_utf8_lossy(name).into_owned()
        }
        _ => return None,
    };
    let params = node.node(1)?;
    if !kids(params).all(plain_param) {
        return None;
    }
    let mut own = BTreeSet::new();
    let mut read = BTreeSet::new();
    locals(Some(params), &mut own, &mut read);
    locals(node.node(2), &mut own, &mut read);
    read.is_subset(&own).then_some((name, singleton))
}

fn plain_param(param: &Tree) -> bool {
    if param.kind == "procarg0" {
        return param.children.len() == 1 && matches!(param.children[0], Child::Sym(_));
    }
    matches!(
        param.kind,
        "arg" | "optarg" | "restarg" | "kwarg" | "kwoptarg" | "kwrestarg" | "blockarg"
    )
}

pub(crate) fn locals(node: Option<&Tree>, own: &mut BTreeSet<String>, read: &mut BTreeSet<String>) {
    let Some(node) = node else { return };
    match node.kind {
        "def" | "defs" | "class" | "module" | "sclass" => return,
        "lvar" => read.extend(name_at(node, 0)),
        "procarg0" => own.extend(node.children.iter().filter_map(|child| match child {
            Child::Sym(name) => Some(String::from_utf8_lossy(name).into_owned()),
            _ => None,
        })),
        "lvasgn" | "arg" | "optarg" | "restarg" | "kwarg" | "kwoptarg" | "kwrestarg"
        | "blockarg" | "shadowarg" => own.extend(name_at(node, 0)),
        _ => {}
    }
    for child in kids(node) {
        locals(Some(child), own, read);
    }
}

/// `Collector.definitions`: each method `tree` defines, by key, in the
/// order defined; an `initialize` also keyed as its class's `.new`.
pub fn definitions(tree: &Tree, annotations: &HashMap<Id, Vec<Annotation>>) -> Vec<(String, Id)> {
    let mut ordered: Vec<(String, Id)> = Vec::new();
    walk_defs(tree, &[], annotations, &mut |key, node| match ordered
        .iter_mut()
        .find(|(known, _)| *known == key)
    {
        Some(slot) => slot.1 = node,
        None => ordered.push((key, node)),
    });
    let constructors: Vec<(String, Id)> = ordered
        .iter()
        .filter_map(|(key, node)| {
            key.strip_suffix("#initialize")
                .map(|owner| (format!("{owner}.new"), *node))
        })
        .collect();
    for (key, node) in constructors {
        if !ordered.iter().any(|(known, _)| *known == key) {
            ordered.push((key, node));
        }
    }
    ordered
}

/// `Collector.constructor?`.
pub fn constructor(key: &str, def_node: &Tree) -> bool {
    def_node.kind == "def"
        && name_at(def_node, 0).as_deref() == Some("initialize")
        && key.ends_with(".new")
}

/// `Collector.call_node?`.
fn call_node(node: &Tree) -> bool {
    matches!(
        node.kind,
        "send" | "super" | "block" | "numblock" | "itblock"
    )
}

/// `Collector.tuples`: the tuples a call site specializes `key` under;
/// `bare`: whether a call that passes nothing is one.
pub fn tuples(
    steep: &mut crate::types::Steep,
    key: &str,
    arguments: &crate::arguments::Arguments,
    bare: bool,
    unread: bool,
) -> Vec<crate::arguments::Arguments> {
    if (key.ends_with(".new") || bare) && arguments.is_empty() && arguments.block.is_none() {
        return vec![arguments.clone()];
    }
    let tuples = arguments.tuples(steep);
    if !unread {
        return tuples;
    }
    let mut kept: Vec<crate::arguments::Arguments> = Vec::new();
    for tuple in tuples {
        let tuple = tuple.any_block(steep).unwrap_or(tuple);
        if tuple.literal(steep) && tuple.position_in(&kept, steep).is_none() {
            kept.push(tuple);
        }
    }
    kept
}

/// One call `Collector.each_call_site` yields.
pub struct CallSite {
    pub key: String,
    pub arguments: Option<crate::arguments::Arguments>,
    pub node: *const Tree,
    /// The `self` the body runs on (`CalleeSelf.of`), where it is known.
    pub callee: Option<TypeId>,
}

/// `BlockReads.body_facts`: `None` where the body reads its block's value,
/// else each call it hands the block to, as `[callee_key, declared_reads]`.
pub type BlockFact = Option<Vec<(Option<String>, bool)>>;

impl crate::construction::Construction<'_, '_> {
    /// `Collector.each_call_site`.
    pub fn each_call_site(&mut self, every_call: bool) -> Res<Vec<CallSite>> {
        let mut sites = Vec::new();
        self.call_sites_into(every_call, false, &mut sites)?;
        Ok(sites)
    }

    /// The call sites of each pass typing first, read as a child of the
    /// typing it was checked in, then this typing's own. `in_pass`: the
    /// innermost layer is a pass, and only what it typed is its own.
    fn call_sites_into(
        &mut self,
        every_call: bool,
        in_pass: bool,
        sites: &mut Vec<CallSite>,
    ) -> Res<()> {
        let passes = self.typing.borrow_mut().take_pass_typings();
        let mut restored = indexmap::IndexMap::with_capacity(passes.len());
        let mut failed = None;
        for (node, layers) in passes {
            let mut back = Vec::with_capacity(layers.len());
            for layer in layers {
                if failed.is_some() {
                    back.push(layer);
                    continue;
                }
                self.typing.borrow_mut().enter_layer(layer);
                if let Err(error) = self.call_sites_into(every_call, true, sites) {
                    failed = Some(error);
                }
                back.push(self.typing.borrow_mut().take_child());
            }
            restored.insert(node, back);
        }
        self.typing.borrow_mut().restore_pass_typings(restored);
        if let Some(error) = failed {
            return Err(error);
        }
        let nodes: Vec<Id> = match (every_call, in_pass) {
            (true, false) => self.typing.borrow().call_nodes(),
            (false, false) => self
                .typing
                .borrow()
                .each_typing()
                .map(|(node, _)| node)
                .collect(),
            (true, true) => self.typing.borrow().top_call_nodes(),
            (false, true) => self.typing.borrow().top_typings(),
        };
        for id in nodes {
            // SAFETY: a node of the checked tree, or one the typing keeps.
            let node = unsafe { &*id };
            if !every_call && !call_node(node) {
                continue;
            }
            let Some(call) = self.typing.borrow().call_of(node).cloned() else {
                continue;
            };
            for call in self.calls_made(&call) {
                self.call_sites_of(id, &call, every_call, sites)?;
            }
        }
        Ok(())
    }

    /// The calls `call` may be, one per class its receiver may be.
    pub(crate) fn calls_made(&self, call: &CallRecord) -> Vec<CallRecord> {
        self.per_receiver(call)
            .unwrap_or_else(|| vec![call.clone()])
    }

    /// The sites of `call`, recorded at the node `id`.
    fn call_sites_of(
        &mut self,
        id: Id,
        call: &CallRecord,
        every_call: bool,
        sites: &mut Vec<CallSite>,
    ) -> Res<()> {
        // SAFETY: a node of the checked tree, or one the typing keeps.
        let node = unsafe { &*id };
        let runs = self.runs_at(node, call)?;
        let arguments = match &runs {
            Some(_) if call_node(node) => self.recorded_arguments(node, call)?,
            _ => None,
        };
        let callee = self.callee_of(node, call);
        let id = self.typing.borrow().written_super(id);
        if let (Some(runs), Some(arguments)) = (&runs, &arguments) {
            for (key, _) in runs {
                sites.push(CallSite {
                    key: key.clone(),
                    arguments: Some(arguments.clone()),
                    node: id,
                    callee,
                });
            }
            return Ok(());
        }
        if every_call && matches!(call.kind, CallKind::Typed | CallKind::Error) {
            let mut called: Vec<String> = Vec::new();
            for name in &call.decl_names {
                let name = name.trim_start_matches("::").to_string();
                if !called.contains(&name) {
                    called.push(name);
                }
            }
            for key in called {
                sites.push(CallSite {
                    key,
                    arguments: None,
                    node: id,
                    callee,
                });
            }
        }
        Ok(())
    }

    /// `Overrides#runs` of the call recorded at `node`.
    pub fn runs_at(
        &mut self,
        node: &Tree,
        call: &crate::construction::CallRecord,
    ) -> Res<Option<Vec<(String, TypeId)>>> {
        if !matches!(call.kind, CallKind::Typed | CallKind::Error) {
            return Ok(None);
        }
        let [decl] = call.decl_names.as_slice() else {
            return Ok(None);
        };
        if crate::supers::super_call(node) {
            let key = decl.trim_start_matches("::").to_string();
            return Ok(Some(vec![(key, call.receiver_type)]));
        }
        let facts = self.typing.borrow().facts_of(node);
        let (exact_self, self_type) = match &facts {
            Some(facts) => (facts.exact_self, facts.self_type),
            None => (None, self.any()),
        };
        let send = if LAMBDA_BODIES.contains(&node.kind) {
            node.node(0)
        } else {
            Some(node)
        };
        let receiver = send.and_then(|send| send.node(0));
        self.runs_with(
            exact_self,
            self_type,
            receiver,
            call.receiver_type,
            &call.decl_names,
        )
    }

    /// `Collector.call_sites`: the tuples each method's call sites supply.
    pub fn call_sites(
        &mut self,
        bare: &dyn Fn(&str) -> bool,
        unread: &dyn Fn(&str) -> bool,
    ) -> Res<Vec<(String, Vec<crate::arguments::Arguments>)>> {
        let mut result: Vec<(String, Vec<crate::arguments::Arguments>)> = Vec::new();
        for site in self.each_call_site(false)? {
            let Some(arguments) = site.arguments else {
                continue;
            };
            let found = tuples(
                &mut self.builder.factory.steep,
                &site.key,
                &arguments,
                bare(&site.key),
                unread(&site.key),
            );
            let index = match result.iter().position(|(key, _)| *key == site.key) {
                Some(index) => index,
                None => {
                    result.push((site.key.clone(), Vec::new()));
                    result.len() - 1
                }
            };
            for tuple in found {
                let steep = &mut self.builder.factory.steep;
                if tuple.position_in(&result[index].1, steep).is_none() {
                    result[index].1.push(tuple);
                }
            }
        }
        Ok(result)
    }

    /// `Collector.callees`.
    pub fn callees(&mut self) -> Res<BTreeSet<String>> {
        Ok(self
            .each_call_site(true)?
            .into_iter()
            .map(|site| site.key)
            .collect())
    }

    /// `CalleeSelf.of`: the `self` the body a call reaches runs on.
    pub fn callee_self(&mut self, node: &Tree) -> Option<TypeId> {
        let call = self.typing.borrow().call_of(node).cloned()?;
        self.callee_of(node, &call)
    }

    /// `callee_self` of `call`, made at `node`.
    pub(crate) fn callee_of(&mut self, node: &Tree, call: &CallRecord) -> Option<TypeId> {
        let mut ty = self.literal_receiver(node).unwrap_or(call.receiver_type);
        let steep = &self.builder.factory.steep;
        if steep.kind(ty) == steep.k.self_type {
            ty = self.typing.borrow().facts_of(node)?.self_type;
        }
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind == steep.k.singleton || kind == steep.k.name_instance || kind == steep.k.literal {
            return Some(ty);
        }
        if kind != steep.k.intersection {
            return None;
        }
        let components = steep.kids(ty).to_vec();
        if !components
            .iter()
            .all(|&c| steep.kind(c) == steep.k.singleton)
        {
            return None;
        }
        let name = enclosing_module(self.source.tree, node, &[])?;
        components
            .into_iter()
            .find(|&c| steep.types.text(steep.atom(c)).trim_start_matches("::") == name)
    }

    /// `BlockReads.body_facts`.
    pub fn block_facts(&self, def_node: &Tree) -> BlockFact {
        let (args, body) = if def_node.kind == "defs" {
            (def_node.node(2), def_node.node(3))
        } else {
            (def_node.node(1), def_node.node(2))
        };
        let name = args.and_then(|args| {
            kids(args)
                .find(|arg| arg.kind == "blockarg")
                .and_then(|arg| name_at(arg, 0))
        });
        let mut handed: Vec<*const Tree> = Vec::new();
        if block_uses(body, None, name.as_deref(), &mut |call| {
            handed.push(call as *const Tree)
        }) {
            return None;
        }
        // SAFETY: nodes of the body, which outlives this call.
        Some(
            handed
                .into_iter()
                .map(|call| self.handed_to(unsafe { &*call }))
                .collect(),
        )
    }

    /// `BlockReads.handed_to`.
    fn handed_to(&self, call: &Tree) -> (Option<String>, bool) {
        let typing = self.typing.borrow();
        // SAFETY: a node of the checked tree, or one the typing keeps.
        let call = unsafe { &*typing.checked_call_node(call) };
        let Some(record) = typing.call_of(call) else {
            return (None, false);
        };
        let steep = &self.builder.factory.steep;
        let key = match record.decl_names.as_slice() {
            [decl] => Some(decl.trim_start_matches("::").to_string()),
            _ => None,
        };
        let reads = record
            .decls
            .iter()
            .any(|&method_type| returns_block_value(steep, method_type));
        (key, reads)
    }
}

/// `BlockReads.uses`.
fn block_uses(
    node: Option<&Tree>,
    parent: Option<&Tree>,
    name: Option<&str>,
    handed: &mut dyn FnMut(&Tree),
) -> bool {
    let Some(node) = node else { return false };
    if matches!(node.kind, "def" | "defs" | "class" | "module" | "sclass") {
        return false;
    }
    match node.kind {
        "yield" => return true,
        "lvar" => {
            return name_at(node, 0).as_deref() == name
                && name.is_some()
                && parent.is_none_or(|p| p.kind != "block_pass")
        }
        _ => {}
    }
    if hands_on(node, parent, name) {
        handed(node);
    }
    let mut reads = false;
    for child in kids(node) {
        if block_uses(Some(child), Some(node), name, handed) {
            reads = true;
            break;
        }
    }
    reads
}

/// `BlockReads.hands_on?`.
fn hands_on(node: &Tree, parent: Option<&Tree>, name: Option<&str>) -> bool {
    if !matches!(node.kind, "send" | "csend" | "super" | "zsuper") {
        return false;
    }
    let passes: Vec<&Tree> = kids(node)
        .filter(|child| child.kind == "block_pass")
        .collect();
    if !passes.is_empty() {
        return passes.iter().any(|pass| match pass.node(0) {
            None => true,
            Some(value) => {
                value.kind == "lvar" && name_at(value, 0).as_deref() == name && name.is_some()
            }
        });
    }
    matches!(node.kind, "super" | "zsuper")
        && !parent.is_some_and(|p| {
            p.kind == "block" && p.node(0).is_some_and(|call| std::ptr::eq(call, node))
        })
}

/// `BlockReads.returns_block_value?`.
fn returns_block_value(steep: &crate::types::Steep, method_type: TypeId) -> bool {
    let method_type = steep.read_method_type(method_type);
    let Some(block) = &method_type.block else {
        return false;
    };
    let variables: Vec<steep_types::Symbol> =
        method_type.type_params.iter().map(|p| p.name).collect();
    let mut returned = Vec::new();
    crate::send::free_var_names(steep, block.function.return_type, &mut returned);
    let mut result = Vec::new();
    crate::send::free_var_names(steep, method_type.function.return_type, &mut result);
    returned
        .iter()
        .any(|v| variables.contains(v) && result.contains(v))
}

/// `BlockReads.unread`: the keys of `facts` whose body cannot read the
/// block's value.
pub fn unread(facts: &[(String, BlockFact)]) -> BTreeSet<String> {
    let known = |key: &str| facts.iter().any(|(k, _)| k == key);
    let mut unread: BTreeSet<String> = facts
        .iter()
        .filter(|(_, fact)| match fact {
            None => false,
            Some(handed) => !handed
                .iter()
                .any(|(callee, declared)| *declared && !callee.as_deref().is_some_and(known)),
        })
        .map(|(key, _)| key.clone())
        .collect();
    loop {
        let reading: Vec<String> = unread
            .iter()
            .filter(|key| {
                let fact = &facts.iter().find(|(k, _)| k == *key).expect("a fact").1;
                fact.as_ref().is_some_and(|handed| {
                    handed.iter().any(|(callee, _)| {
                        callee
                            .as_deref()
                            .is_some_and(|c| known(c) && !unread.contains(c))
                    })
                })
            })
            .cloned()
            .collect();
        if reading.is_empty() {
            return unread;
        }
        for key in reading {
            unread.remove(&key);
        }
    }
}

/// `CalleeSelf.enclosing_module`.
fn enclosing_module(root: &Tree, target: &Tree, nesting: &[String]) -> Option<String> {
    if std::ptr::eq(root, target) {
        return (!nesting.is_empty()).then(|| nesting.join("::"));
    }
    if matches!(root.kind, "def" | "defs") {
        return None;
    }
    if matches!(root.kind, "module" | "class") {
        let name = callee_constant_name(root.node(0)?)?;
        let inner: Vec<String> = match name.strip_prefix("::") {
            Some(name) => vec![name.to_string()],
            None => nesting.iter().cloned().chain([name]).collect(),
        };
        let body = if root.kind == "module" {
            root.node(1)
        } else {
            root.node(2)
        };
        return enclosing_module(body?, target, &inner);
    }
    kids(root).find_map(|child| enclosing_module(child, target, nesting))
}

fn callee_constant_name(node: &Tree) -> Option<String> {
    if node.kind != "const" {
        return None;
    }
    let name = name_at(node, 1)?;
    match node.node(0) {
        None => Some(name),
        Some(parent) if parent.kind == "cbase" => Some(format!("::{name}")),
        Some(parent) => Some(format!("{}::{name}", callee_constant_name(parent)?)),
    }
}

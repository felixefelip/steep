//! `Steep::Constants.analyze`: the bare constant reads of a file whose
//! constant is written once, as a collection or a pattern, and never changed
//! afterwards.

use steep_types::collections::HashMap;

use steep_syntax::Tree;

use crate::collection_readers as readers;
use crate::local_assignments::{nodes, sym};

type Id = *const Tree;

const CLOSURES: &[&str] = &["block", "numblock"];

/// A constant's initializer, with the name it is written as
/// (`::Owner::NAME`).
pub type Written<'t> = (&'t Tree, String);

/// `Constants.analyze`: each read of such a constant, by node identity.
pub fn analyze(node: &Tree) -> HashMap<Id, Written<'_>> {
    let mut found = assignments(node, &initializer_of);
    let patterns: Vec<(String, Written)> = found
        .iter()
        .filter_map(|(name, value)| {
            value
                .as_ref()
                .filter(|(value, _)| value.kind == "regexp")
                .map(|v| (name.clone(), v.clone()))
        })
        .collect();
    strike(node, &mut found, false);
    for (name, value) in patterns {
        set(&mut found, &name, Some(value));
    }

    let mut reads = HashMap::default();
    if found.is_empty() {
        return reads;
    }
    each_node(node, &mut |child| {
        if !read(Some(child)) {
            return;
        }
        let Some(name) = sym(child.children.get(1)) else {
            return;
        };
        if let Some(Some(entry)) = found.iter().find(|(k, _)| *k == name).map(|(_, v)| v) {
            reads.insert(child as Id, entry.clone());
        }
    });
    reads
}

/// An ordered `{ name => written | nil }`.
type Found<'t> = Vec<(String, Option<Written<'t>>)>;

fn set<'t>(found: &mut Found<'t>, name: &str, value: Option<Written<'t>>) {
    match found.iter_mut().find(|(k, _)| k == name) {
        Some(slot) => slot.1 = value,
        None => found.push((name.to_string(), value)),
    }
}

fn has_key(found: &Found, name: &str) -> bool {
    found.iter().any(|(k, _)| k == name)
}

/// `Constants::SCALARS`.
const SCALARS: &[&str] = &["sym", "int", "float", "true", "false", "nil"];

/// `Constants.scalars`: each constant written once as a scalar (a string
/// too, in a file whose strings are frozen), and every name written.
pub fn scalars<'t>(
    node: &'t Tree,
    frozen_strings: bool,
) -> (Vec<(String, Written<'t>)>, Vec<String>) {
    let scalar_of = |casgn: &'t Tree| -> Option<&'t Tree> { scalar_value(casgn, frozen_strings) };
    let found = assignments(node, &scalar_of);
    let found = found
        .into_iter()
        .filter_map(|(name, value)| value.map(|v| (name, v)))
        .collect();
    let mut written = Vec::new();
    each_node(node, &mut |child| {
        if child.kind == "casgn" {
            written.extend(sym(child.children.get(1)));
        }
    });
    (found, written)
}

fn scalar_value(casgn: &Tree, frozen_strings: bool) -> Option<&Tree> {
    let value = casgn.node(2)?;
    (SCALARS.contains(&value.kind) || (value.kind == "str" && frozen_strings)).then_some(value)
}

fn assignments<'t>(
    node: &'t Tree,
    initializer: &dyn Fn(&'t Tree) -> Option<&'t Tree>,
) -> Found<'t> {
    let mut found: Found = Vec::new();
    let mut definitions: Vec<Id> = Vec::new();
    each_definition(Some(node), &[], &mut |casgn, nesting| {
        definitions.push(casgn as Id);
        let Some(name) = sym(casgn.children.get(1)) else {
            return;
        };
        let usable = !has_key(&found, &name) && casgn.node(0).is_none();
        let value = if usable { initializer(casgn) } else { None };
        let written = value.map(|value| {
            let mut path = vec![String::new()];
            path.extend(nesting.iter().cloned());
            path.push(name.clone());
            (value, path.join("::"))
        });
        set(&mut found, &name, written);
    });
    each_node(node, &mut |child| {
        if child.kind != "casgn" || definitions.contains(&(child as Id)) {
            return;
        }
        if let Some(name) = sym(child.children.get(1)) {
            if has_key(&found, &name) {
                set(&mut found, &name, None);
            }
        }
    });
    found.retain(|(_, value)| value.is_some());
    found
}

fn each_definition<'t>(
    node: Option<&'t Tree>,
    nesting: &[String],
    f: &mut impl FnMut(&'t Tree, &[String]),
) {
    let Some(node) = node else { return };
    match node.kind {
        "class" | "module" => {
            let Some(path) = const_path(node.node(0)) else {
                return;
            };
            let body = node.node(if node.kind == "class" { 2 } else { 1 });
            let mut inner = nesting.to_vec();
            inner.extend(path);
            each_definition(body, &inner, f);
        }
        "begin" => {
            for child in nodes(node) {
                each_definition(Some(child), nesting, f);
            }
        }
        "casgn" => f(node, nesting),
        _ => {}
    }
}

fn const_path(node: Option<&Tree>) -> Option<Vec<String>> {
    let Some(node) = node else {
        return Some(Vec::new());
    };
    if node.kind != "const" {
        return None;
    }
    let mut prefix = const_path(node.node(0))?;
    prefix.push(sym(node.children.get(1))?);
    Some(prefix)
}

fn initializer_of(casgn: &Tree) -> Option<&Tree> {
    let value = casgn.node(2)?;
    (collection_expression(Some(value)) || value.kind == "regexp").then_some(value)
}

fn collection_expression(node: Option<&Tree>) -> bool {
    let Some(node) = node else { return false };
    match node.kind {
        "array" => !node.children.is_empty() && nodes(node).all(|element| element.kind != "splat"),
        "const" => read(Some(node)),
        "send" => collection_expression(node.node(0)),
        "begin" => node.children.len() == 1 && collection_expression(node.node(0)),
        _ => false,
    }
}

/// `read?`: a bare constant read.
fn read(node: Option<&Tree>) -> bool {
    node.is_some_and(|node| node.kind == "const" && node.node(0).is_none())
}

fn strike(node: &Tree, found: &mut Found, closure: bool) {
    if node.kind == "casgn" {
        if let Some(value) = node.node(2) {
            strike(value, found, closure);
        }
        return;
    }
    if CLOSURES.contains(&node.kind) {
        for child in nodes(node) {
            strike(child, found, true);
        }
        return;
    }
    if !closure && node.kind == "send" && readers::read(node) && read(node.node(0)) {
        for argument in nodes(node).skip(usize::from(node.node(0).is_some())) {
            if readers::binary(node) && read(Some(argument)) {
                continue;
            }
            strike(argument, found, false);
        }
        return;
    }
    if node.kind == "send" && element_read(node.node(0)) {
        if let Some(receiver) = node.node(0).and_then(|r| r.node(0)) {
            strike(receiver, found, false);
        }
        for child in nodes(node).skip(1) {
            strike(child, found, false);
        }
        return;
    }
    if read(Some(node)) {
        if let Some(name) = sym(node.children.get(1)) {
            if has_key(found, &name) {
                set(found, &name, None);
            }
        }
        return;
    }
    for child in nodes(node) {
        strike(child, found, closure);
    }
}

fn element_read(node: Option<&Tree>) -> bool {
    node.is_some_and(|node| node.kind == "send" && readers::element(node) && read(node.node(0)))
}

/// `Constants.each_node`: the node and every descendant.
fn each_node<'t>(node: &'t Tree, f: &mut impl FnMut(&'t Tree)) {
    f(node);
    for child in nodes(node) {
        each_node(child, f);
    }
}

//! The walks rbs_infer's `ReturnTypeAnalyzer` makes over a checked source's
//! tree to read each method's return type.

use steep_syntax::{Child, Tree};
use steep_types::collections::{HashMap, HashSet};

/// Node kinds whose body is a scope of its own: a `return` inside one
/// leaves that method, not the one around it.
const SCOPES: [&str; 5] = ["def", "defs", "class", "module", "sclass"];

pub(crate) const BLOCK_GENERIC_METHODS: [&str; 2] = ["map", "collect"];

fn symbol(node: &Tree, index: usize) -> Option<String> {
    match node.children.get(index) {
        Some(Child::Sym(name)) => Some(String::from_utf8_lossy(name).into_owned()),
        _ => None,
    }
}

fn nodes(node: &Tree) -> impl Iterator<Item = &Tree> {
    node.children.iter().filter_map(|child| match child {
        Child::Node(node) => Some(node),
        _ => None,
    })
}

/// `def_owners`: the module path each `def` is written in, "" at the top
/// level.
pub(crate) fn def_owners(
    node: &Tree,
    nesting: &[String],
    found: &mut HashMap<*const Tree, String>,
) {
    match node.kind {
        "class" | "module" => {
            let inner = match node.node(0).and_then(constant_path) {
                None => nesting.to_vec(),
                Some(name) => match name.strip_prefix("::") {
                    Some(absolute) => vec![absolute.to_string()],
                    None => [nesting, &[name]].concat(),
                },
            };
            for child in nodes(node).skip(usize::from(node.node(0).is_some())) {
                def_owners(child, &inner, found);
            }
            return;
        }
        "def" | "defs" => {
            found.insert(node as *const Tree, nesting.join("::"));
        }
        _ => {}
    }
    for child in nodes(node) {
        def_owners(child, nesting, found);
    }
}

fn constant_path(node: &Tree) -> Option<String> {
    if node.kind != "const" {
        return None;
    }
    let name = symbol(node, 1)?;
    match node.children.first() {
        Some(Child::Node(parent)) if parent.kind == "cbase" => Some(format!("::{name}")),
        Some(Child::Node(parent)) => Some(format!("{}::{name}", constant_path(parent)?)),
        _ => Some(name),
    }
}

/// `singleton_class_def_ids`: the `def`s written inside `class << self`.
pub(crate) fn singleton_class_defs(node: &Tree, inside: bool, found: &mut HashSet<*const Tree>) {
    let inside = match node.kind {
        "sclass" => node.node(0).is_some_and(|target| target.kind == "self"),
        "class" | "module" => false,
        "def" => {
            if inside {
                found.insert(node as *const Tree);
            }
            inside
        }
        _ => inside,
    };
    for child in nodes(node) {
        singleton_class_defs(child, inside, found);
    }
}

/// `each_return`: the value of every `return` that leaves the method
/// `node` is the body of, `None` for a bare one.
pub(crate) fn each_return<'t>(
    node: &'t Tree,
    unreachable: &HashSet<*const Tree>,
    found: &mut Vec<Option<&'t Tree>>,
) {
    if SCOPES.contains(&node.kind) || unreachable.contains(&(node as *const Tree)) {
        return;
    }
    if node.kind == "return" {
        found.push(node.node(0));
        return;
    }
    for child in nodes(node) {
        each_return(child, unreachable, found);
    }
}

/// The method name of a `def` or `defs`, and its body.
pub(crate) fn name_and_body(def: &Tree) -> (Option<String>, Option<&Tree>) {
    if def.kind == "def" {
        (symbol(def, 0), def.node(2))
    } else {
        (symbol(def, 1), def.node(3))
    }
}

/// The `map`/`collect` block a body ends on, and that block's last
/// expression.
pub(crate) fn ending_block_generic(body: &Tree) -> Option<(&Tree, Option<&Tree>)> {
    let last = last_expression(body);
    if last.kind != "block" {
        return None;
    }
    let call = last.node(0).filter(|call| call.kind == "send")?;
    if !BLOCK_GENERIC_METHODS.contains(&symbol(call, 1)?.as_str()) {
        return None;
    }
    Some((last, last.node(2).map(last_expression)))
}

fn last_expression(node: &Tree) -> &Tree {
    if node.kind == "begin" {
        nodes(node).last().unwrap_or(node)
    } else {
        node
    }
}

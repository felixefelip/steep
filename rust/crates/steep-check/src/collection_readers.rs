//! `Steep::CollectionReaders`: calls that answer about a collection without
//! letting it out, as `Accumulators` reads them.

use steep_types::collections::HashSet;

use steep_syntax::{Child, Tree};

use crate::accumulators::{Found, BLOCK_READS, SCALAR_READS};
use crate::local_assignments::{each_node, nodes, sym, CLOSURES, REPEATS, SCOPES};

pub(crate) const WHOLE: &[&str] = &[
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
];

const ELEMENT: &[&str] = &["first", "last", "fetch", "[]"];

/// `CollectionMutation::OBJECT_READS`, by method name.
pub(crate) const ELEMENT_QUERIES: &[&str] = &[
    "!~",
    "class",
    "clone",
    "dup",
    "frozen?",
    "instance_of?",
    "is_a?",
    "itself",
    "kind_of?",
    "nil?",
    "object_id",
    "respond_to?",
    "!",
    "!=",
    "equal?",
    "__id__",
];

const BINARY: &[&str] = &["+", "-", "&", "|", "intersect?"];

pub(crate) fn method_name(node: &Tree) -> Option<String> {
    sym(node.children.get(1))
}

fn is_method(node: &Tree, names: &[&str]) -> bool {
    method_name(node).is_some_and(|name| names.contains(&name.as_str()))
}

pub(crate) fn arguments(node: &Tree) -> Vec<&Tree> {
    node.children
        .iter()
        .skip(2)
        .filter_map(|c| match c {
            Child::Node(t) => Some(t),
            _ => None,
        })
        .collect()
}

pub(crate) fn lvar_name(node: Option<&Tree>) -> Option<String> {
    node.filter(|n| n.kind == "lvar")
        .and_then(|n| sym(n.children.first()))
}

fn methods(name: &str) -> bool {
    WHOLE.contains(&name) || ELEMENT.contains(&name)
}

/// `read?`: a send that only reads its receiver.
pub(crate) fn read(send: &Tree) -> bool {
    method_name(send).is_some_and(|name| methods(&name))
}

/// `element?`.
pub(crate) fn element(send: &Tree) -> bool {
    is_method(send, ELEMENT)
}

pub(crate) fn element_read(node: Option<&Tree>) -> bool {
    node.is_some_and(|node| {
        node.kind == "send" && is_method(node, ELEMENT) && lvar_name(node.node(0)).is_some()
    })
}

/// `parts[0..1].join("-")`.
pub(crate) fn scalar_read_of_slice(node: &Tree) -> bool {
    let Some(slice) = node.node(0) else {
        return false;
    };
    is_method(node, SCALAR_READS)
        && method_name(slice).as_deref() == Some("[]")
        && (slice.children.len() == 4
            || slice
                .node(2)
                .is_some_and(|r| r.kind == "irange" || r.kind == "erange"))
}

pub(crate) fn binary(send: &Tree) -> bool {
    is_method(send, BINARY)
}

/// `mapped_read_of?`: whether `mention` is the receiver of a `map(&:reader)`
/// a scalar read consumes, outside any closure or loop in `node`.
pub(crate) fn mapped_read_of(node: &Tree, mention: &Tree, inside: bool) -> bool {
    if SCOPES.contains(&node.kind) {
        return false;
    }
    if !inside && node.kind == "send" && scalar_mapped_read(node) {
        let receiver = node.node(0).and_then(|mapped| mapped.node(0));
        if receiver.is_some_and(|r| std::ptr::eq(r, mention)) {
            return true;
        }
    }
    let repeats = inside || CLOSURES.contains(&node.kind) || REPEATS.contains(&node.kind);
    nodes(node).any(|child| mapped_read_of(child, mention, repeats))
}

pub(crate) fn scalar_mapped_read(node: &Tree) -> bool {
    node.kind == "send" && is_method(node, SCALAR_READS) && mapped_read(node.node(0))
}

fn mapped_read(node: Option<&Tree>) -> bool {
    let Some(node) = node.filter(|n| n.kind == "send") else {
        return false;
    };
    if !is_method(node, BLOCK_READS) || node.children.len() != 3 {
        return false;
    }
    if lvar_name(node.node(0)).is_none() {
        return false;
    }
    node.node(2).is_some_and(|pass| {
        pass.kind == "block_pass"
            && pass.node(0).is_some_and(|s| {
                s.kind == "sym" && sym(s.children.first()).is_some_and(|name| methods(&name))
            })
    })
}

/// `local.each { … }` and the like, over a local `found` watches.
pub(crate) fn block_read(call: &Tree, found: &Found) -> bool {
    lvar_name(call.node(0)).is_some_and(|name| found.get(&name).is_some())
        && is_method(call, BLOCK_READS)
}

/// `local.each(&:name)`.
pub(crate) fn symbol_block_read(node: &Tree, found: &Found) -> bool {
    node.kind == "send"
        && method_name(node).as_deref() == Some("each")
        && node.children.len() == 3
        && node.node(2).is_some_and(|pass| {
            pass.kind == "block_pass" && pass.node(0).is_some_and(|s| s.kind == "sym")
        })
        && block_read(node, found)
}

pub(crate) fn reads_arguments(send: &Tree) -> bool {
    send.kind == "send" && method_name(send).as_deref() == Some("concat")
}

/// `operands`: the children of `node` that read a local array as a
/// collection, copying its elements out.
pub(crate) fn operands(node: &Tree) -> Vec<&Tree> {
    match node.kind {
        "array" => local_splats(nodes(node).collect()),
        "op_asgn" => match (sym(node.children.get(1)).as_deref(), node.node(2)) {
            (Some("+"), Some(value)) if value.kind == "lvar" => vec![value],
            _ => vec![],
        },
        "send" => send_operands(node),
        _ => vec![],
    }
}

fn send_operands(node: &Tree) -> Vec<&Tree> {
    let arguments = arguments(node);
    let onto_local = node.node(0).is_some_and(|r| r.kind == "lvar");
    match method_name(node).as_deref() {
        Some("push" | "append") if onto_local => local_splats(arguments),
        Some("push" | "append") => vec![],
        Some("concat") if onto_local => {
            arguments.into_iter().filter(|a| a.kind == "lvar").collect()
        }
        Some("concat") => vec![],
        _ if binary(node) => arguments.into_iter().filter(|a| a.kind == "lvar").collect(),
        _ => vec![],
    }
}

fn local_splats(children: Vec<&Tree>) -> Vec<&Tree> {
    children
        .into_iter()
        .filter(|c| c.kind == "splat" && c.node(0).is_some_and(|l| l.kind == "lvar"))
        .collect()
}

/// `names_beyond_copies`: the locals of `names` that `node` reads or writes
/// other than by copying elements out of them.
pub(crate) fn names_beyond_copies(node: &Tree, names: &[String]) -> HashSet<String> {
    let mut copies: HashSet<*const Tree> = HashSet::default();
    each_node(node, &mut |child| {
        for operand in operands(child) {
            let local = if operand.kind == "splat" {
                operand.node(0)
            } else {
                Some(operand)
            };
            copies.extend(local.map(|l| l as *const Tree));
        }
        if child.kind == "send" && binary(child) {
            if let Some(receiver) = child.node(0).filter(|r| r.kind == "lvar") {
                copies.insert(receiver);
            }
        }
    });
    let mut found = HashSet::default();
    each_node(node, &mut |child| {
        if child.kind == "lvar" || child.kind == "lvasgn" {
            if let Some(name) = sym(child.children.first()) {
                if names.contains(&name) && !copies.contains(&(child as *const Tree)) {
                    found.insert(name);
                }
            }
        }
    });
    found
}

pub(crate) fn operand(node: &Tree, child: &Tree) -> bool {
    operands(node).iter().any(|o| std::ptr::eq(*o, child))
}

/// `read_sites`: `[site, local]` for each place `node` reads a local array.
fn read_sites(node: &Tree) -> Vec<(&Tree, &Tree)> {
    let mut sites: Vec<(&Tree, &Tree)> = operands(node)
        .into_iter()
        .filter_map(|operand| {
            if operand.kind == "splat" {
                operand.node(0)
            } else {
                Some(operand)
            }
        })
        .map(|local| (local, local))
        .collect();
    let reader = node.kind == "send"
        && method_name(node)
            .is_some_and(|name| methods(&name) || BLOCK_READS.contains(&name.as_str()));
    if reader {
        if let Some(receiver) = node.node(0).filter(|r| r.kind == "lvar") {
            sites.push((node, receiver));
        }
    }
    sites
}

/// `contents_read`: each site `statement` reads a local of `contents` at, with
/// its contents. A local in `pushed` holds what the push left.
pub(crate) fn contents_read<'t>(
    statement: &'t Tree,
    contents: &Found<'t>,
    pushed: &[String],
) -> Vec<(&'t Tree, crate::accumulators::Entries<'t>)> {
    let mut sites = Vec::new();
    each_node(statement, &mut |child| {
        for (site, local) in read_sites(child) {
            let Some(name) = sym(local.children.first()) else {
                continue;
            };
            if pushed.contains(&name) {
                continue;
            }
            if let Some(elements) = contents.get(&name) {
                sites.push((site, elements.clone()));
            }
        }
    });
    sites
}

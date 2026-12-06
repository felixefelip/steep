//! `Specializations::Collector.definitions`: every `def` of a file, keyed as
//! a call site resolving to it keys itself.

use std::collections::{BTreeSet, HashMap};

use steep_syntax::{Child, Tree};

use crate::annotation::Annotation;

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
                literal(node)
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
fn literal(node: &Tree) -> Option<(String, bool)> {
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

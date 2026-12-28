//! The project's source-derived registries `TypeConstruction` reads beside
//! the constructor bindings: forward delegates (`DelegationRegistry`), calls
//! whose result hands the receiver back through a reader
//! (`ReturnForwardingRegistry`), and methods whose returned local's readers
//! are self paths (`ReturnAliasRegistry`).

use std::collections::BTreeSet;
use steep_types::collections::HashMap;

use steep_syntax::{Child, Tree};

use crate::construction::sym;
use crate::constructor_bindings::helpers::{const_to_name, each_stmt};
use crate::constructor_bindings::registry::ConstructorBindingRegistry;
use crate::constructor_bindings::uses::ElementNames;
use crate::contracts::AttrAliases;

/// `DelegationAnalyzer::DelegationInfo`.
#[derive(Clone, Debug, PartialEq)]
pub struct DelegationInfo {
    /// `true` for `:ivar` (`@foo.x`), `false` for `:attr_send` (`foo.x`).
    pub ivar: bool,
    pub receiver_name: String,
    pub delegate_method: String,
}

/// `{ "Class#method" => { reader => path } }`.
pub type ReturnAliases = HashMap<String, Vec<(String, Vec<String>)>>;

#[derive(Default)]
pub struct Registries {
    pub delegations: HashMap<String, HashMap<String, DelegationInfo>>,
    pub return_forwarding: HashMap<String, BTreeSet<String>>,
    pub return_aliases: ReturnAliases,
}

/// The constructor binding registry over `paths`, taking `folded` as the
/// string evals placed in the program, and the registries built on it.
pub fn build(
    paths: &[String],
    folded: crate::evals_folds::Assumed,
    postconditions: &crate::postconditions::Store,
    elements: ElementNames,
) -> (ConstructorBindingRegistry, Registries) {
    let mut bindings = ConstructorBindingRegistry::new(folded, elements);
    bindings.build(paths);
    let registries = Registries::build(paths, &bindings);
    bindings.set_definitions(
        postconditions.unreached_definitions.clone(),
        postconditions.conditional_definitions.clone(),
    );
    (bindings, registries)
}

impl Registries {
    /// `DelegationRegistry.build`, `ReturnForwardingRegistry.build` and
    /// `ReturnAliasRegistry.build` over the sources, in the order the
    /// project lists them.
    pub fn build(paths: &[String], bindings: &ConstructorBindingRegistry) -> Registries {
        let mut registries = Registries::default();
        for path in paths {
            if !(path.ends_with(".rb") || path.ends_with(".rake")) {
                continue;
            }
            let Ok(content) = std::fs::read(path) else {
                continue;
            };
            let Ok(Some(tree)) = steep_syntax::parse(&content, path) else {
                continue;
            };
            let tree = steep_syntax::legacy::legacy(&tree);
            registries.ingest(&tree, bindings);
        }
        registries
    }

    fn ingest(&mut self, tree: &Tree, bindings: &ConstructorBindingRegistry) {
        let mut delegations = HashMap::default();
        delegations_in(tree, &[], &mut delegations);
        for (class_name, methods) in delegations {
            self.delegations
                .entry(class_name)
                .or_default()
                .extend(methods);
        }
        each_class(tree, &[], &mut |class_name, body| {
            for stmt in each_stmt(Some(body)) {
                if stmt.kind != "def" {
                    continue;
                }
                let Some(method) = sym(stmt.children.first()) else {
                    continue;
                };
                let key = format!("{class_name}#{method}");
                let readers = forwarded_readers(stmt.node(2), bindings);
                if !readers.is_empty() {
                    self.return_forwarding
                        .entry(key.clone())
                        .or_default()
                        .extend(readers);
                }
                let aliases = returned_attr_paths(stmt.node(2));
                if !aliases.is_empty() {
                    let known = self.return_aliases.entry(key).or_default();
                    for (reader, path) in aliases {
                        match known.iter_mut().find(|(r, _)| *r == reader) {
                            Some(slot) => slot.1 = path,
                            None => known.push((reader, path)),
                        }
                    }
                }
            }
        });
    }

    /// `DelegationRegistry#lookup`.
    pub fn delegation(&self, class_name: &str, method: &str) -> Option<&DelegationInfo> {
        let class_name = class_name.strip_prefix("::").unwrap_or(class_name);
        self.delegations.get(class_name)?.get(method)
    }

    /// `ReturnForwardingRegistry#lookup`.
    pub fn forwarded_readers(&self, class_name: &str, method: &str) -> Option<&BTreeSet<String>> {
        let class_name = class_name.strip_prefix("::").unwrap_or(class_name);
        self.return_forwarding
            .get(&format!("{class_name}#{method}"))
    }
}

/// `DelegationAnalyzer#walk`.
fn delegations_in(
    node: &Tree,
    nesting: &[String],
    result: &mut HashMap<String, HashMap<String, DelegationInfo>>,
) {
    match node.kind {
        "class" | "module" => {
            let mut inner = nesting.to_vec();
            if let Some(name) = node.node(0).and_then(delegation_const_name) {
                inner.push(name);
            }
            let body = node.node(if node.kind == "class" { 2 } else { 1 });
            if let Some(body) = body {
                delegations_in(body, &inner, result);
            }
        }
        "def" => {
            if nesting.is_empty() {
                return;
            }
            let (Some(method), Some(body)) = (sym(node.children.first()), node.node(2)) else {
                return;
            };
            if let Some(info) = forward_delegation(body) {
                result
                    .entry(nesting.join("::"))
                    .or_default()
                    .insert(method, info);
            }
        }
        "defs" => {}
        _ => {
            for child in &node.children {
                if let Child::Node(child) = child {
                    delegations_in(child, nesting, result);
                }
            }
        }
    }
}

/// `DelegationAnalyzer#const_to_name`: a `cbase` names nothing, and a scope
/// that is not a constant is dropped.
fn delegation_const_name(node: &Tree) -> Option<String> {
    match node.kind {
        "const" => {
            let name = sym(node.children.get(1))?;
            match node.node(0).and_then(delegation_const_name) {
                Some(parent) => Some(format!("{parent}::{name}")),
                None => Some(name),
            }
        }
        _ => None,
    }
}

/// `detect_forward_delegation`.
fn forward_delegation(body: &Tree) -> Option<DelegationInfo> {
    if body.kind != "send" {
        return None;
    }
    let method = sym(body.children.get(1))?;
    let simple = body.children[2..].iter().all(|argument| match argument {
        Child::Node(argument) => matches!(
            argument.kind,
            "splat"
                | "kwsplat"
                | "block_pass"
                | "forward_arg"
                | "forwarded_args"
                | "lvar"
                | "ivar"
                | "kwargs"
                | "hash"
        ),
        _ => true,
    });
    if !simple {
        return None;
    }
    let receiver = body.node(0)?;
    match receiver.kind {
        "ivar" => Some(DelegationInfo {
            ivar: true,
            receiver_name: sym(receiver.children.first())?,
            delegate_method: method,
        }),
        "send" if receiver.node(0).is_none() && receiver.children.len() == 2 => {
            Some(DelegationInfo {
                ivar: false,
                receiver_name: sym(receiver.children.get(1))?,
                delegate_method: method,
            })
        }
        _ => None,
    }
}

/// The `walk` of `ReturnForwardingAnalyzer` and `ReturnAliasAnalyzer`:
/// `f` gets each named class and its body.
fn each_class(node: &Tree, nesting: &[String], f: &mut impl FnMut(&str, &Tree)) {
    match node.kind {
        "class" | "module" => {
            let mut inner = nesting.to_vec();
            if let Some(name) = const_to_name(node.node(0)) {
                inner.push(name);
            }
            let body = node.node(if node.kind == "class" { 2 } else { 1 });
            let Some(body) = body else { return };
            if node.kind == "class" && inner.len() > nesting.len() {
                f(&inner.join("::"), body);
            }
            each_class(body, &inner, f);
        }
        _ => {
            for child in &node.children {
                if let Child::Node(child) = child {
                    each_class(child, nesting, f);
                }
            }
        }
    }
}

/// `return_expr`: an explicit `return x`, else the last statement.
fn return_expr(body: Option<&Tree>) -> Option<&Tree> {
    let body = body?;
    let node = if matches!(body.kind, "begin" | "kwbegin") {
        match body.children.last()? {
            Child::Node(last) => last,
            _ => return None,
        }
    } else {
        body
    };
    if node.kind == "return" {
        node.node(0)
    } else {
        Some(node)
    }
}

/// `ReturnForwardingAnalyzer#forwarded_readers`.
fn forwarded_readers(body: Option<&Tree>, bindings: &ConstructorBindingRegistry) -> Vec<String> {
    let Some(returned) = return_expr(body).filter(|node| node.kind == "send") else {
        return Vec::new();
    };
    if sym(returned.children.get(1)).as_deref() != Some("new") {
        return Vec::new();
    }
    let Some(class_name) = const_to_name(returned.node(0)) else {
        return Vec::new();
    };
    let Some(readers) = bindings.entries.get(&class_name) else {
        return Vec::new();
    };
    readers
        .iter()
        .filter(|(_, &index)| {
            returned
                .node(2 + index)
                .is_some_and(|argument| argument.kind == "self")
        })
        .map(|(reader, _)| reader.as_str().to_string())
        .collect()
}

/// `ReturnAliasAnalyzer#returned_attr_paths`.
fn returned_attr_paths(body: Option<&Tree>) -> Vec<(String, Vec<String>)> {
    let Some(local) = returned_local(body) else {
        return Vec::new();
    };
    let aliases: AttrAliases =
        crate::contracts::local_attr_aliases(body, "", &ReturnAliases::default());
    aliases
        .into_iter()
        .filter(|((l, _), _)| *l == local)
        .map(|((_, attr), path)| (attr, path))
        .collect()
}

/// `returned_local`: `return x` or a trailing bare `x`.
fn returned_local(body: Option<&Tree>) -> Option<String> {
    let node = return_expr(body)?;
    (node.kind == "lvar").then(|| sym(node.children.first()))?
}

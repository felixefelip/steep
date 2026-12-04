//! `Accumulators::ReturnedValues`: the values a body leaves with, its last
//! expression and every `return`, followed through the branches that pick
//! one.

use steep_syntax::{Child, Tree};

use crate::local_assignments::{nodes, SCOPES};

/// `Accumulators::LAMBDA_BODIES`.
pub(crate) const LAMBDA_BODIES: &[&str] = &["block", "numblock", "itblock"];

/// `value_children`: the children whose value is the node's, `None` for a
/// branch that is not written (an `if` with no `else`).
pub(crate) fn value_children(node: &Tree) -> Vec<Option<&Tree>> {
    fn as_node(child: &Child) -> Option<&Tree> {
        match child {
            Child::Node(tree) => Some(tree),
            _ => None,
        }
    }
    match node.kind {
        "begin" | "kwbegin" | "when" | "in_pattern" => {
            node.children.last().map(as_node).into_iter().collect()
        }
        "if" | "case" | "case_match" => node.children.iter().skip(1).map(as_node).collect(),
        "or" | "and" => node.children.iter().map(as_node).collect(),
        _ => Vec::new(),
    }
}

/// `each_tail`; `logic` follows both sides of an `||` or `&&`.
pub(crate) fn each_tail<'t>(node: &'t Tree, logic: bool, f: &mut impl FnMut(&'t Tree)) {
    if SCOPES.contains(&node.kind) {
        return;
    }
    if node.kind == "return" {
        match (node.children.len(), node.node(0)) {
            (1, Some(value)) => each_tail(value, logic, f),
            _ => f(node),
        }
        return;
    }
    let children = value_children(node);
    if children.is_empty() || (!logic && matches!(node.kind, "or" | "and")) {
        f(node);
    } else {
        for child in children.into_iter().flatten() {
            each_tail(child, logic, f);
        }
    }
}

/// `each_return`: every `return` of the body, outside nested scopes and
/// lambdas.
pub(crate) fn each_return<'t>(node: &'t Tree, f: &mut impl FnMut(&'t Tree)) {
    if SCOPES.contains(&node.kind) {
        return;
    }
    if LAMBDA_BODIES.contains(&node.kind) && node.node(0).is_some_and(|send| send.kind == "lambda")
    {
        return;
    }
    if node.kind == "return" {
        f(node);
        return;
    }
    for child in nodes(node) {
        each_return(child, f);
    }
}

/// `each_value`.
pub(crate) fn each_value<'t>(body: &'t Tree, logic: bool, f: &mut impl FnMut(&'t Tree)) {
    each_tail(body, logic, f);
    let mut returns = Vec::new();
    each_return(body, &mut |returned| returns.push(returned));
    for returned in returns {
        each_tail(returned, logic, f);
    }
}

/// The values `each_value` visits, in order.
pub(crate) fn values(body: &Tree, logic: bool) -> Vec<&Tree> {
    let mut found = Vec::new();
    each_value(body, logic, &mut |value| found.push(value));
    found
}

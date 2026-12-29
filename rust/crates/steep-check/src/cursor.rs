//! `Typing::CursorContext`: the context the innermost code around a position
//! is checked in, and `Source#without_unrelated_defs`.

use std::rc::Rc;

use steep_syntax::builder::Range;
use steep_syntax::{Child, Tree};
use steep_types::collections::HashSet;

use crate::construction::Context;
use crate::construction::Typing;
use crate::local_assignments::nodes;

pub(crate) type CursorData = ((u32, u32), Rc<Context>);

fn expression(node: &Tree) -> Option<Range> {
    node.loc.as_ref()?.expression
}

fn part(node: &Tree, name: &str) -> Option<Range> {
    node.loc.as_ref()?.get(name)
}

/// The offsets a class, a method or a block checks its body at.
fn body_range(node: &Tree) -> Option<(u32, u32)> {
    let end = part(node, "end").map(|end| end.begin);
    match node.kind {
        "class" => {
            let name = node.node(1).or(node.node(0))?;
            Some((expression(name)?.end, end?))
        }
        "module" | "sclass" => Some((expression(node.node(0)?)?.end, end?)),
        "def" | "defs" => {
            let args = if node.kind == "def" { 1 } else { 2 };
            node.node(args + 1)?;
            let begin = part(node, "assignment")
                .or_else(|| expression(node.node(args)?))
                .or_else(|| part(node, "name"))?;
            Some((begin.end, end.or(expression(node).map(|e| e.end))?))
        }
        "for" => Some((expression(node.node(1)?)?.end, end?)),
        _ => {
            let params = node
                .node(1)
                .filter(|_| node.kind == "block")
                .filter(|_| node.node(0).is_some_and(|send| send.kind != "lambda"))
                .and_then(expression);
            Some((params.or(part(node, "begin"))?.end, end?))
        }
    }
}

impl Typing {
    /// `cursor_context.set`: `ctx` where the cursor is within `range` and
    /// nothing narrower was found around it.
    pub(crate) fn set_cursor(&mut self, range: (u32, u32), ctx: &Context) {
        if self.cursor_within(range) {
            self.set_cursor_data((range, Rc::new(ctx.clone())));
        }
    }

    pub(crate) fn set_cursor_data(&mut self, data: CursorData) {
        if self.cursor_within(data.0) {
            *self.cursor_data() = Some(data);
        }
    }

    fn cursor_within(&mut self, (begin, end): (u32, u32)) -> bool {
        let Some(at) = self.cursor else { return false };
        let inside = match self.cursor_data() {
            Some((current, _)) => current.0 <= begin && end <= current.1,
            None => true,
        };
        inside && begin <= at && at <= end
    }

    /// `cursor_context.set_node_context`.
    pub(crate) fn set_node_cursor(&mut self, node: &Tree, ctx: &Context) {
        if self.cursor.is_some() {
            if let Some(range) = expression(node) {
                self.set_cursor((range.begin, range.end), ctx);
            }
        }
    }

    /// `cursor_context.set_body_context`.
    pub(crate) fn set_body_cursor(&mut self, node: &Tree, ctx: &Context) {
        if self.cursor.is_some() {
            if let Some(range) = body_range(node) {
                self.set_cursor(range, ctx);
            }
        }
    }

    /// `ctx` from the end of the statement `node` to the end of `body`.
    pub(crate) fn set_rest_cursor(&mut self, node: &Tree, body: &Tree, ctx: &Context) {
        if self.cursor.is_some() {
            if let (Some(node), Some(body)) = (expression(node), expression(body)) {
                self.set_cursor((node.end, body.end), ctx);
            }
        }
    }

    /// `ctx` from the end of `node` to the `end` of what holds it.
    pub(crate) fn set_cursor_after(&mut self, node: &Tree, holder: &Tree, ctx: &Context) {
        if self.cursor.is_some() {
            if let (Some(node), Some(end)) = (expression(node), part(holder, "end")) {
                self.set_cursor((node.end, end.begin), ctx);
            }
        }
    }
}

/// `Source.delete_defs`: every method `at` is not in, out of the tree.
pub(crate) fn delete_unrelated_defs(tree: &mut Tree, at: u32) {
    let mut enclosing = Vec::new();
    match heredoc_nodes(tree, at) {
        Some(outer) => {
            let heredoc = *outer.last().expect("a heredoc");
            enclosing = outer;
            for child in nodes(heredoc) {
                if nodes_at(child, at, &mut enclosing) {
                    break;
                }
            }
        }
        None => {
            nodes_at(tree, at, &mut enclosing);
        }
    }
    let kept: HashSet<*const Tree> = enclosing
        .into_iter()
        .filter(|node| matches!(node.kind, "def" | "defs"))
        .map(|node| node as *const Tree)
        .collect();
    delete_defs(tree, &kept);
}

/// `Source#find_nodes_loc`: `node` and the nodes below it that hold `at`,
/// outermost first.
fn nodes_at<'t>(node: &'t Tree, at: u32, found: &mut Vec<&'t Tree>) -> bool {
    if !expression(node).is_some_and(|range| range.begin <= at && at <= range.end) {
        return false;
    }
    found.push(node);
    for child in nodes(node) {
        if nodes_at(child, at, found) {
            break;
        }
    }
    true
}

/// `Source#find_heredoc_nodes`, outermost first.
fn heredoc_nodes(node: &Tree, at: u32) -> Option<Vec<&Tree>> {
    fn find<'t>(node: &'t Tree, at: u32, path: &mut Vec<&'t Tree>) -> bool {
        path.push(node);
        let body = matches!(node.kind, "dstr" | "str")
            .then(|| part(node, "heredoc_body"))
            .flatten();
        if body.is_some_and(|body| body.begin <= at && at <= body.end)
            || nodes(node).any(|child| find(child, at, path))
        {
            return true;
        }
        path.pop();
        false
    }
    let mut path = Vec::new();
    find(node, at, &mut path).then_some(path)
}

fn delete_defs(node: &mut Tree, kept: &HashSet<*const Tree>) {
    match node.kind {
        "def" | "defs" if kept.contains(&(node as *const Tree)) => {}
        "def" => {
            node.kind = "nil";
            node.children.clear();
        }
        "defs" => {
            if let Child::Node(receiver) = node.children.swap_remove(0) {
                *node = receiver;
                delete_defs(node, kept);
            }
        }
        _ => {
            for child in &mut node.children {
                if let Child::Node(child) = child {
                    delete_defs(child, kept);
                }
            }
        }
    }
}

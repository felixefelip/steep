//! Which of the values a method body assigns to an ivar it may hold where the
//! body leaves.

use steep_syntax::Tree;

use crate::construction::sym;
use crate::postcondition_inference::{nodes, preorder};

/// The values an ivar may hold at one place of a body.
#[derive(Clone, Default)]
pub(crate) struct Reaching<'t> {
    /// Whether it may hold something other than `values`: what the body was
    /// entered with, or a value the code does not spell.
    pub(crate) other: bool,
    pub(crate) values: Vec<&'t Tree>,
    /// Whether the object ran one of its own methods, or a block it was
    /// handed, after `values` were assigned: those may assign it again.
    pub(crate) ran_others: bool,
}

impl<'t> Reaching<'t> {
    fn join(mut self, other: &Reaching<'t>) -> Self {
        self.other |= other.other;
        self.ran_others |= other.ran_others;
        for &value in &other.values {
            if !self.values.iter().any(|&known| std::ptr::eq(known, value)) {
                self.values.push(value);
            }
        }
        self
    }

    fn assigned(value: &'t Tree) -> Self {
        Reaching {
            values: vec![value],
            ..Default::default()
        }
    }

    fn unknown() -> Self {
        Reaching {
            other: true,
            ..Default::default()
        }
    }
}

struct Body<'t, 'f> {
    ivar: &'f str,
    /// Whether the code after a node never runs.
    ends: &'f dyn Fn(&Tree) -> bool,
    left: Reaching<'t>,
}

/// The values of `ivar` where `body` leaves, at its end or at a `return`.
pub(crate) fn at_exit<'t>(
    body: &'t Tree,
    ivar: &str,
    ends: &dyn Fn(&Tree) -> bool,
) -> Reaching<'t> {
    let mut flow = Body {
        ivar,
        ends,
        left: Reaching::default(),
    };
    let end = flow.after(body, Reaching::unknown());
    end.join(&flow.left)
}

impl<'t> Body<'t, '_> {
    fn after(&mut self, node: &'t Tree, before: Reaching<'t>) -> Reaching<'t> {
        let after = self.after_running(node, before);
        if (self.ends)(node) {
            return Reaching::default();
        }
        after
    }

    fn after_running(&mut self, node: &'t Tree, before: Reaching<'t>) -> Reaching<'t> {
        match node.kind {
            "ivasgn" if self.writes(node) => match node.node(1) {
                Some(value) => {
                    self.after(value, before);
                    Reaching::assigned(value)
                }
                None => Reaching::unknown(),
            },
            "def" | "defs" | "class" | "module" | "sclass" => before,
            "return" => {
                let left = self.after_all(nodes(node), before);
                self.left = std::mem::take(&mut self.left).join(&left);
                Reaching::default()
            }
            "if" => {
                let tested = self.after_child(node, 0, before);
                let truthy = self.after_child(node, 1, tested.clone());
                self.after_child(node, 2, tested).join(&truthy)
            }
            "and" | "or" | "and_asgn" | "or_asgn" => {
                let left = self.after_child(node, 0, before);
                self.after_child(node, 1, left.clone()).join(&left)
            }
            "case" => {
                let mut tested = self.after_child(node, 0, before);
                let mut after = Reaching::default();
                for clause in nodes(node).skip(1).filter(|clause| clause.kind == "when") {
                    let conditions = clause.children.len().saturating_sub(1);
                    for condition in (0..conditions).filter_map(|index| clause.node(index)) {
                        tested = self.after(condition, tested.clone()).join(&tested);
                    }
                    after = after.join(&self.after_child(clause, conditions, tested.clone()));
                }
                let fallback = self.after_child(node, node.children.len() - 1, tested);
                after.join(&fallback)
            }
            "block" | "numblock" | "itblock" => {
                let called = self.after_child(node, 0, before);
                match node.node(node.children.len() - 1) {
                    Some(body) => self.maybe(body, called),
                    None => called,
                }
            }
            "case_match" | "while" | "until" | "while_post" | "until_post" | "for" | "rescue"
            | "ensure" | "csend" => self.maybe(node, before),
            _ => {
                let mut after = self.after_all(nodes(node), before);
                after.ran_others |= runs_others(node) && !after.values.is_empty();
                after
            }
        }
    }

    fn after_all(
        &mut self,
        nodes: impl Iterator<Item = &'t Tree>,
        before: Reaching<'t>,
    ) -> Reaching<'t> {
        nodes.fold(before, |state, node| self.after(node, state))
    }

    fn after_child(&mut self, node: &'t Tree, index: usize, before: Reaching<'t>) -> Reaching<'t> {
        match node.node(index) {
            Some(child) => self.after(child, before),
            None => before,
        }
    }

    /// Any part of `node` may run, in any order, or none of it.
    fn maybe(&mut self, node: &'t Tree, before: Reaching<'t>) -> Reaching<'t> {
        let mut after = before;
        let mut returns = false;
        let mut ran_others = false;
        for inner in preorder(node) {
            returns |= inner.kind == "return";
            ran_others |= runs_others(inner);
            if inner.kind == "ivasgn" && self.writes(inner) {
                after = after.join(&match inner.node(1) {
                    Some(value) => Reaching::assigned(value),
                    None => Reaching::unknown(),
                });
            }
        }
        after.ran_others |= ran_others && !after.values.is_empty();
        if returns {
            self.left = std::mem::take(&mut self.left).join(&after);
        }
        after
    }

    fn writes(&self, node: &Tree) -> bool {
        sym(node.children.first()).as_deref() == Some(self.ivar)
    }
}

fn runs_others(node: &Tree) -> bool {
    match node.kind {
        "super" | "zsuper" | "yield" => true,
        "send" | "csend" => {
            node.node(0).is_none_or(|receiver| receiver.kind == "self")
                || nodes(node).skip(1).any(|argument| argument.kind == "self")
        }
        _ => false,
    }
}

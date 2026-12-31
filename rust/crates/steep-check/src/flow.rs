//! `Specializations::Evals::Flow`: which parts of a body a check runs, read
//! off the check of it. A branch is dead where the checker reported it
//! unreachable, certain where it is the only branch of its conditional that
//! is not, and unknown otherwise.

use steep_syntax::{Child, Tree};

use crate::construction::{Construction, Typing};
use crate::types::Steep;

type Id = *const Tree;

/// Whether a point of a body runs: for certain, maybe, or not at all.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum State {
    Certain,
    Unknown,
    Dead,
}

impl State {
    pub fn as_str(self) -> &'static str {
        match self {
            State::Certain => "certain",
            State::Unknown => "unknown",
            State::Dead => "dead",
        }
    }

    pub(crate) fn combine(self, inner: State) -> State {
        if self == State::Dead || inner == State::Dead {
            State::Dead
        } else if self == State::Unknown || inner == State::Unknown {
            State::Unknown
        } else {
            State::Certain
        }
    }
}

/// `Flow#dead?`.
pub(crate) fn dead(dead: &[Id], node: Option<&Tree>) -> bool {
    node.is_some_and(|node| crate::op_assignments::is_dead(dead, node))
}

/// `Flow#branches`: `(child, state)` for a node whose children do not all
/// run, `None` for one whose children do. `dead` is `Typing#dead_nodes`.
pub(crate) fn branches<'t>(
    typing: &Typing,
    steep: &Steep,
    node: &'t Tree,
    dead_nodes: &[Id],
) -> Option<Vec<(Option<&'t Tree>, State)>> {
    let child = |index: usize| node.node(index);
    Some(match node.kind {
        "if" => {
            let (predicate, then_clause, else_clause) = (child(0), child(1), child(2));
            let taken = decide(
                typing,
                steep,
                predicate,
                then_clause,
                else_clause,
                dead_nodes,
            );
            let state_for = |branch: bool, clause: Option<&Tree>| {
                if dead(dead_nodes, clause) {
                    State::Dead
                } else {
                    match taken {
                        None => State::Unknown,
                        Some(taken) if taken == branch => State::Certain,
                        Some(_) => State::Dead,
                    }
                }
            };
            vec![
                (predicate, State::Certain),
                (then_clause, state_for(true, then_clause)),
                (else_clause, state_for(false, else_clause)),
            ]
        }
        "or_asgn" => {
            let arm = match typing.arm_of(node) {
                Some(crate::contents::Arm::Then) => State::Certain,
                Some(crate::contents::Arm::Else) => State::Dead,
                None => State::Unknown,
            };
            vec![(child(0), State::Certain), (child(1), arm)]
        }
        "case" => {
            let rest = node.children.get(1..).unwrap_or(&[]);
            let (else_clause, whens) = rest.split_last()?;
            let whens: Vec<&Tree> = whens.iter().filter_map(child_node).collect();
            let mut bodies: Vec<Option<&Tree>> = whens
                .iter()
                .map(|clause| clause.children.last().and_then(child_node))
                .collect();
            bodies.push(child_node(else_clause));
            let live = bodies
                .iter()
                .filter(|body| body.is_some() && !dead(dead_nodes, **body))
                .count();
            let mut entries = vec![(child(0), State::Certain)];
            for clause in &whens {
                let conditions = &clause.children[..clause.children.len().saturating_sub(1)];
                entries.extend(conditions.iter().map(|c| (child_node(c), State::Certain)));
            }
            for body in bodies.into_iter().flatten() {
                let state = if dead(dead_nodes, Some(body)) {
                    State::Dead
                } else if live == 1 {
                    State::Certain
                } else {
                    State::Unknown
                };
                entries.push((Some(body), state));
            }
            entries
        }
        "case_match" => deferred_children(node, 1),
        "and" | "or" | "while" | "until" | "while_post" | "until_post" => {
            vec![(child(0), State::Certain), (child(1), State::Unknown)]
        }
        "for" => vec![(child(1), State::Certain), (child(2), State::Unknown)],
        "rescue" | "ensure" => deferred_children(node, 1),
        _ => return None,
    })
}

/// `Flow#decide`: the branch an `if` takes, `true` for `then`.
fn decide(
    typing: &Typing,
    steep: &Steep,
    predicate: Option<&Tree>,
    then_clause: Option<&Tree>,
    else_clause: Option<&Tree>,
    dead_nodes: &[Id],
) -> Option<bool> {
    if dead(dead_nodes, else_clause) {
        return Some(true);
    }
    if dead(dead_nodes, then_clause) {
        return Some(false);
    }
    let ty = typing.type_of(predicate?)?;
    let kind = steep.kind(ty);
    if kind == steep.k.literal {
        return Some(steep.types.text(steep.atom(ty)) != "b:false");
    }
    if kind == steep.k.nil {
        return Some(false);
    }
    None
}

fn child_node(child: &Child) -> Option<&Tree> {
    match child {
        Child::Node(tree) => Some(tree),
        _ => None,
    }
}

/// The first `first` children run; everything after them may not.
fn deferred_children(node: &Tree, first: usize) -> Vec<(Option<&Tree>, State)> {
    node.children
        .iter()
        .enumerate()
        .map(|(index, child)| {
            let state = if index < first {
                State::Certain
            } else {
                State::Unknown
            };
            (child_node(child), state)
        })
        .collect()
}

impl Construction<'_, '_> {
    /// Whether the check of `node` proves that `target`, written in it, does
    /// not run.
    pub(crate) fn passes_over(&self, node: &Tree, target: &Tree) -> bool {
        let dead = self.typing.borrow().dead_nodes();
        self.passes_over_in(node, target, &dead)
    }

    fn passes_over_in(&self, node: &Tree, target: &Tree, dead: &[Id]) -> bool {
        let branches = {
            let typing = self.typing.borrow();
            branches(&typing, &self.builder.factory.steep, node, dead)
        };
        match branches {
            Some(branches) => branches.into_iter().any(|(child, state)| {
                child.is_some_and(|child| match state {
                    State::Dead => holds(child, target),
                    _ => self.passes_over_in(child, target, dead),
                })
            }),
            None => crate::local_assignments::nodes(node)
                .any(|child| self.passes_over_in(child, target, dead)),
        }
    }
}

fn holds(node: &Tree, target: &Tree) -> bool {
    std::ptr::eq(node, target)
        || crate::local_assignments::nodes(node).any(|child| holds(child, target))
}

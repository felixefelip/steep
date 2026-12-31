//! What a local a harvested block captures holds once the methods written
//! beside it ran: the reader and the writer of one `redefine(value)` share
//! `value`, and only a call of the writer changes it.

use std::collections::BTreeSet;

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use super::call_site_unions::SiteReader;
use super::{Found, Runner};
use crate::builder::Builder;
use crate::construction::{sym, Construction, Id};
use crate::flow::State;

/// How many types the assignments of one local may add before what it holds
/// counts as unknown: a value made from the last one never runs out.
const MEMBERS: usize = 8;

/// An assignment of a local, and the blocks it is written in, outermost
/// first.
struct Assignment<'t> {
    node: &'t Tree,
    blocks: Vec<*const Tree>,
}

impl<'a> Runner<'_, 'a> {
    /// Reads, once the run has settled on `found`, what the assignments of
    /// each local a harvested block captures give it, and adds it to what the
    /// checks read of the local. Whether that added anything.
    ///
    /// A run starts as if no assignment ran: what one gives is often made
    /// from what the local held, and read before the run settles it would
    /// be made from a declaration, and hold itself there.
    pub(super) fn publish_written_locals(
        &self,
        builder: &mut Builder<'a>,
        callees: &[(usize, BTreeSet<String>)],
        found: &Found,
    ) -> Res<bool> {
        self.set_typed(found);
        let reader =
            SiteReader::new(&[], callees, self.definitions.borrow().clone(), false).on_selves();
        let captures = self.harvested.borrow().captures();
        let mut moved = false;
        for (key, local) in captures {
            let at = (key, local);
            let known = self.state.borrow().written_locals.get(&at).cloned();
            let Some(mut held) = known.clone().unwrap_or_else(|| Some(Vec::new())) else {
                continue;
            };
            let steep = &mut builder.factory.steep;
            let mut keys: Vec<TypeId> = held.iter().map(|&ty| steep.equality_key(ty)).collect();
            let given = self.given_by_assignments(builder, &reader, &at.0, &at.1)?;
            let steep = &mut builder.factory.steep;
            let written = given.and_then(|given| {
                for ty in given {
                    let equality = steep.equality_key(ty);
                    if !keys.contains(&equality) {
                        keys.push(equality);
                        held.push(ty);
                    }
                }
                (held.len() <= MEMBERS).then_some(held)
            });
            if known.as_ref() != Some(&written) {
                moved = true;
                self.state.borrow_mut().written_locals.insert(at, written);
            }
        }
        Ok(moved)
    }

    /// What each assignment of `local` that runs gives it in the frame
    /// that wrote `key`'s block, `None` where one is made outside a method
    /// of that frame, or by a call that is not known.
    fn given_by_assignments(
        &self,
        builder: &mut Builder<'a>,
        reader: &SiteReader,
        key: &str,
        local: &str,
    ) -> Res<Option<Vec<TypeId>>> {
        let Some(holder) = self.harvested.borrow().holder(key) else {
            return Ok(None);
        };
        // SAFETY: a `def` of a source the run keeps.
        let body = crate::accumulators::body_of(unsafe { &*holder });
        let mut found = Vec::new();
        assignments(body, local, &mut Vec::new(), &mut found);
        let mut types = Vec::new();
        for assignment in &found {
            let steep = &mut builder.factory.steep;
            let writers = self
                .harvested
                .borrow()
                .written_beside(key, &assignment.blocks, steep);
            if writers.is_empty() {
                return Ok(None);
            }
            for writer in &writers {
                let Some(calls) = reader.calls_of(self, builder, writer)? else {
                    return Ok(None);
                };
                for arguments in calls {
                    let active = self.harvested.borrow().framed(writer, &arguments);
                    let Some((file, block)) = self.definition(writer) else {
                        return Ok(None);
                    };
                    let typings = self.kept_definitions(builder, &active)?;
                    let Some((_, checked)) = typings.iter().find(|(at, _)| *at == file) else {
                        return Ok(None);
                    };
                    let given = self.with_construction(builder, checked, |c| {
                        // SAFETY: a block of a source the run keeps.
                        Ok(c.assigned_type(unsafe { &*block }, assignment.node))
                    })?;
                    match given {
                        Given::Nothing => {}
                        Given::Type(ty) => types.push(ty),
                        Given::Unknown => return Ok(None),
                    }
                }
            }
        }
        Ok(Some(types))
    }
}

/// What a check found an assignment to give its local.
enum Given {
    /// The check does not reach it.
    Nothing,
    Type(TypeId),
    Unknown,
}

impl Construction<'_, '_> {
    fn assigned_type(&self, block: &Tree, assignment: &Tree) -> Given {
        let typing = self.typing.borrow();
        let dead = typing.dead_nodes();
        if !self.reaches(block.node(2), assignment, &dead) {
            return Given::Nothing;
        }
        match assignment.node(1).and_then(|value| typing.type_of(value)) {
            Some(ty) if !self.used_as_untyped(ty) => Given::Type(ty),
            _ => Given::Unknown,
        }
    }

    /// Whether the check of `node` runs `target`, written in it.
    fn reaches(&self, node: Option<&Tree>, target: &Tree, dead: &[Id]) -> bool {
        let Some(node) = node else { return false };
        if std::ptr::eq(node, target) {
            return true;
        }
        let branches = {
            let typing = self.typing.borrow();
            crate::flow::branches(&typing, &self.builder.factory.steep, node, dead)
        };
        match branches {
            Some(branches) => branches
                .into_iter()
                .any(|(child, state)| state != State::Dead && self.reaches(child, target, dead)),
            None => crate::local_assignments::nodes(node)
                .any(|child| self.reaches(Some(child), target, dead)),
        }
    }
}

/// Every assignment of `local` in `node`, but where a block's parameter
/// takes its name.
fn assignments<'t>(
    node: Option<&'t Tree>,
    local: &str,
    blocks: &mut Vec<*const Tree>,
    found: &mut Vec<Assignment<'t>>,
) {
    let Some(node) = node else { return };
    match node.kind {
        "def" | "defs" | "class" | "module" | "sclass" => return,
        "block" | "numblock" | "itblock" => {
            assignments(node.node(0), local, blocks, found);
            if !crate::harvested::shadows(node, local) {
                blocks.push(node);
                assignments(node.node(2), local, blocks, found);
                blocks.pop();
            }
            return;
        }
        "lvasgn" if sym(node.children.first()).as_deref() == Some(local) => {
            found.push(Assignment {
                node,
                blocks: blocks.clone(),
            });
        }
        _ => {}
    }
    for child in crate::local_assignments::nodes(node) {
        assignments(Some(child), local, blocks, found);
    }
}

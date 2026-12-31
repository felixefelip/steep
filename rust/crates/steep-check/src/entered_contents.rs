//! `HashMutation.entered_read`: a read on `self` in a body checked for a
//! hash's contents (`Arguments#self_contents`), answered off them.

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use crate::construction::{sym, Construction, Context};
use crate::local_assignments::{expression_begin, nodes};
use crate::object_states::READS;
use crate::record_fold::KEY_READ;

/// Code that runs again, or may jump back, after a node of it has run.
const REPEATING: &[&str] = &[
    "while",
    "until",
    "while_post",
    "until_post",
    "for",
    "block",
    "numblock",
    "rescue",
    "ensure",
];

impl Construction<'_, '_> {
    pub(crate) fn entered_contents_read(
        &mut self,
        ctx: &Context,
        node: &Tree,
        returned: TypeId,
    ) -> Res<TypeId> {
        if node.kind != "send" || node.node(0).is_some_and(|receiver| receiver.kind != "self") {
            return Ok(returned);
        }
        let (Some(record), Some(name)) =
            (self.entered_contents(ctx, node), sym(node.children.get(1)))
        else {
            return Ok(returned);
        };
        let hash = self.untyped_hash();
        let keys = self.method_keys(ctx, hash, &name, true)?;
        let arguments: Vec<&Tree> = nodes(node)
            .skip(usize::from(node.node(0).is_some()))
            .collect();
        if let Some((answer, _)) = self.queried(ctx, node, record, &keys, &arguments)? {
            return Ok(answer);
        }
        if self.only(&keys, KEY_READ) {
            return Ok(self
                .held_entry(ctx.clone(), node, record, &arguments, returned)?
                .0);
        }
        Ok(returned)
    }

    /// The contents the body was entered with, where nothing it ran before
    /// `node` may have changed them.
    fn entered_contents(&self, ctx: &Context, node: &Tree) -> Option<TypeId> {
        let method = ctx.method.as_ref()?;
        let def_node = method.def_node();
        let record = self.specialization_arguments(def_node)?.self_contents?;
        let body = def_node.node(if def_node.kind == "defs" { 3 } else { 2 })?;
        let start = expression_begin(node)? as usize;
        untouched_before(body, node, start).then_some(record)
    }
}

fn untouched_before(scope: &Tree, node: &Tree, start: usize) -> bool {
    if std::ptr::eq(scope, node) {
        return true;
    }
    if REPEATING.contains(&scope.kind) {
        return false;
    }
    for child in nodes(scope) {
        let Some(range) = child.loc.as_ref().and_then(|loc| loc.expression) else {
            continue;
        };
        let (begin, end) = (range.begin as usize, range.end as usize);
        if begin <= start && start < end {
            return untouched_before(child, node, start);
        }
        if end <= start && touches_self(child) {
            return false;
        }
    }
    true
}

/// Whether `node` may change what `self` holds: a call on it that is not a
/// read, `self` handed on, or code the caller wrote.
fn touches_self(node: &Tree) -> bool {
    match node.kind {
        "yield" | "super" | "zsuper" | "block_pass" | "self" => true,
        "send" | "csend" => {
            let on_self = node.node(0).is_none_or(|receiver| receiver.kind == "self");
            let read = sym(node.children.get(1))
                .is_some_and(|name| READS.contains(&format!("::Hash#{name}").as_str()));
            if on_self && !read {
                return true;
            }
            nodes(node)
                .skip(usize::from(on_self && node.node(0).is_some()))
                .any(touches_self)
        }
        _ => nodes(node).any(touches_self),
    }
}

//! `ObjectStates::Yields`: which blocks are closed, computing the same
//! wherever they run, and what the outer locals a closed block reads held
//! where it was written (`Captures`).

use std::collections::BTreeSet;

use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::construction::{Construction, Context, Pair};
use crate::hash_elements::ClassElement;
use steep_rbs::definition::Res;

pub(crate) const JUMPS: &[&str] = &["break", "next", "redo", "retry", "return"];
pub(crate) const NESTED: &[&str] = &[
    "def",
    "defs",
    "class",
    "module",
    "sclass",
    "block",
    "numblock",
    "while",
    "until",
    "while_post",
    "until_post",
    "for",
];
pub(crate) const OPERATOR_WRITES: &[&str] = &["op_asgn", "or_asgn", "and_asgn"];
pub(crate) const FOREIGN: &[&str] = &[
    "self",
    "ivar",
    "ivasgn",
    "cvar",
    "cvasgn",
    "gvar",
    "gvasgn",
    "super",
    "zsuper",
    "yield",
    "block_pass",
    "def",
    "defs",
    "class",
    "module",
    "sclass",
];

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

/// `LocalReach.each_node`: the nodes of the scope `node` is in, nested
/// scopes left out.
fn each_node<'t>(node: Option<&'t Tree>, f: &mut impl FnMut(&'t Tree)) {
    crate::constructor_bindings::helpers::reach_each_node(node, f)
}

/// `Tap.jumps?`.
pub(crate) fn jumps(node: &Tree) -> bool {
    if NESTED.contains(&node.kind) {
        return false;
    }
    JUMPS.contains(&node.kind) || kids(node).any(jumps)
}

/// `Yields.own?`: the node reads nothing of the scope it is written in but
/// `locals`, literals and absolute constants, or, with `outer`, the outer
/// locals it reads, which it adds there.
fn own(node: &Tree, locals: &BTreeSet<String>, outer: &mut Option<&mut Vec<String>>) -> bool {
    let add = |outer: &mut Option<&mut Vec<String>>, name: String| match outer {
        Some(outer) => {
            if !outer.contains(&name) {
                outer.push(name);
            }
            true
        }
        None => false,
    };
    if node.kind == "self" {
        return add(outer, "self".to_string());
    }
    if FOREIGN.contains(&node.kind) {
        return false;
    }
    if node.kind == "lvar" {
        let Some(name) = name_at(node, 0) else {
            return false;
        };
        return locals.contains(&name) || add(outer, name);
    }
    if OPERATOR_WRITES.contains(&node.kind) {
        if let Some(target) = node.node(0).filter(|t| t.kind == "lvasgn") {
            if !name_at(target, 0).is_some_and(|name| locals.contains(&name)) {
                return false;
            }
        }
    }
    if node.kind == "const" {
        let mut scope = Some(node);
        while let Some(current) = scope.filter(|c| c.kind == "const") {
            scope = current.node(0);
        }
        return scope.is_some_and(|s| s.kind == "cbase");
    }
    if matches!(node.kind, "send" | "csend") && node.node(0).is_none_or(|r| r.kind == "self") {
        return false;
    }
    kids(node).all(|child| own(child, locals, outer))
}

fn plain_params(block: &Tree) -> Option<Vec<String>> {
    let params = block.node(1)?;
    kids(params)
        .map(|param| {
            matches!(param.kind, "arg" | "procarg0")
                .then(|| name_at(param, 0))
                .flatten()
        })
        .collect()
}

/// `Yields.closed_params_of`.
fn closed_params_of(block: &Tree) -> Option<Vec<String>> {
    let names = plain_params(block)?;
    let Some(body) = block.node(2) else {
        return Some(names);
    };
    let mut locals: BTreeSet<String> = names.iter().cloned().collect();
    let mut targets: Vec<*const Tree> = Vec::new();
    each_node(Some(body), &mut |node| {
        if OPERATOR_WRITES.contains(&node.kind) {
            if let Some(target) = node.node(0) {
                targets.push(target as *const Tree);
            }
        }
        if node.kind == "lvasgn" && !targets.contains(&(node as *const Tree)) {
            locals.extend(name_at(node, 0));
        }
    });
    (!jumps(body) && own(body, &locals, &mut None)).then_some(names)
}

/// `Yields.source`: from the block's opening to its end, and a `->`
/// lambda's from the arrow.
pub(crate) fn block_source(block: &Tree, source: &[u8]) -> Option<String> {
    let map = block.loc.as_ref()?;
    let range = if block.node(0).is_some_and(|s| s.kind == "lambda") {
        map.expression?
    } else {
        let (begin, end) = (map.get("begin")?, map.get("end")?);
        steep_syntax::builder::Range::new(begin.begin, end.end)
    };
    Some(
        String::from_utf8_lossy(source.get(range.begin as usize..range.end as usize)?).into_owned(),
    )
}

/// `Yields.parsed`: the block `source` spells, read on its own, the outer
/// `locals` declared ahead of it.
fn parsed(source: &str, locals: &[String]) -> Option<Tree> {
    parsed_with_text(source, locals).map(|(tree, _)| tree)
}

/// `parsed`, with the text its locations index.
fn parsed_with_text(source: &str, locals: &[String]) -> Option<(Tree, String)> {
    let mut text: String = locals
        .iter()
        .filter(|name| *name != "self")
        .map(|name| format!("{name} = nil; "))
        .collect();
    if source.starts_with("->") {
        text.push_str(source);
    } else {
        text.push_str("proc ");
        text.push_str(source);
    }
    let tree = steep_syntax::parse(text.as_bytes(), "(closed block)").ok()??;
    let tree = match tree.kind {
        "begin" => match tree.children.last() {
            Some(Child::Node(last)) => last.clone(),
            _ => return None,
        },
        _ => tree,
    };
    (tree.kind == "block").then_some((tree, text))
}

/// `Yields.closed_params`: the parameters of a block that computes the same
/// wherever it runs, its source read again the same way.
pub(crate) fn closed_params(block: &Tree, source: &[u8]) -> Option<Vec<String>> {
    if block.kind != "block" {
        return None;
    }
    let names = closed_params_of(block)?;
    let written = parsed(&block_source(block, source)?, &[])?;
    (closed_params_of(&written).as_ref() == Some(&names)).then_some(names)
}

/// `Yields.captured`: the block's plain parameters and the outer locals its
/// body reads, where that is all it reads of its scope.
fn captured(block: &Tree) -> Option<(Vec<String>, Vec<String>)> {
    if block.kind != "block" {
        return None;
    }
    let names = plain_params(block)?;
    let Some(body) = block.node(2) else {
        return Some((names, Vec::new()));
    };
    let mut locals: BTreeSet<String> = names.iter().cloned().collect();
    each_node(Some(body), &mut |node| {
        if node.kind == "lvasgn" {
            locals.extend(name_at(node, 0));
        }
    });
    let mut outer = Vec::new();
    if jumps(body) || !own(body, &locals, &mut Some(&mut outer)) {
        return None;
    }
    if outer
        .iter()
        .any(|name| locals.contains(name) && !names.contains(name))
    {
        return None;
    }
    Some((names, outer))
}

/// `Yields.params_under`: the parameters of `block`, closed under
/// `captures`.
pub(crate) fn params_under(
    block: &Tree,
    source: &[u8],
    captures: &[(String, TypeId)],
) -> Option<Vec<String>> {
    if captures.is_empty() {
        return closed_params(block, source);
    }
    let (names, outer) = captured(block)?;
    let mut outer_set: Vec<&String> = outer.iter().collect();
    outer_set.sort();
    let mut keys: Vec<&String> = captures.iter().map(|(name, _)| name).collect();
    keys.sort();
    if outer.is_empty() || outer_set != keys {
        return None;
    }
    let written = parsed(&block_source(block, source)?, &outer)?;
    let (_, written_outer) = captured(&written)?;
    let mut written_set: Vec<&String> = written_outer.iter().collect();
    written_set.sort();
    (written_set == outer_set).then_some(names)
}

/// A closed block read again from its source, and its parameters closed
/// under `captures` (`Yields.params_under`). No block where they are not.
/// Which memo `Yields.replayed` followed the yielded object through.
enum Followed {
    Memo(String),
    Element,
    ElementOnClass(ClassElement),
    MemoOnClass(String, String),
}

pub(crate) fn closed_block(
    source: &str,
    captures: &[(String, TypeId)],
) -> Option<(Option<Tree>, Vec<String>)> {
    let outer: Vec<String> = captures.iter().map(|(name, _)| name.clone()).collect();
    let (block, text) = parsed_with_text(source, &outer)?;
    match params_under(&block, text.as_bytes(), captures) {
        Some(names) => Some((Some(block), names)),
        None => Some((None, Vec::new())),
    }
}

impl Construction<'_, '_> {
    /// `Yields.replayed_value`: the closed block written as `source`, its
    /// body checked with its parameters holding `values` and its outer
    /// locals what `captures` says, where that fits `declared`.
    pub(crate) fn replayed_value(
        &mut self,
        ctx: &Context,
        source: Option<&str>,
        values: &[&Tree],
        declared: TypeId,
        captures: &[(String, TypeId)],
    ) -> Res<TypeId> {
        let Some(source) = source else {
            return Ok(declared);
        };
        let outer: Vec<String> = captures.iter().map(|(name, _)| name.clone()).collect();
        let Some((block, text)) = parsed_with_text(source, &outer) else {
            return Ok(declared);
        };
        let Some(names) = params_under(&block, text.as_bytes(), captures) else {
            return Ok(declared);
        };
        let typed = values.len() == names.len()
            && values.iter().all(|value| {
                !matches!(value.kind, "splat" | "block_pass")
                    && self.typing.borrow().type_of(value).is_some()
            });
        if !typed {
            return Ok(declared);
        }
        let block = Box::new(block);
        let body: Option<*const Tree> = block.node(2).map(|body| body as *const Tree);
        self.typing.borrow_mut().keep(block);
        let Some(body) = body else {
            return Ok(self.base_of(|k| k.nil));
        };
        let mut inner = ctx.clone();
        if let Some((_, self_type)) = captures.iter().find(|(name, _)| name == "self") {
            inner.self_type = *self_type;
        }
        let mut env = (*inner.env).clone();
        for (name, ty) in captures.iter().filter(|(name, _)| name != "self") {
            env = env.assign_local_variable(name, *ty, None);
        }
        for (name, value) in names.iter().zip(values) {
            let ty = self.typing.borrow().type_of(value).expect("a typed value");
            env = env.assign_local_variable(name, ty, None);
        }
        let inner = inner.with_env(env);
        self.typing.borrow_mut().new_child();
        // SAFETY: the tree is kept by the typing for as long as the check.
        let returned = self.synthesize(&inner, unsafe { &*body }, None, false);
        self.typing.borrow_mut().take_child();
        self.fitted(ctx, returned?.0, declared)
    }

    /// `Yields.fitted`: `ty` where it is one of `declared`, read with each
    /// type parameter as its bound, else `declared`.
    pub(crate) fn fitted(&mut self, ctx: &Context, ty: TypeId, declared: TypeId) -> Res<TypeId> {
        let mut variables = Vec::new();
        crate::send::free_var_names(&self.builder.factory.steep, declared, &mut variables);
        let any = self.any();
        let (names, bounds): (Vec<_>, Vec<_>) = ctx
            .type_variables
            .iter()
            .filter(|(name, _)| variables.contains(name))
            .map(|&(name, bound)| (name, bound.unwrap_or(any)))
            .unzip();
        let bounded = if names.is_empty() {
            declared
        } else {
            let substitution = crate::types::Substitution::build(&names, &bounds);
            self.builder.factory.steep.apply(declared, &substitution)
        };
        Ok(if self.check_relation(ctx, ty, bounded)?.success() {
            ty
        } else {
            declared
        })
    }

    /// `Yields.called`: `proc.call(…)` on a proc made from a closed block,
    /// a `yield` to it.
    pub(crate) fn yields_called(
        &mut self,
        ctx: &Context,
        node: &Tree,
        returned: TypeId,
    ) -> Res<TypeId> {
        if node.kind != "send" || name_at(node, 1).as_deref() != Some("call") {
            return Ok(returned);
        }
        let Some(receiver) = node.node(0) else {
            return Ok(returned);
        };
        let Some(proc) = self.typing.borrow().type_of(receiver) else {
            return Ok(returned);
        };
        let steep = &self.builder.factory.steep;
        let Some(closed) = steep
            .closed_proc_digest(proc)
            .and_then(|digest| steep.closed_sources.get(digest))
            .cloned()
        else {
            return Ok(returned);
        };
        let values: Vec<&Tree> = node.children[2..]
            .iter()
            .filter_map(|child| match child {
                Child::Node(value) => Some(value),
                _ => None,
            })
            .collect();
        self.replayed_value(
            ctx,
            Some(&closed.source),
            &values,
            returned,
            &closed.captures,
        )
    }

    /// `Yields.at_yield`: what a `yield` answers, and the env it leaves, in
    /// a body checked under a call that wrote a closed block.
    pub(crate) fn at_yield(&mut self, ctx: Context, node: &Tree, declared: TypeId) -> Res<Pair> {
        let (left, value) = self.replayed(&ctx, node)?;
        let ty = match value {
            Some(value) => self.fitted(&ctx, value, declared)?,
            None => self.yielded_value(&ctx, node, declared)?,
        };
        Ok((ty, left))
    }

    fn yielded_value(&mut self, ctx: &Context, node: &Tree, declared: TypeId) -> Res<TypeId> {
        let Some(method) = &ctx.method else {
            return Ok(declared);
        };
        let Some(arguments) = self.specialization_arguments(method.def_node()) else {
            return Ok(declared);
        };
        let values: Vec<&Tree> = crate::local_assignments::nodes(node).collect();
        self.replayed_value(
            ctx,
            arguments.block_source.as_deref(),
            &values,
            declared,
            &arguments.captures,
        )
    }

    /// `Yields.replayed`: the env a `yield` of a memo's object leaves: the
    /// block's body checked there, its parameter holding the object, and
    /// the memo left holding what the block left the parameter holding.
    /// With it, what the body answered.
    fn replayed(&mut self, ctx: &Context, node: &Tree) -> Res<(Context, Option<TypeId>)> {
        let unchanged = || Ok((ctx.clone(), None));
        let Some(method) = &ctx.method else {
            return unchanged();
        };
        let Some(source) = self
            .specialization_arguments(method.def_node())
            .and_then(|arguments| arguments.block_source.clone())
        else {
            return unchanged();
        };
        let values: Vec<&Tree> = crate::local_assignments::nodes(node).collect();
        let Some((Some(block), names)) = closed_block(&source, &[]) else {
            return unchanged();
        };
        let ([value], [_]) = (values.as_slice(), names.as_slice()) else {
            return unchanged();
        };
        let ivar = match crate::hash_elements::on_self(value) {
            true => self.tracked_memo(ctx, value)?,
            false => None,
        };
        let found = if let Some(ivar) = ivar {
            let ty = self.typing.borrow().type_of(value);
            ty.and_then(|ty| crate::types::state_in(&self.builder.factory.steep, ty))
                .map(|state| (state, Followed::Memo(ivar)))
        } else if let Some(state) = self.hash_element_followed(ctx, value)? {
            Some((state, Followed::Element))
        } else if let Some(found) = self.hash_element_on_class(ctx, value)? {
            Some((found.state, Followed::ElementOnClass(found)))
        } else {
            self.class_memo_on_class(ctx, value)?
                .map(|(singleton, ivar, state)| (state, Followed::MemoOnClass(singleton, ivar)))
        };
        let Some((state, followed)) = found else {
            return Ok((self.unfollowed(ctx, value), None));
        };
        let name = crate::tap::parameter(&block).ok_or("a closed block's parameter")?;
        let block = Box::new(block);
        let body: Option<*const Tree> = block.node(2).map(|body| body as *const Tree);
        self.typing.borrow_mut().keep(block);
        let inner = ctx.with_env(ctx.env.assign_local_variable(&name, state, None));
        self.typing.borrow_mut().new_child();
        // SAFETY: the tree is kept by the typing for as long as the check.
        let pair = body.map(|body| self.synthesize(&inner, unsafe { &*body }, None, false));
        self.typing.borrow_mut().take_child();
        let (answered, inner) = match pair.transpose()? {
            Some(pair) => (pair.0, pair.1),
            None => (self.base_of(|k| k.nil), inner),
        };
        let steep = &self.builder.factory.steep;
        let left = inner
            .env
            .name(&name)
            .and_then(|ty| crate::types::state_in(steep, ty));
        let mut env = (*ctx.env).clone();
        env.ivars = inner.env.ivars.clone();
        env.class_states = inner.env.class_states.clone();
        let ctx = ctx.with_env(env);
        let back = self.builder.factory.steep.kids(state)[0];
        let ctx = match followed {
            Followed::Element => self.hash_element_left_by(ctx, value, left.unwrap_or(back))?,
            Followed::ElementOnClass(found) => {
                self.hash_element_left_on_class(ctx, &found, left.unwrap_or(back))?
            }
            Followed::MemoOnClass(singleton, ivar) => {
                crate::hash_elements::with_class_ivar(ctx, &singleton, &ivar, left)
            }
            Followed::Memo(ivar) => {
                let left = left
                    .or_else(|| ctx.env.declared_ivar(&ivar))
                    .unwrap_or_else(|| self.base_of(|k| k.any));
                self.remembered_as(ctx, value, &ivar, left)
            }
        };
        Ok((ctx, Some(answered)))
    }

    /// `Yields.unfollowed`: a block yielded a class's object by its name,
    /// which the replay does not follow, may change it: what the env knew
    /// of that class, `self` included, is known no longer.
    fn unfollowed(&mut self, ctx: &Context, value: &Tree) -> Context {
        let Some(receiver) = value
            .node(0)
            .filter(|r| value.kind == "send" && r.kind == "const")
        else {
            return ctx.clone();
        };
        let Some(singleton) = self.typing.borrow().type_of(receiver) else {
            return ctx.clone();
        };
        let any = self.base_of(|k| k.any);
        let steep = &self.builder.factory.steep;
        if steep.kind(singleton) != steep.k.singleton {
            return ctx.clone();
        }
        if singleton != ctx.self_type() {
            let mut env = (*ctx.env).clone();
            env.class_states
                .shift_remove(steep.types.text(steep.atom(singleton)));
            return ctx.with_env(env);
        }
        let known: Vec<String> = ctx
            .env
            .ivars
            .iter()
            .filter(|&(_, &ty)| {
                crate::types::state_in(steep, ty).is_some()
                    || steep.kind(ty) == steep.k.record
                    || steep.kind(ty) == steep.k.nil
            })
            .map(|(ivar, _)| ivar.clone())
            .collect();
        let declared: Vec<(String, TypeId)> = known
            .into_iter()
            .map(|ivar| {
                let ty = ctx.env.declared_ivar(&ivar).unwrap_or(any);
                (ivar, ty)
            })
            .collect();
        ctx.with_env(ctx.env.refine_types(&[], &declared, &[]))
    }

    /// `Yields.captures`: what each outer local `block` reads holds where it
    /// is written, or none where one of them holds what may change.
    pub(crate) fn captures(
        &mut self,
        block: &Tree,
        block_self: Option<TypeId>,
    ) -> Vec<(String, TypeId)> {
        let Some((_, outer)) = captured(block) else {
            return Vec::new();
        };
        if outer.is_empty() {
            return Vec::new();
        }
        let mut reads: Vec<(String, &Tree)> = Vec::new();
        each_node(block.node(2), &mut |node| {
            if node.kind == "lvar" {
                if let Some(name) = name_at(node, 0) {
                    if outer.contains(&name) && !reads.iter().any(|(known, _)| *known == name) {
                        reads.push((name, node));
                    }
                }
            }
        });
        let mut captures = Vec::new();
        for name in &outer {
            if name == "self" {
                let steep = &self.builder.factory.steep;
                match block_self {
                    Some(ty)
                        if steep.kind(ty) == steep.k.name_instance
                            || steep.kind(ty) == steep.k.object_state =>
                    {
                        captures.push((name.clone(), ty));
                        continue;
                    }
                    _ => return Vec::new(),
                }
            }
            let read = reads
                .iter()
                .find(|(known, _)| known == name)
                .map(|&(_, node)| node);
            let ty = read.and_then(|read| self.typing.borrow().type_of(read));
            let Some(ty) = ty else { return Vec::new() };
            if !self.state_value(ty) || assigned_after(self.source.tree, block, name) {
                return Vec::new();
            }
            captures.push((name.clone(), ty));
        }
        captures
    }
}

/// `Yields.assigned_after?`: the body `block` is written in assigns `name`
/// after it.
fn assigned_after(root: &Tree, block: &Tree, name: &str) -> bool {
    let Some(scope) = enclosing_scope(root, block) else {
        return true;
    };
    let Some(start) = block
        .loc
        .as_ref()
        .and_then(|loc| loc.expression)
        .map(|range| range.end)
    else {
        return true;
    };
    let body = if scope.kind == "defs" {
        scope.node(3)
    } else {
        scope.node(2)
    };
    let mut found = false;
    each_node(body, &mut |node| {
        let assigned = match node.kind {
            "lvasgn" => name_at(node, 0),
            "op_asgn" | "or_asgn" | "and_asgn" => {
                node.node(0).and_then(|target| name_at(target, 0))
            }
            _ => None,
        };
        let begin = node
            .loc
            .as_ref()
            .and_then(|loc| loc.expression)
            .map(|range| range.begin);
        if assigned.as_deref() == Some(name) && begin.is_some_and(|begin| begin >= start) {
            found = true;
        }
    });
    found
}

/// `Yields.enclosing_scope`: the innermost `def` the block is written in.
fn enclosing_scope<'t>(node: &'t Tree, block: &Tree) -> Option<&'t Tree> {
    let range = node.loc.as_ref()?.expression?;
    let target = block.loc.as_ref()?.expression?;
    if !(range.begin <= target.begin && target.end <= range.end) {
        return None;
    }
    let inner = kids(node).find_map(|child| enclosing_scope(child, block));
    inner.or_else(|| matches!(node.kind, "def" | "defs").then_some(node))
}

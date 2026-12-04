//! `op_asgn`, `or_asgn` and `and_asgn`, which Ruby types by rewriting the
//! node around its own children (`node.updated`), and
//! `ObjectStates::ClassMemos.or_assigned` for `@x ||= value`.

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::construction::{sym, Construction, Context, Pair, UNSUPPORTED};
use crate::contents::Arm;
use crate::local_assignments::nodes;
use crate::logic::LogicTyping;

pub(crate) fn made(kind: &'static str, children: Vec<Child>, like: &Tree) -> Tree {
    Tree {
        kind,
        children,
        loc: like.loc.clone(),
    }
}

/// The node children of a made node that Ruby shares with the original,
/// each paired with the original it copies.
pub(crate) struct Copy<'t> {
    pub(crate) tree: Box<Tree>,
    pub(crate) shared: Vec<(&'t Tree, Vec<usize>)>,
}

impl Copy<'_> {
    fn at(&self, path: &[usize]) -> &Tree {
        let mut node: &Tree = &self.tree;
        for &index in path {
            node = match &node.children[index] {
                Child::Node(child) => child,
                _ => unreachable!("a made node's path"),
            };
        }
        node
    }
}

impl Construction<'_, '_> {
    /// Types a made node whose shared children are typed as the originals.
    pub(crate) fn synthesize_made(
        &mut self,
        ctx: &Context,
        copy: Copy<'_>,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        for (original, path) in &copy.shared {
            self.typing.borrow().share(original, copy.at(path));
        }
        let result = self.synthesize(ctx, &copy.tree, hint, false);
        let mut typing = self.typing.borrow_mut();
        for (_, path) in &copy.shared {
            typing.unshare(copy.at(path));
        }
        typing.keep(copy.tree);
        result
    }

    pub(crate) fn synthesize_op_asgn(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let lhs = node.node(0).ok_or("op_asgn target")?;
        let op = match node.children.get(1) {
            Some(Child::Sym(op)) => op.clone(),
            _ => return Err("op_asgn operator".to_string()),
        };
        let rhs = node.node(2).ok_or("op_asgn value")?;
        let variable = match lhs.kind {
            "lvasgn" => Some("lvar"),
            "ivasgn" => Some("ivar"),
            "cvasgn" => Some("cvar"),
            "gvasgn" => Some("gvar"),
            _ => None,
        };
        let (ty, ctx) = if let Some(variable) = variable {
            let var = made(variable, lhs.children[..1].to_vec(), lhs);
            let send = made(
                "send",
                vec![Child::Node(var), Child::Sym(op), Child::Node(rhs.clone())],
                rhs,
            );
            let tree = made(
                lhs.kind,
                vec![lhs.children[0].clone(), Child::Node(send)],
                node,
            );
            let copy = Copy {
                tree: Box::new(tree),
                shared: vec![(rhs, vec![1, 2])],
            };
            let (ty, ctx) = self.synthesize_made(ctx, copy, hint)?;
            let ctx = if lhs.kind == "lvasgn" {
                self.with_accumulated_finals(&ctx, node)?
            } else {
                ctx
            };
            (ty, ctx)
        } else if lhs.kind == "send" {
            let name = sym(lhs.children.get(1)).ok_or("op_asgn method")?;
            let new_rhs = made(
                "send",
                vec![
                    Child::Node(lhs.clone()),
                    Child::Sym(op),
                    Child::Node(rhs.clone()),
                ],
                rhs,
            );
            let mut children = vec![
                lhs.children[0].clone(),
                Child::Sym(format!("{name}=").into_bytes()),
            ];
            children.extend(lhs.children[2..].iter().cloned());
            children.push(Child::Node(new_rhs));
            let last = children.len() - 1;
            let mut shared = vec![(lhs, vec![last, 0]), (rhs, vec![last, 2])];
            for (index, child) in lhs.children.iter().enumerate() {
                if let Child::Node(child) = child {
                    if index != 1 {
                        shared.push((child, vec![index]));
                    }
                }
            }
            let copy = Copy {
                tree: Box::new(made("send", children, lhs)),
                shared,
            };
            self.synthesize_made(ctx, copy, hint)?
        } else {
            let (_, ctx) = self.synthesize(ctx, rhs, None, false)?;
            (self.any(), ctx)
        };
        self.typing.borrow_mut().add_typing(node, ty);
        Ok((ty, ctx))
    }

    pub(crate) fn synthesize_or_and_asgn(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let asgn = node.node(0).ok_or("or_asgn target")?;
        let rhs = node.node(1).ok_or("or_asgn value")?;
        let (ty, ctx) = match asgn.kind {
            "lvasgn" => {
                let (ty, ctx) = self.synthesize(ctx, rhs, hint, false)?;
                self.lvasgn_typed(&ctx, asgn, ty)?
            }
            "ivasgn" | "cvasgn" => self.or_assigned(ctx, node, asgn, rhs, hint)?,
            "gvasgn" => {
                let (ty, ctx) = self.synthesize(ctx, rhs, hint, false)?;
                self.gvasgn(ctx, asgn, ty)?
            }
            "send" => {
                let name = sym(asgn.children.get(1)).ok_or("or_asgn method")?;
                let mut children = vec![
                    asgn.children[0].clone(),
                    Child::Sym(format!("{name}=").into_bytes()),
                ];
                children.extend(asgn.children[2..].iter().cloned());
                children.push(Child::Node(rhs.clone()));
                let last = children.len() - 1;
                let mut shared = vec![(asgn, vec![0]), (rhs, vec![1, last])];
                for (index, child) in asgn.children.iter().enumerate() {
                    if let Child::Node(child) = child {
                        if index != 1 {
                            shared.push((child, vec![1, index]));
                        }
                    }
                }
                let setter = made("send", children, node);
                let kind = if node.kind == "or_asgn" { "or" } else { "and" };
                let tree = made(
                    kind,
                    vec![Child::Node(asgn.clone()), Child::Node(setter)],
                    node,
                );
                let copy = Copy {
                    tree: Box::new(tree),
                    shared,
                };
                self.synthesize_made(ctx, copy, hint)?
            }
            _ => return Ok(self.fallback_to_any(node, ctx.clone())),
        };
        self.typing.borrow_mut().add_typing(node, ty);
        Ok((ty, ctx))
    }

    /// `ObjectStates::ClassMemos.or_assigned`.
    fn or_assigned(
        &mut self,
        ctx: &Context,
        node: &Tree,
        asgn: &Tree,
        rhs: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let name = sym(asgn.children.first()).ok_or("ivar name")?;
        let current = ctx.env.name(&name);
        let declared = ctx.env.declared_ivar(&name);
        let mut arm = match node.kind {
            "or_asgn" => self.or_arm(current, declared),
            _ => None,
        };
        let settled = arm.is_none() && self.settled_memo_answers(ctx, node, asgn, rhs)?;
        if settled {
            arm = Some(Arm::Then);
        }
        self.typing.borrow_mut().add_arm(node, arm);
        let (mut ty, after) = self.synthesize(ctx, rhs, declared.or(hint), false)?;
        if settled {
            ty = self.settled_memo_value(&after, rhs, ty)?;
        }
        if arm == Some(Arm::Else) {
            return Ok((current.ok_or("a set memo")?, ctx.clone()));
        }
        let pair = self.ivasgn(&after, asgn, &name, ty)?;
        if arm == Some(Arm::Then)
            && ctx.method.is_none()
            && self.is_kind(ctx.self_type(), |k| k.singleton)
        {
            return Err(format!("{UNSUPPORTED} `ClassMemos.born`"));
        }
        Ok(pair)
    }

    /// `ClassMemos.or_arm`: the arm a memo's current type decides.
    fn or_arm(&mut self, current: Option<TypeId>, declared: Option<TypeId>) -> Option<Arm> {
        let current = current?;
        if declared.is_some_and(|d| self.builder.factory.steep.same(current, d)) {
            return None;
        }
        if self.is_kind(current, |k| k.nil) {
            return Some(Arm::Then);
        }
        if self.is_kind(current, |k| k.singleton) || self.is_kind(current, |k| k.record) {
            return Some(Arm::Else);
        }
        None
    }

    /// `SettledMemo.answers?`. `only_writer?` and `KeyedMemo`'s
    /// `written_while_built?` read the constructor binding registry, a
    /// Phase 3 store, empty here: no method body is known to write the ivar.
    fn settled_memo_answers(
        &mut self,
        ctx: &Context,
        node: &Tree,
        asgn: &Tree,
        rhs: &Tree,
    ) -> Res<bool> {
        let instance = ctx.self_type();
        if node.kind != "or_asgn"
            || asgn.kind != "ivasgn"
            || !self.is_kind(instance, |k| k.name_instance)
            || ctx.method.is_none()
        {
            return Ok(false);
        }
        let class: steep_rbs::definition::Name = self.atom_text(instance).into();
        match self.builder.factory.builder.build_instance(&class) {
            Err(error) if error.starts_with("Unknown name") => return Err(error),
            Err(_) => return Ok(false),
            Ok(_) => {}
        }
        self.reads_settled(ctx, instance, rhs)
    }

    /// `KeyedMemo.reads_settled?`, where no method has a known body.
    fn reads_settled(&mut self, ctx: &Context, instance: TypeId, node: &Tree) -> Res<bool> {
        if matches!(
            node.kind,
            "gvar" | "nth_ref" | "back_ref" | "const" | "cvar"
        ) {
            return Ok(false);
        }
        if node.kind == "send" && node.node(0).is_some_and(own_class) {
            let name = sym(node.children.get(1)).ok_or("method name")?;
            let class = self.atom_text(instance);
            let k = self.builder.factory.steep.k.singleton;
            let singleton = self.builder.factory.steep.intern(k, &class, &[]);
            if !self.method_settled(ctx, singleton, &name)? {
                return Ok(false);
            }
            for argument in nodes(node).skip(1) {
                if !self.reads_settled(ctx, instance, argument)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        if own_class(node) {
            return Ok(false);
        }
        if node.kind == "send" && node.node(0).is_none_or(|r| r.kind == "self") {
            let name = sym(node.children.get(1)).ok_or("method name")?;
            if !self.method_settled(ctx, instance, &name)? {
                return Ok(false);
            }
        }
        for child in nodes(node) {
            if !self.reads_settled(ctx, instance, child)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `KeyedMemo.method_settled?`, where `ObjectStates.resolved_body`
    /// finds no body: what a method of the intrinsic tables answers from
    /// its arguments alone.
    fn method_settled(&mut self, ctx: &Context, ty: TypeId, name: &str) -> Res<bool> {
        if name == "new" && self.is_kind(ty, |k| k.singleton) {
            return Err(format!("{UNSUPPORTED} `KeyedMemo.built_settled?`"));
        }
        let keys = self.method_keys(ctx, ty, name, true)?;
        Ok(keys.len() == 1 && self.folder.borrow_mut().self_independent(&keys[0]))
    }

    /// `SettledMemo.value`.
    fn settled_memo_value(&mut self, ctx: &Context, node: &Tree, ty: TypeId) -> Res<TypeId> {
        if matches!(node.kind, "begin" | "kwbegin") {
            if let Some(Child::Node(last)) = node.children.last() {
                let recorded = self.typing.borrow().type_of(last).unwrap_or(ty);
                return self.settled_memo_value(ctx, last, recorded);
            }
        }
        if node.kind != "if" {
            return self.literal_operand_type(ctx, Some(node), ty);
        }
        let dead = self.typing.borrow().dead_nodes();
        let mut values = Vec::new();
        for child in node.children.iter().skip(1) {
            match child {
                Child::Node(arm) => {
                    if is_dead(&dead, arm) {
                        continue;
                    }
                    let recorded = self.typing.borrow().type_of(arm).unwrap_or(ty);
                    values.push(self.settled_memo_value(ctx, arm, recorded)?);
                }
                _ => values.push(self.base_of(|k| k.nil)),
            }
        }
        Ok(if values.len() == 1 { values[0] } else { ty })
    }
}

/// `OutsideReads.own_class?`: `self.class`.
fn own_class(node: &Tree) -> bool {
    node.kind == "send"
        && sym(node.children.get(1)).as_deref() == Some("class")
        && node.node(0).is_some_and(|r| r.kind == "self")
}

/// `Flow#dead?`: within a node reported unreachable or a dead clause.
fn is_dead(dead: &[*const Tree], node: &Tree) -> bool {
    let Some(range) = node.loc.as_ref().and_then(|l| l.expression) else {
        return false;
    };
    dead.iter().any(|&other| {
        // SAFETY: dead nodes are nodes of the tree being checked.
        let other = unsafe { &*other };
        other
            .loc
            .as_ref()
            .and_then(|l| l.expression)
            .is_some_and(|o| o.begin <= range.begin && range.end <= o.end)
    })
}

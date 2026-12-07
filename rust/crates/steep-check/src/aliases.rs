//! `ObjectStates::Aliases`: one object under several names in a body
//! (felixefelip/rbs_infer#660):
//!
//! ```ruby
//! catalog = Catalog.new          # Catalog{@lookups: {}}, built here
//! Admin.new(catalog).clear       # Admin's @catalog is that object
//! Reader.new(catalog).label      # so `catalog` holds what `clear` left
//! ```
//!
//! Each object carries an `Id` (`ObjectState#origin`), as an object at run
//! time carries its `object_id`: the call of this body that answered it,
//! and where in that answer it sat. An `Id` is written as the node's
//! address, then each step of the path (`/@ivar`, `/0`).

use std::collections::{BTreeMap, BTreeSet};

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use crate::construction::{Construction, Context};
use crate::constructor_bindings::canon::Sym;
use crate::exits::pair_body;
use crate::local_assignments::{each_node, mentions, sym};
use crate::method_context::MethodContext;
use crate::object_states::refine_local;
use crate::types::{state_in, state_ivars, state_origin, with_origin, with_state_ivars, Steep};

type Origin = String;

fn id_of(node: &Tree, path: &[String]) -> Origin {
    let mut id = format!("{:x}", node as *const Tree as usize);
    for step in path {
        id.push('/');
        id.push_str(step);
    }
    id
}

/// The node an `Id` was minted at.
fn node_of(origin: &str) -> *const Tree {
    let address = origin.split('/').next().unwrap_or("");
    usize::from_str_radix(address, 16).unwrap_or(0) as *const Tree
}

/// `Aliases.each_labeled`: each object state `ty` holds, at any depth, that
/// carries an origin.
pub(crate) fn each_labeled(steep: &Steep, ty: TypeId, out: &mut Vec<TypeId>) {
    let kind = steep.kind(ty);
    if kind == steep.k.object_state {
        if state_origin(steep, ty).is_some() {
            out.push(ty);
        }
        for (_, value) in state_ivars(steep, ty) {
            each_labeled(steep, value, out);
        }
    } else if kind == steep.k.union || kind == steep.k.intersection || kind == steep.k.tuple {
        for &member in steep.kids(ty) {
            each_labeled(steep, member, out);
        }
    }
}

/// `Aliases.labeled?`.
pub(crate) fn labeled(steep: &Steep, ty: TypeId) -> bool {
    let mut found = Vec::new();
    each_labeled(steep, ty, &mut found);
    !found.is_empty()
}

/// `Aliases.each_origin`.
pub(crate) fn each_origin(steep: &Steep, ty: TypeId) -> BTreeSet<Origin> {
    let mut found = Vec::new();
    each_labeled(steep, ty, &mut found);
    found
        .iter()
        .filter_map(|&state| state_origin(steep, state))
        .collect()
}

/// `Aliases.origin_of`.
fn origin_of(steep: &Steep, ty: TypeId) -> Option<Origin> {
    state_in(steep, ty).and_then(|state| state_origin(steep, state))
}

/// `Aliases.states_of`: the labeled states `ty` holds, by origin, the last
/// one written winning.
fn states_of(steep: &Steep, ty: TypeId) -> BTreeMap<Origin, TypeId> {
    let mut found = Vec::new();
    each_labeled(steep, ty, &mut found);
    found
        .into_iter()
        .filter_map(|state| state_origin(steep, state).map(|origin| (origin, state)))
        .collect()
}

/// `Aliases.replaced`: `ty` with each object whose origin `table` names
/// replaced by what it holds for it.
fn replaced(steep: &mut Steep, ty: TypeId, table: &BTreeMap<Origin, TypeId>) -> TypeId {
    let kind = steep.kind(ty);
    if kind == steep.k.object_state {
        if let Some(current) = state_origin(steep, ty).and_then(|origin| table.get(&origin)) {
            if *current != ty {
                return *current;
            }
        }
        let ivars = state_ivars(steep, ty);
        let moved: Vec<(String, TypeId)> = ivars
            .iter()
            .map(|(ivar, value)| (ivar.clone(), replaced(steep, *value, table)))
            .collect();
        if moved == ivars {
            return ty;
        }
        return with_state_ivars(steep, ty, moved);
    }
    if kind == steep.k.union || kind == steep.k.intersection || kind == steep.k.tuple {
        let members = steep.kids(ty).to_vec();
        let moved: Vec<TypeId> = members
            .iter()
            .map(|&member| replaced(steep, member, table))
            .collect();
        if moved == members {
            return ty;
        }
        return map_members(steep, ty, &moved);
    }
    ty
}

/// `map_type` over a union, an intersection or a tuple.
fn map_members(steep: &mut Steep, ty: TypeId, members: &[TypeId]) -> TypeId {
    let kind = steep.kind(ty);
    if kind == steep.k.union {
        steep.union(members)
    } else if kind == steep.k.intersection {
        steep.intersection(members)
    } else {
        let atom = steep.types.text(steep.atom(ty)).to_string();
        steep.intern(kind, &atom, members)
    }
}

/// `Aliases.minted`: `ty` with each origin replaced by what `mint` answers
/// for it and the path it sits at.
fn minted(
    steep: &mut Steep,
    ty: TypeId,
    path: &[String],
    mint: &mut dyn FnMut(&str, &[String]) -> Option<Origin>,
) -> TypeId {
    let kind = steep.kind(ty);
    if kind == steep.k.object_state {
        let ivars: Vec<(String, TypeId)> = state_ivars(steep, ty)
            .into_iter()
            .map(|(ivar, value)| {
                let mut deeper = path.to_vec();
                deeper.push(ivar.clone());
                (ivar, minted(steep, value, &deeper, mint))
            })
            .collect();
        let origin = state_origin(steep, ty).and_then(|origin| mint(&origin, path));
        let state = with_state_ivars(steep, ty, ivars);
        return with_origin(steep, state, origin.as_deref());
    }
    if kind == steep.k.union || kind == steep.k.intersection {
        let members: Vec<TypeId> = steep.kids(ty).to_vec();
        let members: Vec<TypeId> = members
            .iter()
            .map(|&member| minted(steep, member, path, mint))
            .collect();
        return map_members(steep, ty, &members);
    }
    if kind == steep.k.tuple {
        let members: Vec<TypeId> = steep.kids(ty).to_vec();
        let members: Vec<TypeId> = members
            .iter()
            .enumerate()
            .map(|(index, &member)| {
                let mut deeper = path.to_vec();
                deeper.push(index.to_string());
                minted(steep, member, &deeper, mint)
            })
            .collect();
        return map_members(steep, ty, &members);
    }
    ty
}

/// `Aliases.relabeled`: `after`, what a call left an object `before` stood
/// for, with the origin of each object `before` held at the same place.
pub(crate) fn relabeled(steep: &mut Steep, before: TypeId, after: TypeId) -> TypeId {
    if !labeled(steep, before) {
        return after;
    }
    let kind = steep.kind(after);
    if kind == steep.k.object_state {
        if steep.kind(before) != steep.k.object_state
            || steep.kids(before)[0] != steep.kids(after)[0]
        {
            return after;
        }
        let held = state_ivars(steep, before);
        let ivars: Vec<(String, TypeId)> = state_ivars(steep, after)
            .into_iter()
            .map(
                |(ivar, value)| match held.iter().find(|(name, _)| *name == ivar) {
                    Some(&(_, before)) => (ivar, relabeled(steep, before, value)),
                    None => (ivar, value),
                },
            )
            .collect();
        let origin = state_origin(steep, before).or_else(|| state_origin(steep, after));
        let state = with_state_ivars(steep, after, ivars);
        return with_origin(steep, state, origin.as_deref());
    }
    if kind == steep.k.intersection {
        let Some(state) = state_in(steep, before) else {
            return after;
        };
        let members: Vec<TypeId> = steep.kids(after).to_vec();
        let members: Vec<TypeId> = members
            .iter()
            .map(|&member| {
                if steep.kind(member) == steep.k.object_state {
                    relabeled(steep, state, member)
                } else {
                    member
                }
            })
            .collect();
        return steep.intersection(&members);
    }
    after
}

impl Construction<'_, '_> {
    /// `Aliases.entered_whole?`: whether parameter `name` enters as it
    /// arrived: held, or mentioned once, kept in an ivar of `self` this body
    /// follows, so the object is one under two names, both followed.
    pub(crate) fn entered_whole(
        &mut self,
        method: &MethodContext,
        self_type: Option<TypeId>,
        name: &str,
    ) -> Res<bool> {
        let analyses = self.analyses(method);
        if analyses.held_locals.held(name) {
            return Ok(true);
        }
        let def_node = method.def_node();
        let Some(body) = pair_body(def_node) else {
            return Ok(false);
        };
        let Some(self_type) = self_type else {
            return Ok(false);
        };
        let steep = &self.builder.factory.steep;
        if steep.kind(self_type) != steep.k.name_instance || mentions(body, name) != 1 {
            return Ok(false);
        }
        let mut mention = None;
        each_node(body, &mut |node| {
            if mention.is_none()
                && node.kind == "lvar"
                && sym(node.children.first()).as_deref() == Some(name)
            {
                mention = Some(node);
            }
        });
        let Some(mention) = mention else {
            return Ok(false);
        };
        let Some(ivar) = analyses
            .value_uses
            .kept_in(mention, method.name == "initialize")
        else {
            return Ok(false);
        };
        Ok(self.held_ivars_on(self_type, method)?.held(&ivar))
    }

    /// `Aliases.labeled`: an object a call of this body answers, where the
    /// body follows it, carries the call as its origin.
    pub(crate) fn aliases_labeled(
        &mut self,
        ctx: &Context,
        node: &Tree,
        ty: TypeId,
    ) -> Res<TypeId> {
        let steep = &self.builder.factory.steep;
        if steep.kind(ty) != steep.k.object_state
            || !(self.held_value(ctx, node)? || self.aliases_kept(node))
        {
            return Ok(ty);
        }
        let origin = id_of(node, &[]);
        Ok(with_origin(
            &mut self.builder.factory.steep,
            ty,
            Some(&origin),
        ))
    }

    /// `Aliases.kept?`: `node` is a value pushed onto a local whose contents
    /// this body reads to the end.
    fn aliases_kept(&self, node: &Tree) -> bool {
        self.source
            .accumulators
            .kept
            .contains(&(node as *const Tree))
    }

    /// `Aliases.bound`: the ivars `bindings` binds from an argument holding
    /// an object of this body, carrying that object's origin.
    pub(crate) fn aliases_bound(
        &mut self,
        ty: TypeId,
        bindings: &BTreeMap<Sym, usize>,
        arguments: &[&Tree],
    ) -> TypeId {
        let steep = &self.builder.factory.steep;
        if steep.kind(ty) != steep.k.object_state {
            return ty;
        }
        let held = state_ivars(steep, ty);
        let mut ivars = Vec::new();
        for (ivar, value) in &held {
            let argument = bindings
                .get(&Sym::new(ivar))
                .and_then(|&index| arguments.get(index));
            let origin = argument
                .and_then(|argument| self.typing.borrow().type_of(argument))
                .and_then(|argument| origin_of(&self.builder.factory.steep, argument));
            let steep = &mut self.builder.factory.steep;
            let value = match origin {
                Some(origin) if steep.kind(*value) == steep.k.object_state => {
                    with_origin(steep, *value, Some(&origin))
                }
                _ => *value,
            };
            ivars.push((ivar.clone(), value));
        }
        if ivars == held {
            return ty;
        }
        with_state_ivars(&mut self.builder.factory.steep, ty, ivars)
    }

    /// `Aliases.reminted_call`: what the call `node` answered, with each
    /// object it holds that was not handed to it carrying an `Id` of this
    /// call. None where `node` may run more than once.
    pub(crate) fn aliases_reminted(
        &mut self,
        ctx: &Context,
        node: &Tree,
        answer: TypeId,
        receiver_type: TypeId,
        arguments: &[&Tree],
    ) -> TypeId {
        if !labeled(&self.builder.factory.steep, answer) {
            return answer;
        }
        let mut known = self.handed_origins(arguments);
        known.extend(each_origin(&self.builder.factory.steep, receiver_type));
        let repeated = match ctx.method.clone() {
            Some(method) => self.analyses(&method).value_uses.repeated(node),
            None => true,
        };
        let mut mint = |origin: &str, path: &[String]| {
            if known.contains(origin) {
                Some(origin.to_string())
            } else if repeated {
                None
            } else {
                Some(id_of(node, path))
            }
        };
        minted(&mut self.builder.factory.steep, answer, &[], &mut mint)
    }

    /// `Aliases.handed_origins`: the objects of this body the values of
    /// `arguments` hold.
    fn handed_origins(&self, arguments: &[&Tree]) -> BTreeSet<Origin> {
        let typing = self.typing.borrow();
        let mut origins = BTreeSet::new();
        for argument in crate::local_assignments::argument_values(arguments) {
            if let Some(ty) = typing.type_of(argument) {
                origins.extend(each_origin(&self.builder.factory.steep, ty));
            }
        }
        origins
    }

    /// `Aliases.handed_on`: each local handed to a call settled to what
    /// holds under any name, but one whose object `answer` carries, which
    /// is followed under both names; and every other local holding an
    /// object an argument handed on settled too.
    pub(crate) fn handed_on(
        &mut self,
        ctx: Context,
        arguments: &[&Tree],
        answer: Option<TypeId>,
    ) -> Res<Context> {
        let values = crate::local_assignments::argument_values(arguments);
        let locals: Vec<String> = values
            .iter()
            .filter(|value| value.kind == "lvar")
            .filter_map(|value| crate::construction::sym(value.children.first()))
            .collect();
        let mut kept = answer
            .map(|answer| each_origin(&self.builder.factory.steep, answer))
            .unwrap_or_default();
        let kept_arguments: Vec<&Tree> = arguments
            .iter()
            .copied()
            .filter(|argument| self.aliases_kept(argument))
            .collect();
        kept.extend(self.handed_origins(&kept_arguments));
        let mut ctx = ctx;
        for name in locals {
            let Some(ty) = ctx.env.name(&name) else {
                continue;
            };
            if origin_of(&self.builder.factory.steep, ty)
                .is_some_and(|origin| kept.contains(&origin))
            {
                continue;
            }
            let settled = self.settled(&ctx, ty)?;
            ctx = refine_local(ctx, &name, settled, &mut self.builder.factory.steep);
        }
        let elsewhere: BTreeSet<Origin> = self
            .handed_origins(arguments)
            .difference(&kept)
            .cloned()
            .collect();
        self.settled_elsewhere(ctx, &elsewhere)
    }

    /// `Aliases.settled_elsewhere`: each local holding one of `origins`
    /// settled, the object having gone where no name here follows it.
    pub(crate) fn settled_elsewhere(
        &mut self,
        ctx: Context,
        origins: &BTreeSet<Origin>,
    ) -> Res<Context> {
        if origins.is_empty() {
            return Ok(ctx);
        }
        let locals: Vec<(String, TypeId)> = ctx
            .env
            .locals
            .iter()
            .map(|(name, &(ty, _))| (name.clone(), ty))
            .collect();
        let mut ctx = ctx;
        for (name, ty) in locals {
            let mut found = Vec::new();
            each_labeled(&self.builder.factory.steep, ty, &mut found);
            let mut table = BTreeMap::new();
            for state in found {
                let Some(origin) = state_origin(&self.builder.factory.steep, state)
                    .filter(|o| origins.contains(o))
                else {
                    continue;
                };
                let settled = self.settled(&ctx, state)?;
                table.insert(origin, settled);
            }
            if table.is_empty() {
                continue;
            }
            let moved = replaced(&mut self.builder.factory.steep, ty, &table);
            ctx = refine_local(ctx, &name, moved, &mut self.builder.factory.steep);
        }
        Ok(ctx)
    }

    /// `Aliases.current`: `ty`, as pushed, with each object it holds as it
    /// stands now: as a name here holds it, as it was where only the array
    /// holds it, and settled where every name that held it let it go.
    pub(crate) fn aliases_current(&mut self, ctx: &Context, ty: TypeId) -> Res<TypeId> {
        let mut table: BTreeMap<Origin, TypeId> = BTreeMap::new();
        let held: Vec<TypeId> = ctx
            .env
            .locals
            .values()
            .map(|&(ty, _)| ty)
            .chain(ctx.env.ivars.values().copied())
            .collect();
        for held in held {
            let mut found = Vec::new();
            each_labeled(&self.builder.factory.steep, held, &mut found);
            for state in found {
                if let Some(origin) = state_origin(&self.builder.factory.steep, state) {
                    table.entry(origin).or_insert(state);
                }
            }
        }
        let mut found = Vec::new();
        each_labeled(&self.builder.factory.steep, ty, &mut found);
        for state in found {
            let Some(origin) = state_origin(&self.builder.factory.steep, state) else {
                continue;
            };
            if table.contains_key(&origin) {
                continue;
            }
            let now = if self.source.accumulators.kept.contains(&node_of(&origin)) {
                state
            } else {
                self.settled(ctx, state)?
            };
            table.insert(origin, now);
        }
        Ok(replaced(&mut self.builder.factory.steep, ty, &table))
    }

    /// `Aliases.spread`: every name holding an object `ty` holds, at any
    /// depth, holding it as `ty` does.
    pub(crate) fn aliases_spread(&mut self, ctx: Context, ty: TypeId) -> Context {
        let table = states_of(&self.builder.factory.steep, ty);
        self.spread_states(ctx, table)
    }

    /// `Aliases.spread_answer`: `spread` of what a call answered, but for
    /// each object it answers as the receiver held it going in.
    pub(crate) fn aliases_spread_answer(
        &mut self,
        ctx: Context,
        answer: TypeId,
        receiver_type: TypeId,
    ) -> Context {
        let held = states_of(&self.builder.factory.steep, receiver_type);
        let table: BTreeMap<Origin, TypeId> = states_of(&self.builder.factory.steep, answer)
            .into_iter()
            .filter(|(origin, state)| {
                !held
                    .get(origin)
                    .is_some_and(|&h| self.builder.factory.steep.same(h, *state))
            })
            .collect();
        self.spread_states(ctx, table)
    }

    fn spread_states(&mut self, ctx: Context, table: BTreeMap<Origin, TypeId>) -> Context {
        if table.is_empty() {
            return ctx;
        }
        let locals: Vec<(String, TypeId)> = ctx
            .env
            .locals
            .iter()
            .filter_map(|(name, &(local, _))| {
                let moved = replaced(&mut self.builder.factory.steep, local, &table);
                (moved != local).then(|| (name.clone(), moved))
            })
            .collect();
        let ivars: Vec<(String, TypeId)> = ctx
            .env
            .ivars
            .iter()
            .filter_map(|(name, &held)| {
                let moved = replaced(&mut self.builder.factory.steep, held, &table);
                (moved != held).then(|| (name.clone(), moved))
            })
            .collect();
        let mut ctx = ctx;
        for (name, moved) in locals {
            ctx = refine_local(ctx, &name, moved, &mut self.builder.factory.steep);
        }
        for (name, moved) in ivars {
            ctx = self.refine_self_ivar(ctx, &name, moved);
        }
        ctx
    }
}

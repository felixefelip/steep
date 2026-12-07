//! `ObjectStates::Tap`: `Klass.new.tap { |object| … }` hands its block the
//! object `Klass.new` just built, holding what its `initialize` left, and
//! answers what the block left it holding. With `ClassMemos.fresh_state`
//! and the `collection_confined?` it reads.

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::construction::{CallKind, Construction, Context};
use crate::constructor_bindings::canon::Sym;
use crate::constructor_bindings::Use;
use crate::local_assignments::{CLOSURES, REPEATS, SCOPES};

const KEY: &str = "::Kernel#tap";

/// `Accumulators::JUMPS`.
const JUMPS: &[&str] = &["break", "next", "redo", "retry", "return"];

/// `Tap.parameter`: the block's one plain parameter.
pub(crate) fn parameter(block: &Tree) -> Option<String> {
    let params = block.node(1)?;
    let mut nodes = crate::local_assignments::nodes(params);
    let first = nodes.next()?;
    if nodes.next().is_some() || !matches!(first.kind, "arg" | "procarg0") {
        return None;
    }
    match first.children.first() {
        Some(Child::Sym(name)) => Some(String::from_utf8_lossy(name).into_owned()),
        _ => None,
    }
}

/// `Tap.jumps?`: a jump out of the block, past the scopes, closures and
/// loops it would leave only themselves.
pub(crate) fn jumps(node: &Tree) -> bool {
    if SCOPES.contains(&node.kind)
        || CLOSURES.contains(&node.kind)
        || REPEATS.contains(&node.kind)
        || node.kind == "for"
    {
        return false;
    }
    JUMPS.contains(&node.kind) || crate::local_assignments::nodes(node).any(jumps)
}

impl Construction<'_, '_> {
    /// `Tap.receiver_type`.
    pub(crate) fn tap_receiver_type(
        &mut self,
        ctx: &Context,
        block: &Tree,
        receiver: &Tree,
        receiver_type: TypeId,
        method_name: &str,
    ) -> Res<TypeId> {
        let Some(instance) =
            self.tap_fresh_receiver(ctx, block, receiver, receiver_type, method_name)?
        else {
            return Ok(receiver_type);
        };
        let built = {
            let steep = &self.builder.factory.steep;
            crate::types::state_in(steep, receiver_type)
                .map(|state| crate::types::state_ivars(steep, state))
                .unwrap_or_default()
        };
        let Some(mut ivars) = self.fresh_state(ctx, instance)? else {
            return Ok(receiver_type);
        };
        for (ivar, ty) in built {
            match ivars.iter_mut().find(|(name, _)| *name == ivar) {
                Some(slot) => slot.1 = ty,
                None => ivars.push((ivar, ty)),
            }
        }
        if ivars.is_empty() {
            return Ok(receiver_type);
        }
        Ok(crate::types::object_state(
            &mut self.builder.factory.steep,
            instance,
            None,
            ivars,
        ))
    }

    /// `Tap.answered`: the state the block left its parameter holding,
    /// where it is still what the call declares.
    pub(crate) fn tap_answered(
        &mut self,
        ctx: &Context,
        kind: CallKind,
        return_type: TypeId,
        block: &Tree,
        receiver_type: TypeId,
    ) -> Res<TypeId> {
        if kind != CallKind::Typed
            || crate::types::state_in(&self.builder.factory.steep, receiver_type).is_none()
        {
            return Ok(return_type);
        }
        let Some(send) = block.node(0) else {
            return Ok(return_type);
        };
        let Some(receiver) = send.node(0) else {
            return Ok(return_type);
        };
        let method_name = crate::construction::sym(send.children.get(1)).ok_or("method name")?;
        if self
            .tap_fresh_receiver(ctx, block, receiver, receiver_type, &method_name)?
            .is_none()
        {
            return Ok(return_type);
        }
        let Some(exit) = self.typing.borrow().block_exit_of(block) else {
            return Ok(return_type);
        };
        let Some(name) = parameter(block) else {
            return Ok(return_type);
        };
        let steep = &self.builder.factory.steep;
        let Some(state) = exit
            .name(&name)
            .and_then(|t| crate::types::state_in(steep, t))
        else {
            return Ok(return_type);
        };
        let declared = crate::types::state_in(steep, return_type)
            .map_or(return_type, |state| steep.kids(state)[0]);
        Ok(if self.check_relation(ctx, state, declared)?.success() {
            state
        } else {
            return_type
        })
    }

    /// `Tap.fresh_receiver`: the instance a block's receiver is, where it is
    /// `Klass.new` just built, `tap` is Ruby's own, and the block keeps the
    /// object it is handed to itself.
    fn tap_fresh_receiver(
        &mut self,
        ctx: &Context,
        block: &Tree,
        receiver: &Tree,
        receiver_type: TypeId,
        method_name: &str,
    ) -> Res<Option<TypeId>> {
        let Some(name) = parameter(block) else {
            return Ok(None);
        };
        if block.kind != "block" || receiver.kind != "send" || block.node(2).is_some_and(jumps) {
            return Ok(None);
        }
        let instance = {
            let steep = &self.builder.factory.steep;
            let instance = crate::types::state_in(steep, receiver_type)
                .map_or(receiver_type, |state| steep.kids(state)[0]);
            if steep.kind(instance) != steep.k.name_instance {
                return Ok(None);
            }
            instance
        };
        if self.method_keys(ctx, instance, method_name, false)? != [KEY]
            || self.registry.blocked(KEY)
        {
            return Ok(None);
        }
        let built = self.typing.borrow().call_of(receiver).cloned();
        if !built.is_some_and(|call| call.kind == CallKind::Typed && call.initializes) {
            return Ok(None);
        }
        let instance_name = self.atom_text(instance).to_string();
        if !self.fresh(ctx, &instance_name)? {
            return Ok(None);
        }
        let reassigned = crate::held_locals::reassigned_parameters(block);
        let held = crate::held_locals::HeldLocals::of(block, &reassigned);
        Ok(held.held(&name).then_some(instance))
    }

    /// `ClassMemos.fresh_state`'s ivars: what `built_objects` keeps, and
    /// the collections `initialize` sets empty and nothing the project
    /// holds can change.
    pub(crate) fn fresh_state(
        &mut self,
        ctx: &Context,
        instance: TypeId,
    ) -> Res<Option<Vec<(String, TypeId)>>> {
        let name = self.atom_text(instance).to_string();
        let Some(chain) = self.initialize_chain(&name) else {
            return Ok(None);
        };
        let empties: Vec<Sym> = chain
            .iter()
            .flat_map(|(_, body)| body.iter().flat_map(|body| body.empties.iter().cloned()))
            .collect();
        let mut ivars = self.built_objects(ctx, &name, &chain)?;
        let built = ivars.len();
        for ivar in empties {
            if ivars
                .iter()
                .any(|(name, _): &(String, TypeId)| name == ivar.as_str())
            {
                continue;
            }
            if self.collection_confined(ctx, &name, ivar.as_str())? {
                let steep = &mut self.builder.factory.steep;
                let empty = steep.intern(steep.k.tuple, "", &[]);
                match ivars[..built]
                    .iter_mut()
                    .find(|(known, _)| known == ivar.as_str())
                {
                    Some(slot) => slot.1 = empty,
                    None => ivars.push((ivar.as_str().to_string(), empty)),
                }
            }
        }
        Ok(Some(ivars))
    }

    /// `ClassMemos.built_objects`: the objects, the values no call can
    /// change and the hashes and arrays the checker follows that `Klass.new`
    /// called with nothing leaves in its ivars, as its check recorded them.
    fn built_objects(
        &mut self,
        ctx: &Context,
        instance: &str,
        chain: &[crate::built::Link],
    ) -> Res<Vec<(String, TypeId)>> {
        let Some((owner, _)) = chain.first() else {
            return Ok(Vec::new());
        };
        let key = format!("{}.new", owner.trim_start_matches("::"));
        let recorded = self
            .specializations
            .return_type(&key, "()", &mut self.builder.factory)?;
        let steep = &self.builder.factory.steep;
        let Some(state) = recorded.and_then(|ty| crate::types::state_in(steep, ty)) else {
            return Ok(Vec::new());
        };
        let mut kept = Vec::new();
        for (ivar, value) in crate::types::state_ivars(steep, state) {
            let steep = &self.builder.factory.steep;
            if crate::types::state_in(steep, value).is_some()
                || self.fixed(value)
                || self
                    .mutation_held(ctx, instance, &ivar, value, true)?
                    .is_some()
                || (self.fold_tuple(value) && self.array_read_everywhere(ctx, instance, &ivar)?)
            {
                kept.push((ivar, value));
            }
        }
        Ok(kept)
    }

    /// `ClassMemos.collection_confined?`.
    pub(crate) fn collection_confined(
        &mut self,
        ctx: &Context,
        instance: &str,
        ivar: &str,
    ) -> Res<bool> {
        let Some(ancestors) = self.builder.factory.builder.ancestor_chain(instance, false) else {
            return Ok(false);
        };
        let ivar_sym = Sym::new(ivar);
        let mut readers: Vec<String> = Vec::new();
        {
            let bindings = self.bindings.borrow();
            for (ancestor, _) in ancestors {
                for (method, bodies) in bindings.methods_of(&ancestor).into_iter().flatten() {
                    for body in bodies {
                        let Some(body) = body else { return Ok(false) };
                        if body.returns.as_ref() == Some(&ivar_sym) {
                            readers.push(method.as_str().to_string());
                            continue;
                        }
                        let rewritten = body.writes.contains(&ivar_sym)
                            && !body.empties.contains(&ivar_sym)
                            && !body.rebuilds.contains(&ivar_sym);
                        if body.handed.contains(&ivar_sym) || rewritten {
                            return Ok(false);
                        }
                    }
                }
            }
        }
        let mut uses = Vec::new();
        for name in std::iter::once(ivar.to_string()).chain(readers) {
            uses.extend(self.uses_on(ctx, &name, instance, false)?);
        }
        Ok(self.reading_collection_uses(&uses))
    }

    /// `ClassMemos.reading_uses?`.
    pub(crate) fn reading_collection_uses(&self, uses: &[Use]) -> bool {
        uses.iter().all(|usage| {
            if let Some(handed) = &usage.handed {
                return self.reading_collection_uses(handed);
            }
            usage
                .kind
                .as_ref()
                .is_none_or(|kind| kind.as_str() != "escape")
                && usage
                    .called
                    .as_ref()
                    .is_some_and(|called| self.collection_read(called.as_str()))
                && usage
                    .element_calls
                    .iter()
                    .all(|name| !self.element_read_replaced(name.as_str()))
        })
    }

    /// `ClassMemos.collection_read?`.
    fn collection_read(&self, method_name: &str) -> bool {
        if crate::collection_readers::WHOLE.contains(&method_name) {
            return true;
        }
        let suffix = format!("#{method_name}");
        let keys: Vec<&String> = self
            .registry
            .table(crate::literal_method_registry::ITERATION)
            .map(|table| {
                table
                    .entries
                    .iter()
                    .filter(|key| {
                        key.ends_with(&suffix)
                            && crate::iterations::intrinsic(key)
                                .is_some_and(|entry| !entry.writes_elements())
                    })
                    .collect()
            })
            .unwrap_or_default();
        !keys.is_empty() && keys.iter().all(|key| !self.registry.blocked(key))
    }

    /// `ClassMemos.element_read_replaced?`.
    pub(crate) fn element_read_replaced(&self, method_name: &str) -> bool {
        if self.registry.name_blocked(method_name)
            || self.bindings.borrow().defines_any(method_name)
        {
            return true;
        }
        let suffix = format!("#{method_name}");
        self.registry
            .table("Steep::ElementReads")
            .is_some_and(|table| {
                table
                    .watched
                    .iter()
                    .any(|key| key.ends_with(&suffix) && self.registry.blocked(key))
            })
    }
}

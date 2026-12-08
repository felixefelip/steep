//! `ObjectStates.method_effect` (`MethodEffects.of`): what a method does to
//! an instance of a class, read off the body the project writes and the
//! ivars `may_write` says it and the methods it calls on `self` write.
//! Answers none until a postconditions sidecar is loaded, since nothing then
//! says what any method writes. With it, what a call leaves of the object
//! state it was made on (`ObjectStates.changed`).

use std::collections::{BTreeMap, BTreeSet};

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use crate::construction::{Construction, Context};
use crate::constructor_bindings::canon::Sym;
use crate::constructor_bindings::Use;

/// `ObjectStates::Effect`.
#[derive(Clone, Debug)]
pub(crate) struct Effect {
    pub bindings: BTreeMap<Sym, usize>,
    pub writes: BTreeSet<String>,
    pub reads_only: bool,
    pub reader: Option<Sym>,
}

impl Construction<'_, '_> {
    /// `ObjectStates.method_effect` on an instance of `instance`.
    pub(crate) fn method_effect(
        &mut self,
        ctx: &Context,
        instance: &str,
        method_name: &str,
        visiting: &[(String, String)],
    ) -> Res<Option<Effect>> {
        self.method_effect_on(ctx, instance, false, method_name, visiting)
    }

    /// `ObjectStates.method_effect` on an instance of `instance`, or with
    /// `singleton` on its class object.
    pub(crate) fn method_effect_on(
        &mut self,
        ctx: &Context,
        instance: &str,
        singleton: bool,
        method_name: &str,
        visiting: &[(String, String)],
    ) -> Res<Option<Effect>> {
        if self.postconditions.is_empty() {
            return Ok(None);
        }
        let Some((owner, body)) = self.resolved_body_or_owner(instance, singleton, method_name)
        else {
            return Ok(None);
        };
        if let Some(body) = body.as_ref().filter(|b| b.keyed_memo.is_some()) {
            return self.keyed_memo_effect(ctx, instance, singleton, body);
        }
        let Some(body) = body else { return Ok(None) };
        if body.super_args.is_some()
            || self.exposes_self(ctx, instance, singleton, &body, &[Sym::new(method_name)])?
        {
            return Ok(None);
        }
        let rewritten = self.callee_writes(instance, singleton, &body, &[method_name.to_string()]);
        let mut writes: BTreeSet<String> = self
            .postconditions
            .lookup_instance(&owner, method_name)
            .map(|entry| entry.may_write_ivars.iter().cloned().collect())
            .unwrap_or_default();
        writes.extend(rewritten.iter().cloned());
        let mut reads_only = writes.is_empty() && body.self_sends.is_empty();
        if reads_only && body.returns.is_none() {
            let mut deeper = visiting.to_vec();
            deeper.push((instance.to_string(), method_name.to_string()));
            for (ivar, uses) in &body.ivar_uses {
                if !self.reads_ivar(ctx, instance, ivar.as_str(), uses, &deeper)? {
                    reads_only = false;
                    break;
                }
            }
        }
        Ok(Some(Effect {
            bindings: body
                .bindings
                .iter()
                .filter(|(ivar, _)| !rewritten.contains(ivar.as_str()))
                .map(|(ivar, position)| (ivar.clone(), *position))
                .collect(),
            writes,
            reads_only,
            reader: body.returns.clone(),
        }))
    }

    /// `Nested.reads_ivar?`: each use of `ivar` only reads what it holds.
    pub(crate) fn reads_ivar(
        &mut self,
        ctx: &Context,
        instance: &str,
        ivar: &str,
        uses: &[Use],
        visiting: &[(String, String)],
    ) -> Res<bool> {
        if self.reading_collection_uses(uses) {
            return Ok(true);
        }
        let k = self.builder.factory.steep.k.name_instance;
        let back = self.builder.factory.steep.intern(k, instance, &[]);
        let declared = self.declared_on(back, ivar);
        let declared_here = self.declared_ivar(instance, ivar);
        let steep = &self.builder.factory.steep;
        if !declared_here || steep.kind(declared) != steep.k.name_instance {
            return Ok(false);
        }
        let held = steep.types.text(steep.atom(declared)).to_string();
        if held == "::Hash" {
            return Ok(uses
                .iter()
                .all(|usage| self.reading_use(usage, &BTreeSet::new(), false)));
        }
        for usage in uses {
            let receiver = usage
                .kind
                .as_ref()
                .is_some_and(|k| k.as_str() == "receiver");
            let Some(called) = usage.called.as_ref().filter(|_| receiver) else {
                return Ok(false);
            };
            if !self.inspects(ctx, &held, called.as_str(), visiting)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `Nested.inspects?`: `method_name` only reads an instance of
    /// `instance` and hands out nothing it holds.
    fn inspects(
        &mut self,
        ctx: &Context,
        instance: &str,
        method_name: &str,
        visiting: &[(String, String)],
    ) -> Res<bool> {
        if visiting
            .iter()
            .any(|(i, m)| i == instance && m == method_name)
        {
            return Ok(false);
        }
        Ok(self
            .method_effect(ctx, instance, method_name, visiting)?
            .is_some_and(|effect| effect.reads_only && effect.reader.is_none()))
    }
}

impl Construction<'_, '_> {
    /// `ObjectStates.changed`: what a call leaves of the object state it
    /// was made on. No body is checked under its receiver's contents here
    /// (`exit_of`), so it is what the method's effect keeps: the ivars it
    /// does not write that no call can change, all of them where it only
    /// reads, and what it binds from plain arguments.
    pub(crate) fn changed(
        &mut self,
        ctx: &Context,
        state: TypeId,
        method_name: &str,
        arguments: &[&Tree],
        node: &Tree,
    ) -> Res<TypeId> {
        let back = self.builder.factory.steep.kids(state)[0];
        let instance = self.atom_text(back);
        if let Some(exit) = self.exit_of(ctx, node)? {
            let Some(ivars) = crate::call_arguments::exit_types(&exit.ivars) else {
                return Err(format!(
                    "{} a closed block in an exit",
                    crate::construction::UNSUPPORTED
                ));
            };
            let mut kept = Vec::new();
            for (ivar, value) in ivars {
                let tuple =
                    self.builder.factory.steep.kind(value) == self.builder.factory.steep.k.tuple;
                if !tuple || self.collection_confined(ctx, &instance, &ivar)? {
                    kept.push((ivar, value));
                }
            }
            return Ok(crate::types::object_state(
                &mut self.builder.factory.steep,
                back,
                None,
                kept,
            ));
        }
        let Some(effect) = self.method_effect(ctx, &instance, method_name, &[])? else {
            return self.settled(ctx, state);
        };
        let plain = arguments
            .iter()
            .all(|argument| crate::built::plain_argument(argument));
        let rebound = if plain {
            self.bound_values(ctx, &instance, &effect.bindings, arguments, false)?
        } else {
            Vec::new()
        };
        let source = match &effect.reader {
            Some(reader) => self.nested_handed_out(ctx, state, reader.as_str())?,
            None => self.flatten(state),
        };
        let steep = &self.builder.factory.steep;
        let mut ivars: Vec<(String, TypeId)> = crate::types::state_ivars(steep, source)
            .into_iter()
            .filter(|(ivar, value)| {
                !effect.writes.contains(ivar) && (self.fixed(*value) || effect.reads_only)
            })
            .collect();
        for (ivar, value) in rebound {
            match ivars.iter_mut().find(|(held, _)| *held == ivar) {
                Some(slot) => slot.1 = value,
                None => ivars.push((ivar, value)),
            }
        }
        if ivars.is_empty() {
            return Ok(back);
        }
        Ok(crate::types::object_state(
            &mut self.builder.factory.steep,
            back,
            None,
            ivars,
        ))
    }

    /// `Nested.handed_out`: the state with the object it hands out under
    /// `ivar` settled, or forgotten where nothing of it settles.
    fn nested_handed_out(&mut self, ctx: &Context, state: TypeId, ivar: &str) -> Res<TypeId> {
        let steep = &self.builder.factory.steep;
        let back = steep.kids(state)[0];
        let mut ivars = crate::types::state_ivars(steep, state);
        let Some(held) = ivars
            .iter()
            .find(|(name, _)| name == ivar)
            .and_then(|&(_, value)| crate::types::state_in(steep, value))
        else {
            return Ok(state);
        };
        let settled = self.settled(ctx, held)?;
        let kept = crate::types::state_in(&self.builder.factory.steep, settled);
        match kept {
            Some(kept) => {
                if let Some(slot) = ivars.iter_mut().find(|(name, _)| name == ivar) {
                    slot.1 = kept;
                }
            }
            None => ivars.retain(|(name, _)| name != ivar),
        }
        Ok(crate::types::object_state(
            &mut self.builder.factory.steep,
            back,
            None,
            ivars,
        ))
    }
}

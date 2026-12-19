//! `Store#keep` as the checks that compute over the store ask it.

use std::rc::Rc;

use steep_rbs::definition::Res;

use crate::construction::{Construction, Context};
use crate::constructor_bindings::canon::Sym;
use crate::constructor_bindings::registry::StoringClosure;
use crate::constructor_bindings::Use;
use crate::specializations::{Kept, KeptKey};

impl Construction<'_, '_> {
    /// `Store#keep(key)`.
    pub(crate) fn keep(&mut self, ctx: &Context, key: KeptKey) -> Res<Kept> {
        let reader = self.specializations;
        if reader.live.is_none() {
            return self.compute_kept(ctx, &key);
        }
        let value = match reader.kept_value(&key) {
            Some(value) => value,
            None => match reader.keeper_context(&key, ctx) {
                None => self.compute_kept(ctx, &key)?,
                Some(first) => reader.muted(|| self.compute_kept(&first, &key))?,
            },
        };
        reader.keep_value(key, &value);
        Ok(value)
    }

    pub(crate) fn compute_kept(&mut self, ctx: &Context, key: &KeptKey) -> Res<Kept> {
        Ok(match key {
            KeptKey::CallsOn {
                name,
                target,
                singleton,
            } => {
                let calls = self.bindings.borrow().calls_of(name).to_vec();
                Kept::Calls(Rc::new(self.not_elsewhere(ctx, calls, target, *singleton)?))
            }
            KeptKey::RunningClosure(name) => {
                let name = Sym::new(name);
                Kept::Closure(self.with_closures(ctx, |registry, reaching, in_place| {
                    registry.running_closure(&name, reaching, in_place)
                })?)
            }
            KeptKey::StoringClosure(name, ivar) => {
                let (name, ivar) = (Sym::new(name), Sym::new(ivar));
                Kept::Closure(self.with_closures(ctx, |registry, reaching, in_place| {
                    registry.storing_closure(&name, &ivar, reaching, in_place)
                })?)
            }
            KeptKey::MethodEffect {
                instance,
                singleton,
                method_name,
            } => {
                Kept::Effect(self.method_effect_on(ctx, instance, *singleton, method_name, &[])?)
            }
            KeptKey::ForwardedStoringClosure(ivar) => {
                let ivar = Sym::new(ivar);
                Kept::Closure(self.with_closures(ctx, |registry, reaching, in_place| {
                    registry.forwarded_storing_closure(&ivar, reaching, in_place)
                })?)
            }
        })
    }

    /// `Receivers.calls_on`: the calls of `name` whose receiver may be a
    /// value of `target`.
    pub(crate) fn calls_on(
        &mut self,
        ctx: &Context,
        name: &str,
        target: &str,
        singleton: bool,
    ) -> Res<Rc<Vec<Use>>> {
        let key = KeptKey::CallsOn {
            name: name.to_string(),
            target: target.to_string(),
            singleton,
        };
        match self.keep(ctx, key)? {
            Kept::Calls(calls) => Ok(calls),
            _ => Err("calls_on kept something else".to_string()),
        }
    }

    /// `MethodEffects.of`.
    pub(crate) fn kept_effect(
        &mut self,
        ctx: &Context,
        instance: &str,
        singleton: bool,
        method_name: &str,
    ) -> Res<Option<crate::method_effects::Effect>> {
        let key = KeptKey::MethodEffect {
            instance: instance.to_string(),
            singleton,
            method_name: method_name.to_string(),
        };
        match self.keep(ctx, key)? {
            Kept::Effect(effect) => Ok(effect),
            _ => Err("a method effect kept something else".to_string()),
        }
    }

    /// `ClassMemos.running_closure`.
    pub(crate) fn running_closure(
        &mut self,
        ctx: &Context,
        method_name: &Sym,
    ) -> Res<Option<StoringClosure>> {
        self.kept_closure(
            ctx,
            KeptKey::RunningClosure(method_name.as_str().to_string()),
        )
    }

    pub(crate) fn kept_closure(
        &mut self,
        ctx: &Context,
        key: KeptKey,
    ) -> Res<Option<StoringClosure>> {
        match self.keep(ctx, key)? {
            Kept::Closure(closure) => Ok(closure),
            _ => Err("a closure kept something else".to_string()),
        }
    }
}

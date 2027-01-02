//! What `Typing#add_call` records of where a call was made, besides the call
//! itself: the `self` it was made on, the class a specialization keys it by,
//! and the ivars and class states the callee's body is checked under
//! (`Specializations::Arguments.recorded` reads them back).

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use crate::arguments::Arguments;
use crate::construction::{CallKind, CallRecord, Construction, Context};
use crate::constructor_bindings::Sym;
use crate::type_env::ClassState;

#[derive(Clone, Debug, PartialEq)]
pub struct CallFacts {
    pub self_type: TypeId,
    pub exact_self: Option<TypeId>,
    pub keyed_self: Option<TypeId>,
    pub self_ivars: Vec<(String, TypeId)>,
    pub class_states: Vec<(String, ClassState)>,
    /// What the `...` the call passes stands for.
    pub forwarded: Option<Arguments>,
    /// The object handing itself on in the call, with what it holds.
    pub handed_self: Option<TypeId>,
    /// The facts of the call on each class its receiver may be
    /// (`per_receiver`).
    pub receivers: Vec<(TypeId, CallFacts)>,
}

impl CallFacts {
    /// The facts of the call made on `receiver`.
    pub fn on_receiver(mut self, receiver: TypeId) -> CallFacts {
        let at = self.receivers.iter().position(|(ty, _)| *ty == receiver);
        match at {
            Some(at) => self.receivers.swap_remove(at).1,
            None => self,
        }
    }
}

impl Construction<'_, '_> {
    /// The facts `add_call` records for `call`, made where `entered` holds.
    pub(crate) fn call_facts(
        &mut self,
        entered: &Context,
        call: &CallRecord,
        node: &Tree,
        self_type: TypeId,
    ) -> Res<CallFacts> {
        let mut receivers = Vec::new();
        for each in self.per_receiver(call).into_iter().flatten() {
            let facts = self.call_facts(entered, &each, node, self_type)?;
            receivers.push((each.receiver_type, facts));
        }
        Ok(CallFacts {
            receivers,
            self_type,
            exact_self: self.exact_self(entered),
            keyed_self: self.keyed_self(entered, call, node)?,
            self_ivars: self.call_ivars(entered, call)?,
            class_states: self.class_states_of_call(entered, call, node)?,
            forwarded: self.forwarded_arguments(entered, node),
            handed_self: self.handed_self(entered, call, node)?,
        })
    }

    /// The call made on each class its receiver may be, `None` where the
    /// receiver is not a union of classes and their instances or the call
    /// builds an object.
    pub(crate) fn per_receiver(&self, call: &CallRecord) -> Option<Vec<CallRecord>> {
        let steep = &self.builder.factory.steep;
        if call.kind != CallKind::Typed
            || call.initializes
            || call.decl_names.len() != 1
            || steep.kind(call.receiver_type) != steep.k.union
        {
            return None;
        }
        let members = steep.kids(call.receiver_type);
        let classes = members.iter().all(|&receiver| {
            let back = crate::types::state_in(steep, receiver)
                .map_or(receiver, |state| steep.kids(state)[0]);
            steep.kind(back) == steep.k.singleton || steep.kind(back) == steep.k.name_instance
        });
        classes.then(|| {
            members
                .iter()
                .map(|&receiver_type| CallRecord {
                    receiver_type,
                    ..call.clone()
                })
                .collect()
        })
    }

    /// `ObjectStates.self_ivars`: the ivars of `self` whose state the env
    /// knows, but those of a class object a call may rewrite
    /// (`ClassStates.carried`).
    pub(crate) fn self_ivars(&mut self, ctx: &Context) -> Vec<(String, TypeId)> {
        let held: Vec<(String, TypeId)> = {
            let steep = &self.builder.factory.steep;
            ctx.env
                .ivars
                .iter()
                .filter(|(_, &ty)| crate::types::state_in(steep, ty).is_some())
                .map(|(name, &ty)| (name.clone(), ty))
                .collect()
        };
        let self_type = ctx.self_type();
        let steep = &self.builder.factory.steep;
        if steep.kind(self_type) != steep.k.singleton || held.is_empty() {
            return held;
        }
        let singleton = steep.types.text(steep.atom(self_type)).to_string();
        held.into_iter()
            .filter(|(ivar, _)| !self.rewritable(&singleton, ivar))
            .collect()
    }

    /// `ClassStates.rewritable?`: a call made in a class body may reach a
    /// method that writes the class's `ivar`.
    /// `ClassStates.rewritable?`.
    pub(crate) fn rewritable(&mut self, singleton: &str, ivar: &str) -> bool {
        if self.memo_ivars(singleton).contains(&Sym::new(ivar)) {
            return false;
        }
        if self.postconditions.is_empty() {
            return true;
        }
        let Some(ancestors) = self.builder.factory.builder.ancestor_chain(singleton, true) else {
            return true;
        };
        ancestors
            .iter()
            .any(|(name, _)| self.postconditions.may_write(name, ivar, None))
    }

    /// `ObjectStates.call_ivars`: `self_ivars`, with the memos whose value
    /// the env knows that the body may read: all of them where it may hand
    /// `self` on.
    pub(crate) fn call_ivars(
        &mut self,
        ctx: &Context,
        call: &CallRecord,
    ) -> Res<Vec<(String, TypeId)>> {
        let mut ivars: indexmap::IndexMap<String, TypeId> =
            self.entered_self_ivars(ctx).into_iter().collect();
        let memos = self.memo_values(ctx)?;
        if memos.is_empty() {
            return Ok(ivars.into_iter().collect());
        }
        let reach = self.class_reach(ctx, Some(call));
        for (ivar, ty) in memos {
            if reach.observes_self || reach.ivars.contains(&ivar) {
                ivars.insert(ivar, ty);
            }
        }
        Ok(ivars.into_iter().collect())
    }

    /// `ClassStates.of_call`: the class states the env knows that the call's
    /// body names or reaches, `self`'s own among them in a class body.
    pub(crate) fn class_states_of_call(
        &mut self,
        ctx: &Context,
        call: &CallRecord,
        node: &Tree,
    ) -> Res<Vec<(String, ClassState)>> {
        let mut known: indexmap::IndexMap<String, ClassState> = ctx.env.class_states.clone();
        let self_type = ctx.self_type();
        let singleton = {
            let steep = &self.builder.factory.steep;
            (steep.kind(self_type) == steep.k.singleton)
                .then(|| steep.types.text(steep.atom(self_type)).to_string())
        };
        if let Some(singleton) = singleton {
            let mut own: indexmap::IndexMap<String, TypeId> =
                self.class_held(ctx, &singleton)?.into_iter().collect();
            own.extend(self.memo_values(ctx)?);
            if !own.is_empty() || self.hook_call(ctx, node) {
                known.insert(singleton, own.into_iter().collect());
            }
        }
        let ask = self.asks_classes(ctx, known.is_empty());
        let names = self.reaching_names(ctx, call, node, ask);
        Ok(known
            .into_iter()
            .filter(|(name, _)| names.contains(name))
            .collect())
    }

    /// `Specializations.keyed_self`: the class a call is specialized for,
    /// where its body may observe which one it is.
    pub(crate) fn keyed_self(
        &mut self,
        ctx: &Context,
        call: &CallRecord,
        node: &Tree,
    ) -> Res<Option<TypeId>> {
        let exact_self = self.exact_self(ctx);
        let Some(receiver) = self.receiver_self(call, exact_self, node) else {
            return Ok(None);
        };
        let reach = self.class_reach(ctx, Some(call));
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(receiver);
        if kind == steep.k.singleton && (reach.observes_self || !reach.ivars.is_empty()) {
            return Ok(Some(receiver));
        }
        if kind == steep.k.literal && reach.observes_self {
            return Ok(Some(receiver));
        }
        if !reach.observes_self {
            let exact = exact_self.is_some() && self.receives_self(call)
                || crate::types::state_in(&self.builder.factory.steep, call.receiver_type)
                    .is_some();
            let keyed = exact && self.overridden_below(receiver, &call.method_name, &reach);
            return Ok(keyed.then_some(receiver));
        }
        let alike = self.inherited_alike(receiver, &call.method_name, &reach);
        Ok((alike || self.built_as(call.receiver_type, receiver)).then_some(receiver))
    }

    /// `Arguments.receiver_self`: the class a call's receiver is, where it
    /// names exactly one, or the value of a literal one.
    pub(crate) fn receiver_self(
        &mut self,
        call: &CallRecord,
        exact_self: Option<TypeId>,
        node: &Tree,
    ) -> Option<TypeId> {
        if call.kind != CallKind::Typed || call.decl_names.len() != 1 {
            return None;
        }
        let mut receiver = self.literal_receiver(node).unwrap_or(call.receiver_type);
        let steep = &self.builder.factory.steep;
        if steep.kind(receiver) == steep.k.self_type {
            receiver = exact_self?;
        }
        if let Some(state) = crate::types::state_in(steep, receiver) {
            receiver = steep.kids(state)[0];
        }
        let kind = steep.kind(receiver);
        (kind == steep.k.singleton || kind == steep.k.name_instance || kind == steep.k.literal)
            .then_some(receiver)
    }

    /// `Arguments.literal_receiver`: the value a call's receiver holds, where
    /// its node says more than the type the call was resolved on.
    pub(crate) fn literal_receiver(&mut self, node: &Tree) -> Option<TypeId> {
        let node = if node.kind == "block" {
            node.node(0)?
        } else {
            node
        };
        if node.kind != "send" {
            return None;
        }
        let receiver = node.node(0)?;
        let recorded = self.typing.borrow().type_of(receiver);
        let steep = &self.builder.factory.steep;
        match recorded {
            Some(ty) if steep.kind(ty) == steep.k.literal => Some(ty),
            _ => self.written_literal(receiver),
        }
    }

    /// `Arguments.written_literal`: the value an argument written as a
    /// string, symbol, integer or pattern literal is.
    pub(crate) fn written_literal(&mut self, node: &Tree) -> Option<TypeId> {
        let k = self.builder.factory.steep.k;
        let atom = match (node.kind, node.children.first()) {
            ("int", Some(steep_syntax::Child::Int(text))) => format!("i:{text}"),
            ("str", Some(steep_syntax::Child::Str(text))) => {
                format!("s:{}", crate::literal::escape(text))
            }
            ("sym", Some(steep_syntax::Child::Sym(text))) => {
                format!("y:{}", crate::literal::escape(text))
            }
            ("regexp", _) => {
                let children: Vec<&Tree> = crate::local_assignments::nodes(node).collect();
                let (flags, parts) = children.split_last()?;
                return self.literal_regexp(flags, parts);
            }
            _ => return None,
        };
        Some(self.builder.factory.steep.intern(k.literal, &atom, &[]))
    }

    /// `Specializations.inherited_alike?`: every subclass of the receiver's
    /// class runs the same bodies for the methods the call reaches, which
    /// the receiver's class inherits.
    fn inherited_alike(
        &mut self,
        receiver: TypeId,
        called: &str,
        reach: &crate::class_calls::Reach,
    ) -> bool {
        let steep = &self.builder.factory.steep;
        let receiver = if steep.kind(receiver) == steep.k.literal {
            self.builder.literal_back_type(receiver)
        } else {
            receiver
        };
        let steep = &self.builder.factory.steep;
        let singleton = steep.kind(receiver) == steep.k.singleton;
        let name = steep.types.text(steep.atom(receiver)).to_string();
        let owners = |this: &mut Self, class: &str, singleton: bool| -> Vec<Option<String>> {
            reach
                .methods
                .iter()
                .map(|method| {
                    this.resolved_body(class, singleton, method)
                        .map(|(owner, _)| owner)
                })
                .collect()
        };
        match self.resolved_body(&name, singleton, called) {
            Some((owner, _)) if owner != name => {}
            _ => return false,
        }
        let expected = owners(self, &name, singleton);
        let subclasses = self.descendants.primary_subclasses(&name);
        subclasses
            .iter()
            .all(|subclass| owners(self, subclass, false) == expected)
    }

    /// `Specializations.built_as?`: a constructor fixed the receiver as its
    /// class where a subclass could run another body.
    fn built_as(&mut self, receiver_type: TypeId, receiver: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        crate::types::state_in(steep, receiver_type).is_some()
            && self.runs_subclass_bodies(receiver)
    }

    fn receives_self(&self, call: &CallRecord) -> bool {
        let steep = &self.builder.factory.steep;
        steep.kind(call.receiver_type) == steep.k.self_type
    }

    /// Whether a method the one `called` names makes on `self` runs one body
    /// or another by the subclass of the class that defines `called`.
    fn overridden_below(
        &mut self,
        receiver: TypeId,
        called: &str,
        reach: &crate::class_calls::Reach,
    ) -> bool {
        let steep = &self.builder.factory.steep;
        if steep.kind(receiver) != steep.k.name_instance {
            return false;
        }
        let name = steep.types.text(steep.atom(receiver)).to_string();
        let defining = match self.resolved_body(&name, false, called) {
            Some((owner, _)) if !self.builder.factory.builder.env().is_module(&owner) => owner,
            _ => name,
        };
        let subclasses = self.descendants.primary_subclasses(&defining);
        let mut sent = reach.methods.iter().filter(|m| *m != called);
        sent.any(|method| {
            let own = self.resolved_body(&defining, false, method).map(|(o, _)| o);
            subclasses
                .iter()
                .any(|subclass| self.resolved_body(subclass, false, method).map(|(o, _)| o) != own)
        })
    }

    /// Whether a subclass of `receiver`'s class defines a method.
    pub(crate) fn runs_subclass_bodies(&self, receiver: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        let name = steep.types.text(steep.atom(receiver)).to_string();
        let bindings = self.bindings.borrow();
        self.descendants
            .primary_subclasses(&name)
            .iter()
            .any(|subclass| bindings.methods_of(subclass).is_some_and(|m| !m.is_empty()))
    }
}

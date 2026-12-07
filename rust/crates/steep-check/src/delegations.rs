//! Delegation chain narrowing: a call to a forward delegate
//! (`def m; receiver.x; end`) typed as the expanded `host.receiver.x`, so
//! what narrows the chain reaches the call.

use std::cell::RefCell;

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::construction::{CallKind, Construction, Context, Typing, UNSUPPORTED};
use crate::logic::LogicTyping;

thread_local! {
    /// `Thread.current[:steep_delegation_stack]`: the delegates being inlined.
    static INLINING: RefCell<Vec<(String, String)>> = const { RefCell::new(Vec::new()) };
}

/// How many delegates one call inlines through.
const MAX_HOPS: usize = 4;

impl Construction<'_, '_> {
    /// `try_delegation_inline`: the type and context of the expanded call,
    /// where it types without errors.
    pub(crate) fn try_delegation_inline(
        &mut self,
        ctx: &Context,
        node: &Tree,
        receiver: &Tree,
        receiver_type: TypeId,
        method_name: &str,
        hint: Option<TypeId>,
    ) -> Res<Option<(TypeId, Context)>> {
        if self.registries.delegations.is_empty() {
            return Ok(None);
        }
        let Some(class_name) = self.delegation_class_name(receiver_type) else {
            return Ok(None);
        };
        let Some(info) = self
            .registries
            .delegation(&class_name, method_name)
            .cloned()
        else {
            return Ok(None);
        };
        let key = (class_name, method_name.to_string());
        let blocked = INLINING.with(|stack| {
            let stack = stack.borrow();
            stack.contains(&key) || stack.len() >= MAX_HOPS
        });
        if blocked {
            return Ok(None);
        }
        let intermediate = if info.ivar {
            if receiver.kind != "self" {
                return Ok(None);
            }
            Tree {
                kind: "ivar",
                children: vec![Child::Sym(info.receiver_name.as_bytes().to_vec())],
                loc: None,
            }
        } else {
            Tree {
                kind: "send",
                children: vec![
                    Child::Node(receiver.clone()),
                    Child::Sym(info.receiver_name.as_bytes().to_vec()),
                ],
                loc: None,
            }
        };
        let inlined = Box::new(Tree {
            kind: "send",
            children: vec![
                Child::Node(intermediate),
                Child::Sym(info.delegate_method.as_bytes().to_vec()),
            ],
            loc: node.loc.clone(),
        });
        if !info.ivar {
            let copy = inlined
                .node(0)
                .and_then(|send| send.node(0))
                .expect("the receiver");
            self.typing.borrow().share(receiver, copy);
        }

        INLINING.with(|stack| stack.borrow_mut().push(key));
        self.typing.borrow_mut().new_child();
        let result = self.synthesize(ctx, &inlined, hint, false);
        let layer = self.typing.borrow_mut().take_child();
        INLINING.with(|stack| stack.borrow_mut().pop());
        let (ty, after) = match result {
            Ok(pair) if Typing::layer_errors(&layer) == 0 => pair,
            Ok(_) => {
                self.typing.borrow_mut().keep(inlined);
                return Ok(None);
            }
            Err(error) if error.starts_with(UNSUPPORTED) => return Err(error),
            Err(_) => {
                self.typing.borrow_mut().keep(inlined);
                return Ok(None);
            }
        };
        self.typing.borrow_mut().merge(layer);
        self.typing.borrow_mut().add_typing(node, ty);
        self.mirror_inlined_call(&after, node, &inlined, method_name, receiver_type)?;
        self.typing.borrow_mut().keep(inlined);
        Ok(Some((ty, after)))
    }

    /// `mirror_inlined_method_call`: the expanded call recorded on the
    /// original node, under its own name and receiver.
    fn mirror_inlined_call(
        &mut self,
        ctx: &Context,
        original: &Tree,
        inlined: &Tree,
        method_name: &str,
        receiver_type: TypeId,
    ) -> Res<()> {
        let Some(mut record) = self.typing.borrow().call_of(inlined).cloned() else {
            return Ok(());
        };
        match record.kind {
            CallKind::Typed => {
                record.method_name = method_name.to_string();
                record.receiver_type = receiver_type;
                let facts = if !self.specializations.reads_call_facts() {
                    None
                } else {
                    Some(self.call_facts(ctx, &record, original, ctx.self_type())?)
                };
                let mut typing = self.typing.borrow_mut();
                typing.add_call(original, record);
                if let Some(facts) = facts {
                    typing.add_call_facts(original, facts);
                }
            }
            CallKind::Untyped => {
                let any = self.base_of(|k| k.any);
                record.method_name = method_name.to_string();
                record.receiver_type = any;
                record.return_type = any;
                self.typing.borrow_mut().add_call(original, record);
            }
            _ => {}
        }
        Ok(())
    }

    /// `delegation_class_name_from_type`: a class instance, or the first
    /// one an intersection holds.
    fn delegation_class_name(&self, ty: TypeId) -> Option<String> {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind == steep.k.name_instance {
            let name = steep.types.text(steep.atom(ty));
            return Some(name.strip_prefix("::").unwrap_or(name).to_string());
        }
        if kind == steep.k.intersection {
            return steep
                .kids(ty)
                .iter()
                .find_map(|&member| self.delegation_class_name(member));
        }
        None
    }
}

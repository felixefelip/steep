//! `Specializations::Overrides`: the bodies a call may run, where a class
//! the receiver may be at run time overrides the method. With no
//! specializations recorded, a call that may run more than one body
//! answers its own return type joined with what each other body's class
//! declares (`Specializations.overridden_call`).

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use crate::construction::{Construction, Context};

impl Construction<'_, '_> {
    /// `Specializations.specialized_call` under an empty store: the return
    /// type of a typed call that may run another body than its own.
    pub(crate) fn overridden_return(
        &mut self,
        ctx: &Context,
        receiver: Option<&Tree>,
        method_name: &str,
        receiver_type: TypeId,
        decl_names: &[String],
        return_type: TypeId,
    ) -> Res<Option<TypeId>> {
        if is_setter_name(method_name) {
            return Ok(None);
        }
        let Some(runs) = self.runs(ctx, receiver, receiver_type, decl_names)? else {
            return Ok(None);
        };
        if runs.len() < 2 {
            return Ok(None);
        }
        let mut others = Vec::new();
        for (_, receiver) in runs.into_iter().skip(1) {
            let Some(declared) = self.declared_return(ctx, receiver, method_name)? else {
                return Ok(None);
            };
            others.push(declared);
        }
        let mut types = vec![return_type];
        for other in others {
            if !self.check_relation(ctx, other, return_type)?.success() {
                types.push(other);
            }
        }
        Ok(Some(self.builder.factory.steep.union(&types)))
    }

    /// `Overrides#runs`: the bodies the call may run, keyed, each with the
    /// first class the receiver may be that runs it, the receiver's own
    /// first; `None` where one of them is not a body the source names. No
    /// method is harvested from a block, so each class runs the body
    /// `ran_key` finds.
    fn runs(
        &mut self,
        ctx: &Context,
        receiver: Option<&Tree>,
        receiver_type: TypeId,
        decl_names: &[String],
    ) -> Res<Option<Vec<(String, TypeId)>>> {
        let [decl] = decl_names else { return Ok(None) };
        let key = decl.trim_start_matches("::").to_string();
        let steep = &self.builder.factory.steep;
        let state = crate::types::state_in(steep, receiver_type);
        let mut back = state.map_or(receiver_type, |state| steep.kids(state)[0]);
        let exact_self = self.exact_self(ctx);
        if steep.kind(back) == steep.k.self_type {
            back = exact_self.unwrap_or(ctx.self_type());
        }
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(back);
        if kind != steep.k.singleton && kind != steep.k.name_instance {
            return Ok(Some(vec![(key, back)]));
        }
        let singleton = kind == steep.k.singleton;
        let name = steep.types.text(steep.atom(back)).to_string();
        let exact_receiver = match receiver {
            None => exact_self.is_some(),
            Some(r) if r.kind == "self" => exact_self.is_some(),
            Some(r) => r.kind == "const",
        };
        let mut names = vec![name.clone()];
        if state.is_none() && !exact_receiver {
            names.extend(
                self.descendants
                    .primary_subclasses(&name)
                    .iter()
                    .map(|n| n.to_string()),
            );
        }
        let (owner, method) = decl.rsplit_once(['#', '.']).ok_or("a decl's method name")?;
        let mut runs: Vec<(String, TypeId)> = Vec::new();
        for class in names {
            let ty = if class == name {
                back
            } else if singleton {
                let k = self.builder.factory.steep.k.singleton;
                self.builder.factory.steep.intern(k, &class, &[])
            } else {
                self.builder.factory.instance_type(&class)
            };
            if ty != back && !self.admits(ctx, back, ty)? {
                continue;
            }
            let Some(ran) = self.ran_key(&class, singleton, owner, method, &key) else {
                return Ok(None);
            };
            if !runs.iter().any(|(known, _)| *known == ran) {
                runs.push((ran, ty));
            }
        }
        Ok(Some(runs))
    }

    /// `Specializations.exact_self`: with no specialization, `self` where a
    /// class body runs on its one class.
    fn exact_self(&self, ctx: &Context) -> Option<TypeId> {
        let steep = &self.builder.factory.steep;
        (ctx.method.is_none() && steep.kind(ctx.self_type()) == steep.k.singleton)
            .then(|| ctx.self_type())
    }

    /// `Overrides#admits?`: a receiver of a generic type holds only the
    /// subclasses of that type.
    fn admits(&mut self, ctx: &Context, receiver: TypeId, ty: TypeId) -> Res<bool> {
        let steep = &self.builder.factory.steep;
        if steep.kind(receiver) != steep.k.name_instance || steep.kids(receiver).is_empty() {
            return Ok(true);
        }
        Ok(self.check_relation(ctx, ty, receiver)?.success())
    }

    /// `Overrides#ran_key`: the key of the body `class` runs for the decl's
    /// method, the call's own `key` where the decl's class declares it and no
    /// source body does.
    fn ran_key(
        &mut self,
        class: &str,
        singleton: bool,
        decl_owner: &str,
        method: &str,
        key: &str,
    ) -> Option<String> {
        let builder = &mut self.builder.factory.builder;
        let definition = if singleton {
            builder.build_singleton(&class.into())
        } else {
            builder.build_instance(&class.into())
        }
        .ok()?;
        let defined_in = definition.method(method)?.defined_in()?.to_string();
        let found = self.source_key(class, singleton, method);
        if defined_in == decl_owner {
            Some(found.unwrap_or_else(|| key.to_string()))
        } else {
            found
        }
    }

    /// `Overrides#source_key`: the key of the nearest body the source
    /// defines. No definition is conditional with no postconditions.
    fn source_key(&mut self, class: &str, singleton: bool, method: &str) -> Option<String> {
        let ancestors = self
            .builder
            .factory
            .builder
            .ancestor_chain(class, singleton)?;
        let bindings = self.bindings.borrow();
        for (ancestor, on_class) in ancestors {
            let owner = ancestor.trim_start_matches("::");
            let defines = if on_class && method == "new" {
                !bindings.initializers_for(owner).is_empty()
            } else {
                bindings.defines(&ancestor, method, on_class)
            };
            if defines {
                let separator = if on_class { "." } else { "#" };
                return Some(format!("{owner}{separator}{method}"));
            }
        }
        None
    }

    /// `Specializations.declared_return`: the union of what `receiver`'s
    /// overloads of `method_name` return, none where one is generic.
    fn declared_return(
        &mut self,
        ctx: &Context,
        receiver: TypeId,
        method_name: &str,
    ) -> Res<Option<TypeId>> {
        let Some(shape) = self.calculate_interface(ctx, receiver, true)? else {
            return Ok(None);
        };
        let Some(entry) = self.builder.entry(&shape.methods, method_name)? else {
            return Ok(None);
        };
        let mut returns = Vec::new();
        for overload in entry.overloads.iter() {
            let method_type = overload.method_type;
            if !self
                .builder
                .factory
                .steep
                .method_type_params(method_type)
                .is_empty()
            {
                return Ok(None);
            }
            returns.push(self.builder.return_type(method_type));
        }
        Ok(Some(self.builder.factory.steep.union(&returns)))
    }
}

/// `/\w=\z/`.
fn is_setter_name(name: &str) -> bool {
    name.strip_suffix('=')
        .and_then(|rest| rest.chars().last())
        .is_some_and(|c| c.is_alphanumeric() || c == '_')
}

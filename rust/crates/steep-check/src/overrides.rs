//! `Specializations::Overrides`: the bodies a call may run, where a class
//! the receiver may be at run time overrides the method. With no
//! specializations recorded, a call that may run more than one body
//! answers its own return type joined with what each other body's class
//! declares (`Specializations.overridden_call`).

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use crate::construction::{Construction, Context};
use crate::supers::super_call;

impl Construction<'_, '_> {
    /// `Overrides#runs`: the bodies the call may run, keyed, each with the
    /// first class the receiver may be that runs it, the receiver's own
    /// first; `None` where one of them is not a body the source names. No
    /// method is harvested from a block, so each class runs the body
    /// `ran_key` finds.
    pub(crate) fn runs(
        &mut self,
        ctx: &Context,
        node: &Tree,
        receiver: Option<&Tree>,
        receiver_type: TypeId,
        decl_names: &[String],
    ) -> Res<Option<Vec<(String, TypeId)>>> {
        if super_call(node) {
            let [decl] = decl_names else { return Ok(None) };
            let key = decl.trim_start_matches("::").to_string();
            return Ok(Some(vec![(key, receiver_type)]));
        }
        let exact_self = self.exact_self(ctx);
        self.runs_with(
            exact_self,
            ctx.self_type(),
            receiver,
            receiver_type,
            decl_names,
        )
    }

    /// `Overrides#runs` under the `self` facts a call recorded.
    pub(crate) fn runs_with(
        &mut self,
        exact_self: Option<TypeId>,
        self_type: TypeId,
        receiver: Option<&Tree>,
        receiver_type: TypeId,
        decl_names: &[String],
    ) -> Res<Option<Vec<(String, TypeId)>>> {
        let [decl] = decl_names else { return Ok(None) };
        let key = decl.trim_start_matches("::").to_string();
        let steep = &self.builder.factory.steep;
        let state = crate::types::state_in(steep, receiver_type);
        let mut back = state.map_or(receiver_type, |state| steep.kids(state)[0]);
        if steep.kind(back) == steep.k.self_type {
            back = exact_self.unwrap_or(self_type);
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
            if ty != back && !self.admits(back, ty)? {
                continue;
            }
            let Some(ran) = self.ran_key(&class, singleton, owner, method, &key) else {
                return Ok(None);
            };
            for each_key in self.before_defined(&ran) {
                if !runs.iter().any(|(known, _)| *known == each_key) {
                    runs.push((each_key, ty));
                }
            }
        }
        Ok(Some(runs))
    }

    /// `Overrides#defining_key`: the body the call runs, or, where it may
    /// run a block's body or the ancestor's body it overrides, the
    /// ancestor's: the one the call that defines the method runs.
    pub(crate) fn defining_key(
        &mut self,
        exact_self: Option<TypeId>,
        self_type: TypeId,
        receiver: Option<&Tree>,
        receiver_type: TypeId,
        decl_names: &[String],
    ) -> Res<Option<String>> {
        let Some(runs) =
            self.runs_with(exact_self, self_type, receiver, receiver_type, decl_names)?
        else {
            return Ok(None);
        };
        if let [(only, _)] = runs.as_slice() {
            return Ok(Some(only.clone()));
        }
        if let [(first, _), (last, _)] = runs.as_slice() {
            if self.before_defined(first) == [first.clone(), last.clone()] {
                return Ok(Some(last.clone()));
            }
        }
        Ok(None)
    }

    /// `before_defined`: a method a block defines may be called before the
    /// `define_method` runs, which runs the nearest ancestor's body; one no
    /// block of the run defines yet runs only that.
    pub(crate) fn before_defined(&mut self, ran: &str) -> Vec<String> {
        let Some((owner, name, singleton)) = key_parts(ran) else {
            return vec![ran.to_string()];
        };
        let class = owner
            .rsplit("::")
            .next()
            .is_some_and(|last| last.starts_with(|c: char| c.is_ascii_uppercase()));
        if !class || self.source_body(ran, owner, name, singleton) {
            return vec![ran.to_string()];
        }
        let Some(inherited) = self.inherited_body(owner, name, singleton) else {
            return vec![ran.to_string()];
        };
        if self.specializations.harvested(ran) {
            vec![ran.to_string(), inherited]
        } else {
            vec![inherited]
        }
    }

    /// `source_body?`: the source defines `key`'s own body.
    fn source_body(&mut self, key: &str, owner: &str, name: &str, singleton: bool) -> bool {
        self.source_key(&format!("::{owner}"), singleton, name)
            .flatten()
            .is_some_and(|found| found == key)
    }

    /// `inherited_body`: the key of the nearest ancestor's `name` a block
    /// defines, for a method declared on a class whose own body is not
    /// defined yet.
    fn inherited_body(&mut self, owner: &str, name: &str, singleton: bool) -> Option<String> {
        let ancestors = self
            .builder
            .factory
            .builder
            .ancestor_chain(&format!("::{owner}"), singleton)?;
        let separator = if singleton { "." } else { "#" };
        ancestors.into_iter().skip(1).find_map(|(ancestor, _)| {
            let candidate = format!("{}{separator}{name}", ancestor.trim_start_matches("::"));
            self.specializations
                .harvested(&candidate)
                .then_some(candidate)
        })
    }

    /// `Specializations.exact_self`: `self` where a class body runs on its
    /// one class, or where a body is checked under a call that fixed it.
    pub(crate) fn exact_self(&self, ctx: &Context) -> Option<TypeId> {
        let ty = ctx.self_type();
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind != steep.k.singleton && kind != steep.k.name_instance && kind != steep.k.literal {
            return None;
        }
        let Some(method) = &ctx.method else {
            return (kind == steep.k.singleton).then_some(ty);
        };
        let arguments = self.specialization_arguments(method.def_node())?;
        (arguments.self_type == Some(ty)).then_some(ty)
    }

    /// `Overrides#admits?`: a receiver of a generic type holds only the
    /// subclasses of that type.
    fn admits(&mut self, receiver: TypeId, ty: TypeId) -> Res<bool> {
        let steep = &self.builder.factory.steep;
        if steep.kind(receiver) != steep.k.name_instance || steep.kids(receiver).is_empty() {
            return Ok(true);
        }
        let any = self.any();
        let constraints = std::rc::Rc::new(std::cell::RefCell::new(
            crate::subtyping::Constraints::default(),
        ));
        Ok(self
            .builder
            .check(0, ty, receiver, constraints, any, any, any)?
            .success())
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
        let found = self.source_key(class, singleton, method)?;
        if defined_in == decl_owner {
            Some(found.unwrap_or_else(|| key.to_string()))
        } else {
            found
        }
    }

    /// `Overrides#source_key`: the key of the nearest body the source
    /// defines, `None` where that body is defined in a branch its class body
    /// may not take. An alias runs the body it copies, which its class or an
    /// ancestor of it defines, whatever a subclass names the same.
    fn source_key(&mut self, class: &str, singleton: bool, method: &str) -> Option<Option<String>> {
        let Some(ancestors) = self
            .builder
            .factory
            .builder
            .ancestor_chain(class, singleton)
        else {
            return Some(None);
        };
        let bindings = self.bindings.borrow();
        let mut method = method.to_string();
        let mut named = None;
        for (ancestor, on_class) in ancestors {
            let owner = ancestor.trim_start_matches("::");
            let defines = if on_class && method == "new" {
                !bindings.initializers_for(owner).is_empty()
            } else {
                bindings.defines(&ancestor, &method, on_class)
            };
            if !defines {
                continue;
            }
            let conditional = if on_class && method == "new" {
                bindings.conditional(owner, "initialize", false)
            } else {
                bindings.conditional(owner, &method, on_class)
            };
            if conditional {
                return None;
            }
            let separator = if on_class { "." } else { "#" };
            let key = format!("{owner}{separator}{method}");
            if on_class {
                return Some(Some(key));
            }
            let copied = bindings.copied(owner, &method);
            if copied == method {
                return Some(Some(key));
            }
            let key = named.get_or_insert(key);
            if bindings.defines(&ancestor, &copied, false) {
                let sole = bindings.sole_body(owner, &copied);
                let conditional = bindings.conditional(owner, &copied, false);
                return Some(Some(if sole && !conditional {
                    format!("{owner}#{copied}")
                } else {
                    key.clone()
                }));
            }
            method = copied;
        }
        Some(named)
    }

    /// `Specializations.declared_return`: the union of what `receiver`'s
    /// overloads of `method_name` return, none where one is generic.
    pub(crate) fn declared_return(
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

/// `Specializations.method_key_parts`: owner, name and whether the method
/// is the class object's.
pub(crate) fn key_parts(key: &str) -> Option<(&str, &str, bool)> {
    let at = key.rfind(['.', '#'])?;
    Some((&key[..at], &key[at + 1..], &key[at..at + 1] == "."))
}

/// `Specializations.method_key`: the one decl's method, without `::`.
pub(crate) fn specialization_key(decl_names: &[String]) -> Option<String> {
    let [decl] = decl_names else { return None };
    Some(decl.trim_start_matches("::").to_string())
}

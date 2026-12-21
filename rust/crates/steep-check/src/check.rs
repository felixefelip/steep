//! `TypeCheckService.type_check`: a file checked from its top level, with
//! the context Ruby builds for it.

use std::rc::Rc;

use steep_rbs::definition::Res;
use steep_syntax::Tree;

use crate::construction::{Construction, Context};
use crate::type_env::TypeEnv;

const OBJECT: &str = "::Object";

/// `Diagnostic::Ruby::UnknownSelfTypeAnnotation`.
pub const UNKNOWN_SELF_TYPE: &str = "Ruby::UnknownSelfTypeAnnotation";

impl Construction<'_, '_> {
    /// The context `type_check` checks the file at `path` in, and the
    /// annotated `self` the environment does not declare, if any.
    pub fn file_context(&mut self, root: &Tree, path: &str) -> Res<(Context, Option<String>)> {
        let annots = self.module_annotations(&[], root);
        let steep = &self.builder.factory.steep;
        let annotated = annots.self_type.filter(|&ty| {
            let kind = steep.kind(ty);
            kind == steep.k.name_instance || kind == steep.k.singleton
        });
        let mut unknown = None;
        let (module_name, instance_type, module_type) = match annotated {
            Some(ty) => {
                let steep = &self.builder.factory.steep;
                let name = steep.types.text(steep.atom(ty)).to_string();
                let singleton = steep.kind(ty) == steep.k.singleton;
                if self.builder.factory.builder.env().declares_class(&name) {
                    let module_type = if singleton {
                        ty
                    } else {
                        let k = self.builder.factory.steep.k.singleton;
                        self.builder.factory.steep.intern(k, &name, &[])
                    };
                    (name, ty, module_type)
                } else {
                    unknown = Some(name);
                    self.object_types()
                }
            }
            None => self.object_types(),
        };
        let module_name: Rc<str> = Rc::from(module_name.as_str());

        let definition = self.builder.factory.builder.build_instance(&module_name)?;
        let mut env = TypeEnv::default();
        for (name, ty) in &annots.consts {
            env.constant_types.insert(name.clone(), *ty);
        }
        let env = self.import_definition_ivars(env, Some(&definition), false)?;
        let env = env.with_ivar_declarations(&annots.ivars, true);
        let locals: Vec<(String, (steep_types::TypeId, Option<steep_types::TypeId>))> = annots
            .vars
            .iter()
            .map(|(name, ty)| (name.clone(), (*ty, Some(*ty))))
            .collect();
        let mut env = env.merge_locals(&locals);
        for (name, state) in self
            .specializations
            .entering(path, &mut self.builder.factory)?
        {
            env.class_states.insert(name, state);
        }
        if !self.callbacks.is_empty() {
            let entries: Vec<_> = self
                .callbacks
                .toplevel(&module_name)
                .into_iter()
                .cloned()
                .collect();
            let mut updates: Vec<(String, steep_types::TypeId)> = Vec::new();
            for entry in entries {
                for (key, ty) in self.constant_type_updates(&entry.applies_constants) {
                    match updates.iter_mut().find(|(known, _)| *known == key) {
                        Some(slot) => slot.1 = ty,
                        None => updates.push((key, ty)),
                    }
                }
            }
            env.constant_types.extend(updates);
        }
        let env = self.self_method_entry_facts(&annots, &module_name, env);

        let context = Context {
            env: Rc::new(env),
            self_type: instance_type,
            instance_type: Some(instance_type),
            module_type: Some(module_type),
            method: None,
            type_variables: Vec::new(),
            constant_context: Default::default(),
            nesting: None,
            class_name: Some(module_name.clone()),
            instance_definition: Some((module_name.clone(), false)),
            annotated_methods: Rc::from(annots.methods.clone()),
            block_body_type: None,
            reopened_modules: Default::default(),
            break_context: None,
            module_definition: Some(module_name),
            implement_name: None,
            defined: Default::default(),
        };
        Ok((context, unknown))
    }

    fn object_types(&mut self) -> (String, steep_types::TypeId, steep_types::TypeId) {
        let k = self.builder.factory.steep.k;
        let instance = self
            .builder
            .factory
            .steep
            .intern(k.name_instance, OBJECT, &[]);
        let module = self.builder.factory.steep.intern(k.singleton, OBJECT, &[]);
        (OBJECT.to_string(), instance, module)
    }

    /// The entry facts of the method a `@type self_method:` annotation says
    /// the top level is the body of.
    fn self_method_entry_facts(
        &mut self,
        annots: &crate::modules::ModuleAnnots,
        module_name: &str,
        env: TypeEnv,
    ) -> TypeEnv {
        let Some(method) = annots.self_method.as_deref() else {
            return env;
        };
        let Some(facts) = self
            .postconditions
            .lookup_method_entry_facts(module_name, method)
            .cloned()
        else {
            return env;
        };
        let mut convert =
            |list: &[(String, Option<String>)]| -> Vec<(String, steep_types::TypeId)> {
                list.iter()
                    .filter_map(|(key, text)| {
                        Some((key.clone(), self.sidecar_type(text.as_deref()?)?))
                    })
                    .collect()
            };
        let self_methods = convert(&facts.self_methods);
        let consts = convert(&facts.consts);
        if self_methods.is_empty() && consts.is_empty() {
            return env;
        }
        env.with_method_entry_facts(&self_methods, &consts)
    }
}

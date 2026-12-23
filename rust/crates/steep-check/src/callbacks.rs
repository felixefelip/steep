//! `Steep::Callbacks`: the `.steep_callbacks.yml` sidecars, which say that a
//! method `H` runs before a method `M`, and what that proves at `M`'s entry.

use std::collections::BTreeMap;

use crate::postconditions::Raw;

/// `Callbacks::DEFAULT_SIDECAR_GLOB`, as the directory walk reads it.
pub const SIDECAR_NAME: &str = ".steep_callbacks.yml";

/// `Callbacks::Entry`.
#[derive(Clone, Debug, PartialEq)]
pub struct Entry {
    pub class_name: String,
    pub handler_method: Option<String>,
    pub applies_self: Option<String>,
    /// `{ constant => type string }`, in the order the sidecar writes them.
    pub applies_constants: Vec<(String, String)>,
    pub runs_before: Vec<String>,
    pub toplevel: bool,
}

impl Entry {
    /// `Entry.parse`.
    fn parse(row: &Raw) -> Option<Entry> {
        if !matches!(row, Raw::Hash(_)) {
            return None;
        }
        let class_name = row.get("class").str().filter(|s| !s.is_empty())?;
        let handler = row
            .get("apply_postcondition_of")
            .str()
            .filter(|s| !s.is_empty());
        let applies_self = row.get("applies_self").str().filter(|s| !s.is_empty());
        let applies_constants: Vec<(String, String)> = row
            .get("applies_constants")
            .pairs()
            .iter()
            .filter_map(|(name, ty)| {
                let name = name.str().filter(|s| !s.is_empty())?;
                let ty = ty.str().filter(|s| !s.is_empty())?;
                Some((name.to_string(), ty.to_string()))
            })
            .collect();
        let toplevel = matches!(row.get("toplevel"), Raw::Bool(true));
        if handler.is_none() && applies_self.is_none() && applies_constants.is_empty() {
            return None;
        }
        let runs_before: Vec<String> = match row.get("runs_before") {
            Raw::Array(names) => names
                .iter()
                .filter_map(|name| name.str().filter(|s| !s.is_empty()).map(str::to_string))
                .collect(),
            _ => Vec::new(),
        };
        if runs_before.is_empty() && !toplevel {
            return None;
        }
        Some(Entry {
            class_name: class_name.to_string(),
            handler_method: handler.map(str::to_string),
            applies_self: applies_self.map(str::to_string),
            applies_constants,
            runs_before,
            toplevel,
        })
    }
}

/// `Callbacks::Store`.
#[derive(Clone, Debug, Default)]
pub struct Store {
    entries_by_class: BTreeMap<String, Vec<Entry>>,
}

impl Store {
    /// `Callbacks.load`: each sidecar `YAML.safe_load` read, in path order.
    pub fn from_raws(raws: &[Raw]) -> Store {
        let mut store = Store::default();
        for raw in raws {
            let Raw::Array(rows) = raw.get("callbacks") else {
                continue;
            };
            for entry in rows.iter().filter_map(Entry::parse) {
                store
                    .entries_by_class
                    .entry(entry.class_name.clone())
                    .or_default()
                    .push(entry);
            }
        }
        store
    }

    pub fn is_empty(&self) -> bool {
        self.entries_by_class.is_empty()
    }

    pub fn entries(&self, type_name: &str) -> &[Entry] {
        let key = type_name.strip_prefix("::").unwrap_or(type_name);
        self.entries_by_class.get(key).map_or(&[], Vec::as_slice)
    }

    /// `lookup_callbacks_for_method`, in declaration order.
    pub fn for_method(&self, type_name: &str, method_name: &str) -> Vec<&Entry> {
        self.entries(type_name)
            .iter()
            .filter(|entry| entry.runs_before.iter().any(|m| m == method_name))
            .collect()
    }

    /// `toplevel_entries`.
    pub fn toplevel(&self, type_name: &str) -> Vec<&Entry> {
        self.entries(type_name)
            .iter()
            .filter(|entry| entry.toplevel)
            .collect()
    }
}

/// `ConstantNarrowing.type_name_keys`: a constant as a relative and an
/// absolute name.
pub fn constant_keys(name: &str) -> Vec<String> {
    let relative = name.strip_prefix("::").unwrap_or(name);
    vec![relative.to_string(), format!("::{relative}")]
}

impl crate::construction::Construction<'_, '_> {
    /// `apply_callbacks_for_method`: what the callbacks that run before
    /// `method_name` prove at its entry.
    pub(crate) fn apply_callbacks(
        &mut self,
        ctx: &crate::construction::Context,
        method_name: &str,
        env: crate::type_env::TypeEnv,
    ) -> crate::type_env::TypeEnv {
        if self.callbacks.is_empty() {
            return env;
        }
        let Some(class_name) = ctx.class_name.clone() else {
            return env;
        };
        let entries: Vec<Entry> = self
            .callbacks
            .for_method(&class_name, method_name)
            .into_iter()
            .cloned()
            .collect();
        let mut env = env;
        for entry in entries {
            if let Some(ty) = entry
                .applies_self
                .as_deref()
                .and_then(|t| self.sidecar_type(t))
            {
                env = env.with_refined_self(ty);
            }
            let constants = self.constant_type_updates(&entry.applies_constants);
            if !constants.is_empty() {
                let mut merged = env.clone();
                merged.constant_types.extend(constants);
                env = merged;
            }
            let Some(handler) = entry.handler_method.as_deref() else {
                continue;
            };
            if self.postconditions.is_empty() {
                continue;
            }
            let branch = self
                .postconditions
                .lookup_instance(&entry.class_name, handler)
                .and_then(|entry| entry.unconditional.clone());
            let Some(branch) = branch else { continue };
            let updates: Vec<(String, steep_types::TypeId)> = branch
                .ivars
                .iter()
                .filter_map(|(name, text)| Some((name.clone(), self.sidecar_type(text)?)))
                .collect();
            if !updates.is_empty() {
                env = env.refine_types(&[], &updates, &[]);
            }
        }
        env
    }

    /// `ConstantNarrowing.constant_type_updates`.
    pub(crate) fn constant_type_updates(
        &mut self,
        applies_constants: &[(String, String)],
    ) -> Vec<(String, steep_types::TypeId)> {
        let mut updates: Vec<(String, steep_types::TypeId)> = Vec::new();
        for (name, text) in applies_constants {
            let Some(ty) = self.sidecar_type(text) else {
                continue;
            };
            if !self.markers_resolvable(ty) {
                continue;
            }
            for key in constant_keys(name) {
                match updates.iter_mut().find(|(known, _)| *known == key) {
                    Some(slot) => slot.1 = ty,
                    None => updates.push((key, ty)),
                }
            }
        }
        updates
    }
}

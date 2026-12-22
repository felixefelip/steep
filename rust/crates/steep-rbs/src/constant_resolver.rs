//! `RBS::Resolver::ConstantResolver`: which constant a name means at a point
//! of the program, from the environment's classes, modules, aliases and
//! constant declarations and the ancestors they inherit constants from.

use std::rc::Rc;
use steep_types::collections::HashMap;

use steep_types::{TypeId, Types};

use crate::definition::{AncestorSource, Builder, Entries, Name, Res};

/// `RBS::Resolver::ConstantResolver::Constant`: its absolute name and its
/// RBS type (`singleton(Name)` for a class or module).
#[derive(Clone, Debug, PartialEq)]
pub struct Constant {
    pub name: Name,
    pub ty: TypeId,
}

/// A resolver context, outermost first: each entry a class or module name,
/// or `None` for RBS's `false`.
pub type ContextKey = Vec<Option<Name>>;

type Table = HashMap<String, Option<Constant>>;

pub struct ConstantResolver {
    children: HashMap<Name, Table>,
    toplevel: Table,
    context_constants: HashMap<ContextKey, Option<Rc<Table>>>,
    child_constants: HashMap<Name, Rc<Table>>,
    object: Name,
}

fn last_segment(name: &str) -> &str {
    name.rsplit("::").next().unwrap_or(name)
}

/// The parent of `::A::B`, `::A`; `None` for a top-level name.
fn parent_of(name: &str) -> Option<&str> {
    let index = name.rfind("::")?;
    (index > 0).then(|| &name[..index])
}

impl ConstantResolver {
    /// `ConstantResolver::Table.new`.
    pub fn new(env: &Entries, types: &mut Types) -> Res<ConstantResolver> {
        let mut children: HashMap<Name, Table> = HashMap::default();
        let mut toplevel = Table::default();
        let singleton = types.symbol("ClassSingleton");
        let module_constant = |name: &Name, types: &mut Types| {
            let atom = types.symbol(name);
            Constant {
                name: name.clone(),
                ty: types.intern(singleton, atom, &[]),
            }
        };
        for name in env.class_names() {
            children.insert(name.clone(), Table::default());
        }
        for name in env.class_names() {
            let constant = module_constant(name, types);
            let table = match parent_of(name) {
                Some(parent) => children
                    .get_mut(parent)
                    .ok_or_else(|| format!("{parent} not found by {name}"))?,
                None => &mut toplevel,
            };
            table.insert(last_segment(name).to_string(), Some(constant));
        }
        for alias in &env.alias_order {
            if env
                .alias_target(alias)
                .is_none_or(|target| !env.contains_class(target))
            {
                continue;
            }
            let constant = module_constant(alias, types);
            let table = match parent_of(alias) {
                Some(parent) => {
                    let parent = env.normalize_module_name(parent).ok_or("alias parent")?;
                    children
                        .get_mut(parent.as_str())
                        .ok_or("alias parent table")?
                }
                None => &mut toplevel,
            };
            table.insert(last_segment(alias).to_string(), Some(constant));
        }
        for name in &env.constant_order {
            let (ty, _) = env.constant(name).expect("a declared constant");
            let constant = Constant {
                name: name.clone(),
                ty: *ty,
            };
            let table = match parent_of(name) {
                Some(parent) => children.get_mut(parent).ok_or("constant parent table")?,
                None => &mut toplevel,
            };
            table.insert(last_segment(name).to_string(), Some(constant));
        }
        Ok(ConstantResolver {
            children,
            toplevel,
            context_constants: HashMap::default(),
            child_constants: HashMap::default(),
            object: Rc::from("::Object"),
        })
    }

    pub fn toplevel(&self, name: &str) -> Option<&Constant> {
        self.toplevel.get(name).and_then(|c| c.as_ref())
    }

    /// `table.children(name)`.
    pub fn table_children(&self, name: &str) -> Option<&Table> {
        self.children.get(name)
    }

    /// `ConstantResolver#resolve`: `Err` for a broken context.
    pub fn resolve(
        &mut self,
        builder: &mut Builder<'_>,
        name: &str,
        context: &ContextKey,
    ) -> Res<Option<Constant>> {
        let constants = self
            .constants(builder, context)?
            .ok_or("Broken context is given")?;
        Ok(constants.get(name).cloned().flatten())
    }

    /// `ConstantResolver#resolve_child`.
    pub fn resolve_child(
        &mut self,
        builder: &mut Builder<'_>,
        module: &str,
        name: &str,
    ) -> Res<Option<Constant>> {
        Ok(self
            .children_of(builder, module)?
            .get(name)
            .cloned()
            .flatten())
    }

    fn constants(
        &mut self,
        builder: &mut Builder<'_>,
        context: &ContextKey,
    ) -> Res<Option<Rc<Table>>> {
        if let Some(found) = self.context_constants.get(context) {
            return Ok(found.clone());
        }
        let mut constants = Table::default();
        let last = context.last().cloned().flatten();
        let from = last.clone().unwrap_or_else(|| self.object.clone());
        self.constants_from_ancestors(builder, &from, &mut constants)?;
        if !self.constants_from_context(builder.env(), context, &mut constants) {
            return Ok(None);
        }
        if let Some(typename) = last {
            let constant = match parent_of(&typename) {
                None => self
                    .toplevel
                    .get(last_segment(&typename))
                    .cloned()
                    .ok_or("constant itself")?,
                Some(parent) => self
                    .children
                    .get(parent)
                    .ok_or("constant itself parent")?
                    .get(last_segment(&typename))
                    .cloned()
                    .flatten(),
            };
            constants.insert(last_segment(&typename).to_string(), constant);
        }
        let constants = Rc::new(constants);
        self.context_constants
            .insert(context.clone(), Some(constants.clone()));
        Ok(Some(constants))
    }

    fn constants_from_context(
        &self,
        env: &Entries,
        context: &[Option<Name>],
        constants: &mut Table,
    ) -> bool {
        for last in context.iter().flatten() {
            let Some(normalized) = env.normalize_module_name(last) else {
                return false;
            };
            let Some(children) = self.children.get(normalized.as_str()) else {
                return false;
            };
            constants.extend(children.iter().map(|(k, v)| (k.clone(), v.clone())));
        }
        true
    }

    fn constants_from_ancestors(
        &mut self,
        builder: &mut Builder<'_>,
        module: &str,
        constants: &mut Table,
    ) -> Res<()> {
        let env = builder.env();
        let name = env
            .normalize_module_name(module)
            .ok_or("constants_from_ancestors")?;
        let is_class = env.is_class(&name);
        let object = self
            .children
            .get(&*self.object)
            .cloned()
            .ok_or("Object's children")?;
        constants.extend(object);
        constants.extend(self.toplevel.iter().map(|(k, v)| (k.clone(), v.clone())));
        let ancestors = builder
            .instance_ancestor_sources(&name)
            .ok_or("ancestors")?;
        for (ancestor, source) in ancestors.iter().rev() {
            if *source == AncestorSource::Prepend {
                continue;
            }
            if **ancestor == *self.object && is_class {
                let toplevel = self.toplevel.clone();
                self.children
                    .get_mut(&*self.object)
                    .ok_or("Object")?
                    .extend(toplevel);
            }
            let consts = self
                .children
                .get(&**ancestor)
                .ok_or("ancestor's children")?;
            constants.extend(consts.iter().map(|(k, v)| (k.clone(), v.clone())));
        }
        Ok(())
    }

    /// `ConstantResolver#children`.
    pub fn children_of(&mut self, builder: &mut Builder<'_>, module: &str) -> Res<Rc<Table>> {
        let name: Name = match builder.env().normalize_module_name(module) {
            Some(n) => Rc::from(n.as_str()),
            None => Rc::from(module),
        };
        if let Some(found) = self.child_constants.get(&name) {
            return Ok(found.clone());
        }
        let mut constants = Table::default();
        if self.children.contains_key(&name) {
            let ancestors = builder
                .instance_ancestor_sources(&name)
                .ok_or("ancestors")?;
            for (ancestor, source) in ancestors.iter().rev() {
                if *ancestor == self.object && name != self.object {
                    continue;
                }
                if *source == AncestorSource::Prepend {
                    continue;
                }
                let consts = self
                    .children
                    .get(&**ancestor)
                    .ok_or("ancestor's children")?;
                constants.extend(consts.iter().map(|(k, v)| (k.clone(), v.clone())));
            }
        }
        let constants = Rc::new(constants);
        self.child_constants.insert(name, constants.clone());
        Ok(constants)
    }
}

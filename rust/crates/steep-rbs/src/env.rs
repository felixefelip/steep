//! `RBS::Environment` as far as resolving type names: the names every file
//! declares (`insert_rbs_decl`), `Resolver::TypeNameResolver`, `UseMap`, and
//! `resolve_type_names`, which rewrites each signature with absolute names.

use steep_types::collections::{HashMap, HashSet};

use steep_types::{Symbol, TypeId, Types};

use crate::ast::{Applied, Decl, Member, NameKind, Namespace, Signature, TypeName, UseClause};

/// Where a name is looked up from: the declarations it is nested in, outermost
/// first (RBS's `[outer, inner]` chain).
pub type Context = Vec<TypeName>;

#[derive(Default)]
pub struct Environment {
    /// Class, module, interface and type alias names (`TypeNameResolver#all_names`).
    pub names: HashSet<TypeName>,
    /// Class and module aliases: the old name as written, and where it was written.
    pub aliases: HashMap<TypeName, (TypeName, Context)>,
    /// Every name `use` may import, by its namespace (`UseMap::Table#children`).
    children: HashMap<Namespace, Vec<TypeName>>,
    known: HashSet<TypeName>,
}

impl Environment {
    pub fn new() -> Environment {
        Environment::default()
    }

    pub fn insert(&mut self, signature: &Signature) {
        for decl in &signature.decls {
            self.insert_decl(decl, &Vec::new(), &Namespace::root());
        }
    }

    fn known(&mut self, name: TypeName) {
        if self.known.insert(name.clone()) && !name.namespace.path.is_empty() {
            self.children
                .entry(name.namespace.clone())
                .or_default()
                .push(name);
        }
    }

    fn insert_decl(&mut self, decl: &Decl, context: &Context, namespace: &Namespace) {
        match decl {
            Decl::Class { name, members, .. } | Decl::Module { name, members, .. } => {
                let name = name.with_prefix(namespace);
                self.names.insert(name.clone());
                self.known(name.clone());
                let mut inner_context = context.clone();
                inner_context.push(name.clone());
                let inner_namespace = name.to_namespace();
                for member in members {
                    if let Member::Decl(nested) = member {
                        self.insert_decl(nested, &inner_context, &inner_namespace);
                    }
                }
            }
            Decl::Interface { name, .. } | Decl::TypeAlias { name, .. } => {
                let name = name.with_prefix(namespace);
                self.names.insert(name.clone());
                self.known(name);
            }
            Decl::ClassAlias {
                new_name, old_name, ..
            }
            | Decl::ModuleAlias {
                new_name, old_name, ..
            } => {
                let name = new_name.with_prefix(namespace);
                self.aliases
                    .insert(name.clone(), (old_name.clone(), context.clone()));
                self.known(name);
            }
            Decl::Constant { .. } | Decl::Global { .. } => {}
        }
    }

    /// `signature` with every type name absolute, as `resolve_type_names`
    /// leaves it; a file saying `# resolve-type-names: false` stays as written.
    pub fn resolve(&self, signature: &Signature, types: &mut Types) -> Result<Signature, String> {
        if signature.resolve_type_names == Some(false) {
            return Ok(signature.clone());
        }
        let mut map = HashMap::default();
        for clauses in &signature.uses {
            for clause in clauses {
                match clause {
                    UseClause::Single { name, new_name } => {
                        map.insert(new_name.unwrap_or(name.name), name.absolute());
                    }
                    UseClause::Wildcard { namespace } => {
                        let children =
                            self.children.get(&namespace.absolute()).ok_or_else(|| {
                                format!("use of an unknown namespace {}", namespace.render(types))
                            })?;
                        for child in children {
                            map.insert(child.name, child.clone());
                        }
                    }
                }
            }
        }
        let mut resolver = Resolver {
            env: self,
            map,
            cache: HashMap::default(),
            types,
        };
        let decls = signature
            .decls
            .iter()
            .map(|decl| resolver.declaration(decl, &Vec::new(), &Namespace::root()))
            .collect();
        Ok(Signature {
            resolve_type_names: signature.resolve_type_names,
            uses: signature.uses.clone(),
            decls,
            spans: signature.spans.clone(),
        })
    }
}

struct Resolver<'e, 't> {
    env: &'e Environment,
    map: HashMap<Symbol, TypeName>,
    cache: HashMap<(Context, TypeName), Option<TypeName>>,
    types: &'t mut Types,
}

impl Resolver<'_, '_> {
    fn has(&self, name: &TypeName) -> Option<TypeName> {
        self.env.names.contains(name).then(|| name.clone())
    }

    fn aliased(&self, name: &TypeName) -> Option<TypeName> {
        self.env.aliases.contains_key(name).then(|| name.clone())
    }

    /// `UseMap#resolve`.
    fn use_map(&self, name: &TypeName) -> TypeName {
        if name.is_absolute() {
            return name.clone();
        }
        match name.namespace.path.first() {
            Some(head) => match self.map.get(head) {
                Some(target) => {
                    let mut path = target.namespace.path.clone();
                    path.push(target.name);
                    path.extend(name.namespace.path[1..].iter().copied());
                    TypeName {
                        namespace: Namespace {
                            absolute: true,
                            path,
                        },
                        name: name.name,
                    }
                }
                None => name.clone(),
            },
            None => self
                .map
                .get(&name.name)
                .cloned()
                .unwrap_or_else(|| name.clone()),
        }
    }

    /// `TypeNameResolver#resolve`.
    fn resolve(&mut self, name: &TypeName, context: &Context) -> Option<TypeName> {
        if name.is_absolute() && self.has(name).is_some() {
            return Some(name.clone());
        }
        let key = (context.clone(), name.clone());
        if let Some(found) = self.cache.get(&key) {
            return found.clone();
        }
        let found = if name.kind(self.types) == NameKind::Class {
            self.resolve_namespace0(name, context, &mut HashSet::default())
                .flatten()
        } else if name.namespace.path.is_empty() {
            self.resolve_type_name(name.name, context)
        } else {
            let namespace = name.namespace.to_type_name().expect("non-empty namespace");
            match self
                .resolve_namespace0(&namespace, context, &mut HashSet::default())
                .flatten()
            {
                Some(namespace) => self.has(&TypeName {
                    namespace: namespace.to_namespace(),
                    name: name.name,
                }),
                None => None,
            }
        };
        self.cache.insert(key, found.clone());
        found
    }

    fn resolve_type_name(&self, name: Symbol, context: &[TypeName]) -> Option<TypeName> {
        for inner in context.iter().rev() {
            if let Some(found) = self.has(&TypeName {
                namespace: inner.to_namespace(),
                name,
            }) {
                return Some(found);
            }
        }
        self.has(&TypeName {
            namespace: Namespace::root(),
            name,
        })
    }

    fn resolve_head_namespace(&self, head: Symbol, context: &[TypeName]) -> Option<TypeName> {
        for inner in context.iter().rev() {
            let candidate = TypeName {
                namespace: inner.to_namespace(),
                name: head,
            };
            if let Some(found) = self.has(&candidate).or_else(|| self.aliased(&candidate)) {
                return Some(found);
            }
        }
        let root = TypeName {
            namespace: Namespace::root(),
            name: head,
        };
        self.has(&root).or_else(|| self.aliased(&root))
    }

    /// `normalize_namespace`: the class an alias names, or `Some(None)` where
    /// following it comes back to a name already being followed (RBS's `false`).
    fn normalize_namespace(
        &mut self,
        name: &TypeName,
        rhs: &TypeName,
        context: &Context,
        visited: &mut HashSet<TypeName>,
    ) -> Option<Option<TypeName>> {
        if visited.contains(name) {
            return Some(None);
        }
        visited.insert(name.clone());
        let result = self.resolve_namespace0(rhs, context, visited);
        visited.remove(name);
        result
    }

    /// `resolve_namespace0`. `None` is RBS's `nil`, `Some(None)` its `false`.
    fn resolve_namespace0(
        &mut self,
        name: &TypeName,
        context: &Context,
        visited: &mut HashSet<TypeName>,
    ) -> Option<Option<TypeName>> {
        let mut segments = name.namespace.path.clone();
        segments.push(name.name);
        let (head, tail) = segments.split_first().expect("a name has a segment");
        let mut current = if name.is_absolute() {
            let root = TypeName {
                namespace: Namespace::root(),
                name: *head,
            };
            self.has(&root).or_else(|| self.aliased(&root))
        } else {
            self.resolve_head_namespace(*head, context)
        }?;
        if let Some((rhs, alias_context)) = self.env.aliases.get(&current).cloned() {
            match self.normalize_namespace(&current, &rhs, &alias_context, visited) {
                Some(Some(normalized)) => current = normalized,
                other => return other,
            }
        }
        for segment in tail {
            let candidate = TypeName {
                namespace: current.to_namespace(),
                name: *segment,
            };
            if self.has(&candidate).is_some() {
                current = candidate;
            } else if let Some((rhs, alias_context)) = self.env.aliases.get(&candidate).cloned() {
                match self.normalize_namespace(&candidate, &rhs, &alias_context, visited) {
                    Some(Some(normalized)) => current = normalized,
                    other => return other,
                }
            } else {
                return None;
            }
        }
        Some(Some(current))
    }

    fn absolute_name(&mut self, name: &TypeName, context: &Context) -> TypeName {
        let mapped = self.use_map(name);
        self.resolve(&mapped, context).unwrap_or(mapped)
    }

    /// `absolute_type`: every class, interface, alias and singleton name in
    /// `ty` resolved; nothing else changes.
    fn ty(&mut self, ty: TypeId, context: &Context) -> TypeId {
        let node = self.types.node(ty);
        let (kind, atom) = (node.kind, node.atom);
        let kids: Vec<TypeId> = node.kids.to_vec();
        let named = matches!(
            self.types.text(kind),
            "ClassInstance" | "Interface" | "Alias" | "ClassSingleton"
        );
        let new_atom = if named {
            let text = self.types.text(atom).to_string();
            let name = TypeName::parse(&text, self.types);
            let resolved = self.absolute_name(&name, context).render(self.types);
            self.types.symbol(&resolved)
        } else {
            atom
        };
        let new_kids: Vec<TypeId> = kids.iter().map(|&kid| self.ty(kid, context)).collect();
        if new_atom == atom && new_kids == kids {
            return ty;
        }
        self.types.intern(kind, new_atom, &new_kids)
    }

    fn types(&mut self, ids: &[TypeId], context: &Context) -> Vec<TypeId> {
        ids.iter().map(|&id| self.ty(id, context)).collect()
    }

    fn applied(&mut self, applied: &Applied, context: &Context) -> Applied {
        Applied {
            name: self.absolute_name(&applied.name, context),
            args: self.types(&applied.args, context),
        }
    }

    fn append_context(context: &Context, name: &TypeName) -> Context {
        let mut inner = context.clone();
        inner.push(match context.last() {
            Some(last) => last.plus(name),
            None => name.absolute(),
        });
        inner
    }

    fn members(
        &mut self,
        members: &[Member],
        context: &Context,
        prefix: &Namespace,
    ) -> Vec<Member> {
        members
            .iter()
            .map(|member| self.member(member, context, prefix))
            .collect()
    }

    fn declaration(&mut self, decl: &Decl, context: &Context, prefix: &Namespace) -> Decl {
        match decl {
            Decl::Global {
                name,
                ty,
                annotations,
            } => Decl::Global {
                name: *name,
                ty: self.ty(*ty, &Vec::new()),
                annotations: annotations.clone(),
            },
            Decl::Class {
                name,
                params,
                super_class,
                members,
                annotations,
            } => {
                let inner = Self::append_context(context, name);
                let prefix_ = prefix.plus(&name.to_namespace());
                Decl::Class {
                    name: name.with_prefix(prefix),
                    params: self.types(params, &inner),
                    super_class: super_class.as_ref().map(|s| self.applied(s, context)),
                    members: self.members(members, &inner, &prefix_),
                    annotations: annotations.clone(),
                }
            }
            Decl::Module {
                name,
                params,
                self_types,
                members,
                annotations,
            } => {
                let inner = Self::append_context(context, name);
                let prefix_ = prefix.plus(&name.to_namespace());
                Decl::Module {
                    name: name.with_prefix(prefix),
                    params: self.types(params, &inner),
                    self_types: self_types.iter().map(|s| self.applied(s, &inner)).collect(),
                    members: self.members(members, &inner, &prefix_),
                    annotations: annotations.clone(),
                }
            }
            Decl::Interface {
                name,
                params,
                members,
                annotations,
            } => Decl::Interface {
                name: name.with_prefix(prefix),
                params: self.types(params, context),
                members: self.members(members, context, prefix),
                annotations: annotations.clone(),
            },
            Decl::TypeAlias {
                name,
                params,
                ty,
                annotations,
            } => Decl::TypeAlias {
                name: name.with_prefix(prefix),
                params: self.types(params, context),
                ty: self.ty(*ty, context),
                annotations: annotations.clone(),
            },
            Decl::Constant {
                name,
                ty,
                annotations,
            } => Decl::Constant {
                name: name.with_prefix(prefix),
                ty: self.ty(*ty, context),
                annotations: annotations.clone(),
            },
            Decl::ClassAlias {
                new_name,
                old_name,
                annotations,
            } => Decl::ClassAlias {
                new_name: new_name.with_prefix(prefix),
                old_name: self.absolute_name(old_name, context),
                annotations: annotations.clone(),
            },
            Decl::ModuleAlias {
                new_name,
                old_name,
                annotations,
            } => Decl::ModuleAlias {
                new_name: new_name.with_prefix(prefix),
                old_name: self.absolute_name(old_name, context),
                annotations: annotations.clone(),
            },
        }
    }

    fn member(&mut self, member: &Member, context: &Context, prefix: &Namespace) -> Member {
        match member {
            Member::Decl(decl) => Member::Decl(self.declaration(decl, context, prefix)),
            Member::Def {
                kind,
                name,
                visibility,
                overloading,
                overloads,
                annotations,
                overload_annotations,
                locations,
            } => Member::Def {
                kind: *kind,
                name: *name,
                visibility: *visibility,
                overloading: *overloading,
                overloads: self.types(overloads, context),
                annotations: annotations.clone(),
                overload_annotations: overload_annotations.clone(),
                locations: locations.clone(),
            },
            Member::Attr {
                which,
                singleton,
                name,
                ivar,
                visibility,
                ty,
                annotations,
                locations,
            } => Member::Attr {
                which: *which,
                singleton: *singleton,
                name: *name,
                ivar: ivar.clone(),
                visibility: *visibility,
                ty: self.ty(*ty, context),
                annotations: annotations.clone(),
                locations: locations.clone(),
            },
            Member::InstanceVariable { name, ty } => Member::InstanceVariable {
                name: *name,
                ty: self.ty(*ty, context),
            },
            Member::ClassInstanceVariable { name, ty } => Member::ClassInstanceVariable {
                name: *name,
                ty: self.ty(*ty, context),
            },
            Member::ClassVariable { name, ty } => Member::ClassVariable {
                name: *name,
                ty: self.ty(*ty, context),
            },
            Member::Include(m) => Member::Include(self.applied(m, context)),
            Member::Extend(m) => Member::Extend(self.applied(m, context)),
            Member::Prepend(m) => Member::Prepend(self.applied(m, context)),
            other => other.clone(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Environment;
    use crate::{ast, render};
    use steep_types::Types;

    fn resolved(files: &[&str]) -> Vec<String> {
        let mut types = Types::new();
        let signatures: Vec<_> = files
            .iter()
            .map(|source| ast::read(source, &mut types).unwrap())
            .collect();
        let mut environment = Environment::new();
        for signature in &signatures {
            environment.insert(signature);
        }
        signatures
            .iter()
            .map(|signature| {
                let resolved = environment.resolve(signature, &mut types).unwrap();
                render::signature(&resolved, &types)
            })
            .collect()
    }

    #[test]
    fn a_name_resolves_from_the_innermost_declaration_out() {
        let texts = resolved(&["class Outer\n  class Inner\n  end\n  def f: () -> Inner\nend\nclass Inner\nend\nclass Other\n  def g: () -> Inner\nend\n"]);

        assert!(texts[0].contains("def instance f - 0\n    | (MethodType |0 (Function 0|0|0|0|||0| (ClassInstance ::Outer::Inner)))"), "{}", texts[0]);
        assert!(
            texts[0].contains("| (MethodType |0 (Function 0|0|0|0|||0| (ClassInstance ::Inner)))"),
            "{}",
            texts[0]
        );
    }

    #[test]
    fn use_imports_a_name_and_every_name_of_a_namespace() {
        let texts = resolved(&[
            "module Lib\n  class A\n  end\n  class B\n  end\nend\n",
            "use Lib::A as X, Lib::*\nclass C\n  def f: (X, B) -> void\nend\n",
        ]);

        assert!(
            texts[1].contains("(ClassInstance ::Lib::A) (ClassInstance ::Lib::B)"),
            "{}",
            texts[1]
        );
    }

    #[test]
    fn a_class_alias_in_a_path_resolves_through_to_its_class() {
        let texts = resolved(&["module Real\n  class Leaf\n  end\nend\nmodule Short = Real\nclass C\n  def f: () -> Short::Leaf\nend\n"]);

        assert!(
            texts[0].contains("(ClassInstance ::Real::Leaf)"),
            "{}",
            texts[0]
        );
    }

    #[test]
    fn a_file_that_opts_out_keeps_its_names_as_written() {
        let texts = resolved(&[
            "# resolve-type-names: false\nclass C\n  def f: () -> Integer\nend\n",
            "class Integer\nend\n",
        ]);

        assert!(texts[0].contains("(ClassInstance Integer)"), "{}", texts[0]);
    }
}

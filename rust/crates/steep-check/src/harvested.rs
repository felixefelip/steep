//! `DefinedMethods.harvested_check`: a block the specializations run found
//! to be the body of a method (`HarvestedMethods`), checked, after the call
//! it is written at, as each of those methods.

use std::collections::BTreeSet;

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::{Symbol, TypeId};

use crate::construction::{Construction, Context, Pair};

impl Construction<'_, '_> {
    /// `harvested_check` of a block call checked under its frame's
    /// declaration.
    pub(crate) fn harvested_check(&mut self, ctx: &Context, node: &Tree, pair: Pair) -> Res<Pair> {
        if node.kind != "block" || self.specializations.store.bodies.is_empty() {
            return Ok(pair);
        }
        let Some(site) = self.block_site(node) else {
            return Ok(pair);
        };
        let Some(keys) = self.specializations.store.bodies.get(&site).cloned() else {
            return Ok(pair);
        };
        self.check_as(ctx, node, pair, &keys)
    }

    /// `expression.source_buffer.name` expanded, with the block's line and
    /// column.
    fn block_site(&self, node: &Tree) -> Option<String> {
        let begin = node.loc.as_ref()?.expression?.begin as usize;
        let before = self.source.code.get(..begin)?;
        let line = before.iter().filter(|&&b| b == b'\n').count() + 1;
        let start = before
            .iter()
            .rposition(|&b| b == b'\n')
            .map_or(0, |at| at + 1);
        let column = String::from_utf8_lossy(&before[start..]).chars().count();
        Some(format!("{}:{line}:{column}", self.source.path))
    }

    /// `check_as`: the frame's check of the block gives way to each method's.
    fn check_as(&mut self, ctx: &Context, node: &Tree, pair: Pair, keys: &[String]) -> Res<Pair> {
        let mut methods = Vec::new();
        for key in keys {
            let Some(at) = key.rfind(['.', '#']) else {
                continue;
            };
            let (owner, name, singleton) = (
                format!("::{}", &key[..at]),
                &key[at + 1..],
                &key[at..at + 1] == ".",
            );
            let builder = &mut self.builder.factory.builder;
            let definition = if singleton {
                builder.build_singleton(&owner.as_str().into())
            } else {
                builder.build_instance(&owner.as_str().into())
            };
            let definition = definition?;
            if definition.method(name).is_some() {
                methods.push((owner, name.to_string(), singleton, definition));
            }
        }
        if methods.is_empty() {
            return Ok(pair);
        }
        let map = node.loc.as_ref().ok_or("a block's location")?;
        let inside = map.get("begin").ok_or("a block's opening")?.end
            ..map.get("end").ok_or("a block's end")?.begin;
        self.typing.borrow_mut().retain_top_errors(0, |(_, at)| {
            // SAFETY: an error's node is a node of the tree being checked.
            let begin = at.and_then(|at| {
                unsafe { &*at }
                    .loc
                    .as_ref()
                    .and_then(|loc| loc.expression)
                    .map(|range| range.begin)
            });
            !begin.is_some_and(|begin| inside.contains(&begin))
        });
        for (owner, name, singleton, definition) in methods {
            self.check_method(ctx, node, &owner, &name, singleton, definition)?;
        }
        Ok(pair)
    }

    #[allow(clippy::too_many_arguments)]
    fn check_method(
        &mut self,
        ctx: &Context,
        node: &Tree,
        owner: &str,
        name: &str,
        singleton: bool,
        definition: std::rc::Rc<steep_rbs::definition::Definition>,
    ) -> Res<()> {
        let self_type = if singleton {
            let k = self.builder.factory.steep.k.singleton;
            self.builder.factory.steep.intern(k, owner, &[])
        } else {
            self.builder.factory.instance_type(owner)
        };
        let captured = self.captured_locals(ctx, node);
        let params = node.node(1).ok_or("block params")?;
        let (method, _) = self.for_new_method(
            ctx,
            name,
            node,
            params,
            Some(self_type),
            Some((owner.into(), definition)),
        )?;
        let bounds: Vec<(Symbol, Option<TypeId>)> = method
            .upper_bounds
            .iter()
            .map(|&(n, t)| (n, Some(t)))
            .collect();
        self.builder.push_bounds(0, bounds);
        let result = (|| -> Res<()> {
            let mut env = (*method.env).clone();
            for (local, ty) in captured {
                env = env.assign_local_variables_pub(&[(local, ty)]);
            }
            let method = method.with_env(env);
            let method = self.synthesize_children(&method, params)?;
            if let Some(body) = node.node(2) {
                self.method_body_check(&method, node, body, false)?;
            }
            Ok(())
        })();
        self.builder.pop_bounds(0);
        result
    }

    /// `captured_locals`: each local the block reads of its frame, as the
    /// frame holds it, widened where the frame assigns it.
    fn captured_locals(&mut self, ctx: &Context, node: &Tree) -> Vec<(String, TypeId)> {
        let mut own = BTreeSet::new();
        let mut read = BTreeSet::new();
        crate::collector::locals(node.node(1), &mut own, &mut read);
        crate::collector::locals(node.node(2), &mut own, &mut read);
        let assigned = match &ctx.method {
            // SAFETY: the method context's node is a node of the tree being checked.
            Some(method) => {
                let mut names = BTreeSet::new();
                assigned_names(
                    crate::accumulators::body_of(unsafe { &*method.node }),
                    &[],
                    &mut names,
                );
                names
            }
            None => BTreeSet::new(),
        };
        let any = self.base_of(|k| k.any);
        read.difference(&own)
            .map(|local| {
                let ty = ctx.env.name(local).unwrap_or(any);
                let ty = if assigned.contains(local) {
                    self.widen_literals(ty)
                } else {
                    ty
                };
                (local.clone(), ty)
            })
            .collect()
    }
}

/// `AssignedLiterals.assigned_names`: the locals a body assigns, a block's
/// own parameters left out within it.
fn assigned_names(node: Option<&Tree>, shadowed: &[String], names: &mut BTreeSet<String>) {
    let Some(node) = node else { return };
    match node.kind {
        "def" | "defs" | "class" | "module" | "sclass" => return,
        "block" | "numblock" | "itblock" => {
            assigned_names(node.node(0), shadowed, names);
            let mut inner = shadowed.to_vec();
            if let Some(params) = node.node(1) {
                crate::local_assignments::each_node(params, &mut |param| {
                    if let Some(Child::Sym(name)) = param.children.first() {
                        if param.kind != "args" {
                            inner.push(String::from_utf8_lossy(name).into_owned());
                        }
                    }
                });
            }
            assigned_names(node.node(2), &inner, names);
            return;
        }
        "lvasgn" => {
            if let Some(Child::Sym(name)) = node.children.first() {
                let name = String::from_utf8_lossy(name).into_owned();
                if !shadowed.contains(&name) {
                    names.insert(name);
                }
            }
        }
        _ => {}
    }
    for child in node.children.iter() {
        if let Child::Node(child) = child {
            assigned_names(Some(child), shadowed, names);
        }
    }
}

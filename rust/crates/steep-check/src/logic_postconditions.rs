//! The postconditions the `LogicTypeInterpreter` consults
//! (felixefelip/steep#10, #14, #25, #29, #68): a predicate's `when_true` /
//! `when_false` branch refining its receiver (`apply_postconditions`), and
//! a transparent halt-check getter narrowing the ivar it reads
//! (`returns_ivar_of`).

use std::rc::Rc;

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use crate::logic::{Call, Interpreter, Outcome};
use crate::postconditions::{Branch, Entry};
use crate::type_env::Env;

fn absolute(name: &str) -> String {
    if name.starts_with("::") {
        name.to_string()
    } else {
        format!("::{name}")
    }
}

impl Interpreter<'_, '_> {
    /// `factory.type(absolutize_rbs_type(RBS::Parser.parse_type(text)))`.
    fn branch_type(&mut self, text: &str) -> Option<TypeId> {
        let types = self.builder.factory.builder.types_mut();
        let parsed = steep_rbs::fragment::parse_type(text, false, types).ok()??;
        let ty = self.builder.factory.ty(parsed.ty);
        Some(self.absolutize(ty))
    }

    /// `absolutize_rbs_type`: class, interface and alias names made
    /// absolute, through unions, intersections, optionals and type
    /// arguments.
    fn absolutize(&mut self, ty: TypeId) -> TypeId {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        let k = steep.k;
        if kind == k.union || kind == k.intersection {
            let kids = steep.kids(ty).to_vec();
            let kids: Vec<TypeId> = kids.into_iter().map(|kid| self.absolutize(kid)).collect();
            let steep = &mut self.builder.factory.steep;
            return if kind == k.union {
                steep.union(&kids)
            } else {
                steep.intersection(&kids)
            };
        }
        if kind == k.name_instance || kind == k.singleton || kind == k.interface || kind == k.alias
        {
            let name = absolute(steep.types.text(steep.atom(ty)));
            let kids = steep.kids(ty).to_vec();
            let kids: Vec<TypeId> = kids.into_iter().map(|kid| self.absolutize(kid)).collect();
            return self.builder.factory.steep.intern(kind, &name, &kids);
        }
        ty
    }

    /// `lookup_postcondition_entry`: by the name the source called, on
    /// each class the receiver's type names, then on each instance decl.
    fn postcondition_entry(&self, call: &Call, receiver_type: TypeId) -> Option<Entry> {
        let method = if call.method_name.is_empty() {
            call.decl_names
                .iter()
                .find_map(|name| name.rsplit_once(['#', '.']).map(|(_, m)| m.to_string()))?
        } else {
            call.method_name.clone()
        };
        for name in self.receiver_type_names(receiver_type) {
            if let Some(entry) = self.postconditions.lookup_instance(&name, &method) {
                return Some(entry.clone());
            }
        }
        call.decl_names.iter().find_map(|name| {
            let (owner, method) = name.rsplit_once('#')?;
            self.postconditions.lookup_instance(owner, method).cloned()
        })
    }

    fn receiver_type_names(&self, ty: TypeId) -> Vec<String> {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind == steep.k.intersection {
            return steep
                .kids(ty)
                .iter()
                .flat_map(|&m| self.receiver_type_names(m))
                .collect();
        }
        if kind == steep.k.name_instance {
            return vec![steep.types.text(steep.atom(ty)).to_string()];
        }
        Vec::new()
    }

    /// `returns_ivar_of`: the ivar a self-call transparently reads.
    pub(crate) fn returns_ivar_of(&self, node: &Tree) -> Option<String> {
        if self.postconditions.is_empty() || node.kind != "send" {
            return None;
        }
        if node.node(0).is_some_and(|r| r.kind != "self") {
            return None;
        }
        let call = self.typing.call_of(node)?;
        let self_type = self.self_type?;
        self.postcondition_entry(&call, self_type)?.returns_ivar
    }

    /// `partition_ivar`: an ivar's truthy and falsy split; `bool` hands back
    /// the two literals.
    pub(crate) fn partition_ivar(
        &mut self,
        declared: Option<TypeId>,
    ) -> Res<(Option<TypeId>, Option<TypeId>)> {
        let Some(declared) = declared else {
            return Ok((None, None));
        };
        let steep = &self.builder.factory.steep;
        if steep.kind(declared) == steep.k.boolean {
            let k = steep.k.literal;
            let steep = &mut self.builder.factory.steep;
            return Ok((
                Some(steep.intern(k, "b:true", &[])),
                Some(steep.intern(k, "b:false", &[])),
            ));
        }
        self.partition(declared)
    }

    /// `apply_postconditions`.
    pub(crate) fn apply_postconditions(
        &mut self,
        node: &Tree,
        receiver: Option<&Tree>,
        truthy: Outcome,
        falsy: Outcome,
    ) -> Res<(Outcome, Outcome)> {
        if self.postconditions.is_empty() {
            return Ok((truthy, falsy));
        }
        let Some(call) = self.typing.call_of(node) else {
            return Ok((truthy, falsy));
        };
        let receiver_is_self = receiver.is_none_or(|r| r.kind == "self");
        let receiver_type = if receiver_is_self {
            truthy.env.refined_self.or(self.self_type)
        } else {
            receiver.and_then(|r| self.typing.type_of(r).ok())
        };
        let Some(receiver_type) = receiver_type else {
            return Ok((truthy, falsy));
        };
        let Some(entry) = self.postcondition_entry(&call, receiver_type) else {
            return Ok((truthy, falsy));
        };
        let synthetic = Tree {
            kind: "self",
            children: Vec::new(),
            loc: None,
        };
        let target = receiver.unwrap_or(&synthetic);
        let mut truthy = truthy;
        let mut falsy = falsy;
        if let Some(branch) = &entry.when_true {
            truthy = self.via_receivers(branch, receiver, truthy, true)?;
            let base = if receiver_is_self {
                truthy.env.refined_self.or(self.self_type)
            } else {
                Some(receiver_type)
            };
            if let Some(base) = base {
                if let Some(refined) = self.compose_refinement(base, branch) {
                    let (env, _) = self.refine_node_type(&truthy.env, target, refined, base)?;
                    truthy.env = env;
                }
            }
        }
        if let Some(branch) = &entry.when_false {
            falsy = self.via_receivers(branch, receiver, falsy, false)?;
            let base = if receiver_is_self {
                falsy.env.refined_self.or(self.self_type)
            } else {
                Some(receiver_type)
            };
            if let Some(base) = base {
                if let Some(refined) = self.compose_refinement(base, branch) {
                    let (_, env) = self.refine_node_type(&falsy.env, target, base, refined)?;
                    falsy.env = env;
                }
            }
        }
        Ok((truthy, falsy))
    }

    /// `compose_refinement`: `self:` intersected, then `drops:` subtracted;
    /// none where neither changed the type.
    fn compose_refinement(&mut self, base: TypeId, branch: &Branch) -> Option<TypeId> {
        let intersected = match branch.self_type.as_deref().filter(|t| !t.is_empty()) {
            Some(text) => self
                .branch_type(text)
                .map(|marker| self.builder.factory.steep.intersection(&[base, marker])),
            None => None,
        };
        let refined = intersected.unwrap_or(base);
        let dropped = self.postcondition_drop(refined, branch);
        if dropped != refined {
            return Some(dropped);
        }
        intersected
    }

    fn postcondition_drop(&mut self, ty: TypeId, branch: &Branch) -> TypeId {
        if branch.drops.is_empty() {
            return ty;
        }
        let names: Vec<String> = branch
            .drops
            .iter()
            .filter_map(|text| {
                let dropped = self.branch_type(text)?;
                let steep = &self.builder.factory.steep;
                let kind = steep.kind(dropped);
                (kind == steep.k.name_instance || kind == steep.k.interface)
                    .then(|| steep.types.text(steep.atom(dropped)).to_string())
            })
            .collect();
        if names.is_empty() {
            return ty;
        }
        self.drops_applied(ty, &names)
    }

    /// `apply_drops_to_type`.
    fn drops_applied(&mut self, ty: TypeId, names: &[String]) -> TypeId {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind == steep.k.intersection {
            let members = steep.kids(ty).to_vec();
            let remaining: Vec<TypeId> = members
                .iter()
                .copied()
                .filter(|&m| {
                    let k = steep.kind(m);
                    !((k == steep.k.name_instance || k == steep.k.interface)
                        && names.iter().any(|n| n == steep.types.text(steep.atom(m))))
                })
                .collect();
            if remaining.len() == members.len() {
                return ty;
            }
            return match remaining.as_slice() {
                [] => self
                    .builder
                    .factory
                    .steep
                    .base(self.builder.factory.steep.k.any),
                [one] => *one,
                _ => self.builder.factory.steep.intersection(&remaining),
            };
        }
        if kind == steep.k.union {
            let members = steep.kids(ty).to_vec();
            let applied: Vec<TypeId> = members
                .iter()
                .map(|&m| self.drops_applied(m, names))
                .collect();
            if applied == members {
                return ty;
            }
            return self.builder.factory.steep.union(&applied);
        }
        ty
    }

    /// `apply_via_receivers`: `host.<through>.<predicate>` narrows `host`.
    fn via_receivers(
        &mut self,
        branch: &Branch,
        receiver: Option<&Tree>,
        result: Outcome,
        truthy_branch: bool,
    ) -> Res<Outcome> {
        if branch.via_receivers.is_empty() {
            return Ok(result);
        }
        let Some(receiver) = receiver.filter(|r| r.kind == "send") else {
            return Ok(result);
        };
        let Some(inner) = receiver.node(0) else {
            return Ok(result);
        };
        let Some(method) = crate::construction::sym(receiver.children.get(1)) else {
            return Ok(result);
        };
        let Ok(inner_type) = self.typing.type_of(inner) else {
            return Ok(result);
        };
        let mut result = result;
        for (through, as_type) in &branch.via_receivers {
            let Some((owner, through_method)) = through.split_once('#') else {
                continue;
            };
            if through_method != method {
                continue;
            }
            let through_name = absolute(owner);
            if !self.matches_through(inner_type, &through_name) {
                continue;
            }
            let Some(marker) = self.branch_type(as_type) else {
                continue;
            };
            let narrowed = self
                .builder
                .factory
                .steep
                .intersection(&[inner_type, marker]);
            let (t, f) = if truthy_branch {
                (narrowed, inner_type)
            } else {
                (inner_type, narrowed)
            };
            let (truthy_env, falsy_env): (Env, Env) =
                self.refine_node_type(&result.env, inner, t, f)?;
            result.env = if truthy_branch { truthy_env } else { falsy_env };
        }
        Ok(result)
    }

    /// `inner_receiver_type_matches_through?`.
    fn matches_through(&self, ty: TypeId, name: &str) -> bool {
        let steep = &self.builder.factory.steep;
        let candidates: Vec<TypeId> = if steep.kind(ty) == steep.k.intersection {
            steep.kids(ty).to_vec()
        } else {
            vec![ty]
        };
        candidates.iter().any(|&t| {
            steep.kind(t) == steep.k.name_instance && steep.types.text(steep.atom(t)) == name
        })
    }

    /// The returns-ivar refinement of a `:send` node's two envs.
    pub(crate) fn returns_ivar_refined(
        &self,
        node: &Tree,
        truthy: Env,
        falsy: Env,
        truthy_type: TypeId,
        falsy_type: TypeId,
    ) -> (Env, Env) {
        match self.returns_ivar_of(node) {
            Some(ivar) => (
                Rc::new(truthy.refine_types(&[], &[(ivar.clone(), truthy_type)], &[])),
                Rc::new(falsy.refine_types(&[], &[(ivar, falsy_type)], &[])),
            ),
            None => (truthy, falsy),
        }
    }
}

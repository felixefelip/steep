//! What the postconditions store says at a typed call and at a method's
//! entry (`TypeConstruction`, felixefelip/steep#23, #68, #71, #76):
//! `apply_unconditional_postconditions`, `apply_const_establishes_on_write`,
//! `apply_param_establishments`, `apply_ivar_effects`,
//! `register_conditional_returns` and the three narrowings a recorded fact
//! makes of a call's return (`conditional_return_spec`,
//! `conditional_const_return_spec`, `method_entry_narrowed_type`).

use std::rc::Rc;

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::construction::{sym, Construction, Context};
use crate::postconditions::{Branch, Entry};

fn self_receiver(receiver: Option<&Tree>) -> bool {
    receiver.is_none_or(|r| r.kind == "self")
}

/// `/\w=\z/`.
fn attribute_setter(name: &str) -> bool {
    name.strip_suffix('=')
        .and_then(|rest| rest.chars().last())
        .is_some_and(|c| c.is_alphanumeric() || c == '_')
}

/// `constant_path_string`.
fn constant_path(node: &Tree) -> String {
    let name = sym(node.children.get(1)).unwrap_or_default();
    match node.node(0) {
        Some(parent) if parent.kind != "cbase" => format!("{}::{name}", constant_path(parent)),
        _ => name,
    }
}

impl Construction<'_, '_> {
    /// `checker.factory.type(RBS::Parser.parse_type(text))`, or none where it
    /// does not parse.
    pub(crate) fn sidecar_type(&mut self, text: &str) -> Option<TypeId> {
        let types = self.builder.factory.builder.types_mut();
        let parsed = steep_rbs::fragment::parse_type(text, false, types).ok()??;
        Some(self.builder.factory.ty(parsed.ty))
    }

    /// `lookup_unconditional_postcondition_entry`: the entry of the first
    /// instance method decl that has one.
    fn instance_entry(&self, decl_names: &[String]) -> Option<Entry> {
        decl_names.iter().find_map(|name| {
            let (owner, method) = name.rsplit_once('#')?;
            self.postconditions.lookup_instance(owner, method).cloned()
        })
    }

    /// `apply_method_entry_facts`: what a guard running before the method
    /// proved holds at its entry.
    pub(crate) fn method_entry_facts(
        &mut self,
        ctx: &Context,
        method_name: &str,
        env: crate::type_env::TypeEnv,
    ) -> crate::type_env::TypeEnv {
        if self.postconditions.is_empty() {
            return env;
        }
        let Some(class_name) = ctx.class_name.clone() else {
            return env;
        };
        let Some(facts) = self
            .postconditions
            .lookup_method_entry_facts(&class_name, method_name)
            .cloned()
        else {
            return env;
        };
        let mut convert = |list: &[(String, Option<String>)]| -> Vec<(String, TypeId)> {
            list.iter()
                .filter_map(|(key, text)| Some((key.clone(), self.sidecar_type(text.as_deref()?)?)))
                .collect()
        };
        let self_methods = convert(&facts.self_methods);
        let consts = convert(&facts.consts);
        let ivars = convert(&facts.ivars);
        if self_methods.is_empty() && consts.is_empty() && ivars.is_empty() {
            return env;
        }
        let env = env.with_method_entry_facts(&self_methods, &consts);
        if ivars.is_empty() {
            env
        } else {
            env.refine_types(&[], &ivars, &[])
        }
    }

    /// The postconditions half of a typed call's after-dispatch, in the
    /// order `type_send` runs it; whether a recorded fact narrowed the
    /// call's return (`fact_narrowed`).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn call_postconditions(
        &mut self,
        ctx: Context,
        node: &Tree,
        receiver: Option<&Tree>,
        method_name: &str,
        arguments: &[&Tree],
        decl_names: &[String],
        return_type: &mut TypeId,
    ) -> Res<(Context, bool)> {
        if self.postconditions.is_empty() {
            return Ok((ctx, false));
        }
        let entry = self.instance_entry(decl_names);
        let mut ctx = ctx;
        if let Some(branch) = entry.as_ref().and_then(|e| e.unconditional.as_ref()) {
            ctx = self.apply_unconditional(ctx, receiver, branch)?;
        }
        ctx = self.const_establishes_on_write(ctx, node, receiver, method_name)?;
        ctx = self.param_establishments(ctx, decl_names, arguments)?;
        if let Some(entry) = &entry {
            if self_receiver(receiver) {
                ctx = self.ivar_effects(ctx, entry);
                ctx = self.register_conditional_returns(ctx, entry);
            }
        }
        let mut narrowed = false;
        if self_receiver(receiver) {
            if let Some((gate, ty)) = self.conditional_return(&ctx, decl_names) {
                if self.ivar_known_falsy(&ctx, &gate) {
                    *return_type = ty;
                    narrowed = true;
                }
            }
        }
        if let Some((gate, ty)) = self.conditional_const_return(&ctx, node, receiver) {
            if self.ivar_known_falsy(&ctx, &gate) {
                *return_type = ty;
                narrowed = true;
            }
        }
        if let Some(ty) = self.method_entry_narrowed(&ctx, node, receiver) {
            *return_type = ty;
            narrowed = true;
        }
        if narrowed {
            self.typing.borrow_mut().add_typing(node, *return_type);
        }
        Ok((ctx, narrowed))
    }

    /// `apply_unconditional_postconditions` of the entry's `unconditional`.
    fn apply_unconditional(
        &mut self,
        ctx: Context,
        receiver: Option<&Tree>,
        branch: &Branch,
    ) -> Res<Context> {
        let mut ctx = ctx;
        if !branch.ivars.is_empty() && self_receiver(receiver) {
            let updates: Vec<(String, TypeId)> = branch
                .ivars
                .iter()
                .filter_map(|(name, text)| Some((name.clone(), self.sidecar_type(text)?)))
                .collect();
            if !updates.is_empty() {
                let updates = self.facts_by_state(&ctx, updates)?;
                let env = ctx.env.refine_types(&[], &updates, &[]);
                ctx = ctx.with_env(env);
            }
        }
        if let Some(text) = branch.self_type.as_deref().filter(|t| !t.is_empty()) {
            if let Some(ty) = self.sidecar_type(text) {
                if self.markers_resolvable(ty) {
                    ctx = self.refine_receiver(ctx, receiver, ty);
                }
            }
        }
        if !branch.drops.is_empty() {
            let current = match receiver {
                Some(r) if r.kind != "self" => self.typing.borrow().type_of(r),
                _ => Some(ctx.env.refined_self.unwrap_or(ctx.self_type())),
            };
            if let Some(current) = current {
                let names = self.drop_names(&branch.drops);
                if !names.is_empty() {
                    let dropped = self.drop_markers(current, &names);
                    if dropped != current {
                        ctx = self.refine_receiver(ctx, receiver, dropped);
                    }
                }
            }
        }
        Ok(ctx)
    }

    /// `Callbacks::ConstantNarrowing.markers_resolvable?`: every class the
    /// type names, through unions and intersections, is declared.
    pub(crate) fn markers_resolvable(&self, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind == steep.k.union || kind == steep.k.intersection {
            return steep.kids(ty).iter().all(|&m| self.markers_resolvable(m));
        }
        if kind == steep.k.name_instance || kind == steep.k.singleton {
            let name = steep.types.text(steep.atom(ty));
            let absolute = if name.starts_with("::") {
                name.to_string()
            } else {
                format!("::{name}")
            };
            return self.builder.factory.builder.env().is_module_name(&absolute);
        }
        true
    }

    /// `refine_receiver_for_unconditional`.
    fn refine_receiver(&mut self, ctx: Context, receiver: Option<&Tree>, ty: TypeId) -> Context {
        let env = match receiver {
            None => ctx.env.with_refined_self(ty),
            Some(r) if r.kind == "self" => ctx.env.with_refined_self(ty),
            Some(r) if r.kind == "lvar" => {
                let name = sym(r.children.first()).unwrap_or_default();
                ctx.env.refine_types(&[(name, ty)], &[], &[])
            }
            Some(r) if r.kind == "ivar" => {
                let name = sym(r.children.first()).unwrap_or_default();
                ctx.env.refine_types(&[], &[(name, ty)], &[])
            }
            Some(r) if r.kind == "send" && ctx.env.pure_call(r).is_some() => {
                ctx.env.refine_types(&[], &[], &[(Rc::new(r.clone()), ty)])
            }
            _ => return ctx,
        };
        ctx.with_env(env)
    }

    /// The class and interface names `drops:` lists.
    fn drop_names(&mut self, drops: &[String]) -> Vec<String> {
        drops
            .iter()
            .filter_map(|text| {
                let ty = self.sidecar_type(text)?;
                let steep = &self.builder.factory.steep;
                let kind = steep.kind(ty);
                (kind == steep.k.name_instance || kind == steep.k.interface).then(|| {
                    let name = steep.types.text(steep.atom(ty));
                    if name.starts_with("::") {
                        name.to_string()
                    } else {
                        format!("::{name}")
                    }
                })
            })
            .collect()
    }

    /// `do_apply_drops_unconditional`.
    fn drop_markers(&mut self, ty: TypeId, names: &[String]) -> TypeId {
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
                [] => self.base_of(|k| k.any),
                [one] => *one,
                _ => self.builder.factory.steep.intersection(&remaining),
            };
        }
        if kind == steep.k.union {
            let members = steep.kids(ty).to_vec();
            let dropped: Vec<TypeId> = members
                .iter()
                .map(|&m| self.drop_markers(m, names))
                .collect();
            if dropped == members {
                return ty;
            }
            return self.builder.factory.steep.union(&dropped);
        }
        ty
    }

    /// `resolved_const_name_string`.
    fn resolved_const_name(&self, receiver: &Tree) -> String {
        let ty = self.typing.borrow().type_of(receiver);
        let steep = &self.builder.factory.steep;
        if let Some(ty) = ty.filter(|&t| steep.kind(t) == steep.k.singleton) {
            return steep
                .types
                .text(steep.atom(ty))
                .trim_start_matches("::")
                .to_string();
        }
        constant_path(receiver).trim_start_matches("::").to_string()
    }

    /// `memoized_singleton_accessor_base`: `Const.<accessor>` whose answer
    /// is an instance of `Const` names the slot `Const.attr` does.
    fn memoized_accessor_base(&self, receiver: Option<&Tree>) -> Option<String> {
        let receiver = receiver.filter(|r| r.kind == "send")?;
        let constant = receiver.node(0).filter(|c| c.kind == "const")?;
        let base = self.resolved_const_name(constant);
        let ty = self.typing.borrow().type_of(receiver)?;
        let steep = &self.builder.factory.steep;
        let ty = if steep.kind(ty) == steep.k.union {
            let rest: Vec<TypeId> = steep
                .kids(ty)
                .iter()
                .copied()
                .filter(|&m| steep.kind(m) != steep.k.nil)
                .collect();
            match rest.as_slice() {
                [one] if rest.len() < steep.kids(ty).len() => *one,
                _ => ty,
            }
        } else {
            ty
        };
        if steep.kind(ty) != steep.k.name_instance {
            return None;
        }
        (steep.types.text(steep.atom(ty)).trim_start_matches("::") == base).then_some(base)
    }

    /// The `Const` a read made on `receiver` names a slot of, as
    /// `invalidate_pure_slot_reads` resolves it.
    pub(crate) fn slot_base(&self, receiver: Option<&Tree>) -> Option<String> {
        match receiver {
            Some(r) if r.kind == "const" => Some(self.resolved_const_name(r)),
            _ => self.memoized_accessor_base(receiver),
        }
    }

    /// `apply_const_establishes_on_write`.
    fn const_establishes_on_write(
        &mut self,
        ctx: Context,
        node: &Tree,
        receiver: Option<&Tree>,
        method_name: &str,
    ) -> Res<Context> {
        if node.kind != "send" || !attribute_setter(method_name) {
            return Ok(ctx);
        }
        let base = match receiver {
            Some(r) if r.kind == "const" => Some(self.resolved_const_name(r)),
            _ => self.memoized_accessor_base(receiver),
        };
        let Some(base) = base else { return Ok(ctx) };
        let Some(Child::Node(last)) = node.children.last() else {
            return Ok(ctx);
        };
        let Some(last_type) = self.typing.borrow().type_of(last) else {
            return Ok(ctx);
        };
        let written_attr = method_name.trim_end_matches('=').to_string();
        let branch = self
            .postconditions
            .lookup_instance(&base, method_name)
            .and_then(|e| e.unconditional.clone());
        let mut siblings: Vec<(String, TypeId)> = Vec::new();
        if let Some(branch) = &branch {
            for (attr, text) in &branch.const_establishes {
                if let Some(ty) = self.sidecar_type(text) {
                    siblings.push((attr.clone(), ty));
                }
            }
        }
        if self.nullable(last_type) {
            let mut attrs = vec![written_attr];
            attrs.extend(siblings.iter().map(|(attr, _)| attr.clone()));
            let drop: Vec<String> = attrs.iter().map(|attr| format!("{base}.{attr}")).collect();
            let mut env = (*ctx.env).clone();
            env.unconditional_const_returns
                .retain(|key, _| !drop.contains(key));
            let reads: Vec<Rc<Tree>> = env
                .pure_calls
                .iter()
                .filter(|call| {
                    let read = &call.node;
                    if read.kind != "send" {
                        return false;
                    }
                    let attr = sym(read.children.get(1)).unwrap_or_default();
                    if !attrs.contains(&attr) {
                        return false;
                    }
                    let Some(recv) = read.node(0) else {
                        return false;
                    };
                    let resolved = match call.reach.as_ref() {
                        Some(reach) => reach.slot_base.clone(),
                        None => self.slot_base(Some(recv)),
                    };
                    resolved.as_deref() == Some(base.as_str())
                })
                .map(|call| call.node.clone())
                .collect();
            let env = if reads.is_empty() {
                env
            } else {
                env.invalidate_pure_nodes(&reads)
            };
            return Ok(ctx.with_env(env));
        }
        if siblings.is_empty() {
            return Ok(ctx);
        }
        let consts: Vec<(String, TypeId)> = siblings
            .into_iter()
            .map(|(attr, ty)| (format!("{base}.{attr}"), ty))
            .collect();
        let env = ctx.env.with_method_entry_facts(&[], &consts);
        Ok(ctx.with_env(env))
    }

    /// `contract_nullable_type?`.
    fn nullable(&self, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        kind == steep.k.nil
            || (kind == steep.k.union && steep.kids(ty).iter().any(|&m| self.nullable(m)))
    }

    /// `apply_param_establishments`: what the method always leaves in the
    /// object passed at each position, cached as reads of it.
    fn param_establishments(
        &mut self,
        ctx: Context,
        decl_names: &[String],
        arguments: &[&Tree],
    ) -> Res<Context> {
        let Some(branch) = self.param_entry(decl_names) else {
            return Ok(ctx);
        };
        let mut ctx = ctx;
        for (&index, attrs) in &branch.param_establishes {
            let Ok(index) = usize::try_from(index) else {
                continue;
            };
            if arguments.len() < index + 1 {
                continue;
            }
            let prefix = &arguments[..=index];
            if prefix.iter().any(|a| {
                matches!(
                    a.kind,
                    "splat" | "kwargs" | "block_pass" | "forwarded_args" | "forwarded_restarg"
                )
            }) {
                continue;
            }
            let argument = prefix[index];
            let narrowable = match argument.kind {
                "lvar" | "ivar" => true,
                "send" => ctx.env.pure_call(argument).is_some(),
                _ => false,
            };
            if argument.kind == "self" || !narrowable {
                continue;
            }
            for (attr, text) in attrs {
                let Some(ty) = self.sidecar_type(text) else {
                    continue;
                };
                if let Some(cached) = self.cache_attribute_read_fitting(&ctx, argument, attr, ty)? {
                    ctx = cached;
                }
            }
        }
        Ok(ctx)
    }

    /// `lookup_param_establishments_entry`: a name defined on one side of
    /// the class only.
    fn param_entry(&mut self, decl_names: &[String]) -> Option<Branch> {
        for name in decl_names {
            let Some((owner, method)) = name.rsplit_once(['#', '.']) else {
                continue;
            };
            if self.defined_on_both_sides(owner, method) {
                continue;
            }
            let Some(entry) = self.postconditions.lookup_instance(owner, method) else {
                continue;
            };
            if let Some(branch) = &entry.unconditional {
                if !branch.param_establishes.is_empty() {
                    return Some(branch.clone());
                }
            }
        }
        None
    }

    /// `defined_on_both_sides?`.
    fn defined_on_both_sides(&mut self, owner: &str, method: &str) -> bool {
        let builder = &mut self.builder.factory.builder;
        let sides = [
            builder.build_instance(&owner.into()),
            builder.build_singleton(&owner.into()),
        ];
        sides.iter().all(|side| match side {
            Ok(definition) => definition.method(method).is_some_and(|m| {
                m.defs()
                    .iter()
                    .any(|d| d.implemented_in().is_some_and(|i| i.to_string() == owner))
            }),
            Err(_) => true,
        })
    }

    /// `apply_ivar_effects`: a narrowed ivar the callee may write goes back
    /// to its declared type, and every pure self-call is dropped.
    fn ivar_effects(&mut self, ctx: Context, entry: &Entry) -> Context {
        if entry.may_write_ivars.is_empty() {
            return ctx;
        }
        let refined: Vec<&String> = entry
            .unconditional
            .as_ref()
            .map(|b| b.ivars.iter().map(|(name, _)| name).collect())
            .unwrap_or_default();
        let mut updates = Vec::new();
        for name in &entry.may_write_ivars {
            if refined.contains(&name) {
                continue;
            }
            let Some(declared) = ctx.env.declared_ivar(name) else {
                continue;
            };
            if ctx
                .env
                .ivars
                .get(name)
                .is_some_and(|&current| current == declared)
            {
                continue;
            }
            updates.push((name.clone(), declared));
        }
        let mut env = (*ctx.env).clone();
        if !updates.is_empty() {
            for (name, _) in &updates {
                let ivar = Tree {
                    kind: "ivar",
                    children: vec![Child::Sym(name.as_bytes().to_vec())],
                    loc: None,
                };
                env = env.invalidate_pure_node(&ivar);
            }
            env = env.refine_types(&[], &updates, &[]);
        }
        let env = env.invalidate_self_pure_calls();
        ctx.with_env(env)
    }

    /// `register_conditional_returns`.
    fn register_conditional_returns(&mut self, ctx: Context, entry: &Entry) -> Context {
        let mut env = (*ctx.env).clone();
        let mut changed = false;
        for (method, gated) in &entry.conditional_returns {
            if let Some(ty) = self.sidecar_type(&gated.type_string) {
                env = env.with_conditional_method_return(method, &gated.gate_ivar, ty);
                changed = true;
            }
        }
        for (path, gated) in &entry.conditional_const_returns {
            if let Some(ty) = self.sidecar_type(&gated.type_string) {
                env = env.with_conditional_const_return(path, &gated.gate_ivar, ty);
                changed = true;
            }
        }
        if changed {
            ctx.with_env(env)
        } else {
            ctx
        }
    }

    /// `conditional_return_spec`.
    fn conditional_return(&self, ctx: &Context, decl_names: &[String]) -> Option<(String, TypeId)> {
        if ctx.env.conditional_method_returns.is_empty() {
            return None;
        }
        decl_names.iter().find_map(|name| {
            let (_, method) = name.rsplit_once(['#', '.'])?;
            ctx.env.conditional_method_returns.get(method).cloned()
        })
    }

    /// `conditional_const_return_spec`.
    fn conditional_const_return(
        &self,
        ctx: &Context,
        node: &Tree,
        receiver: Option<&Tree>,
    ) -> Option<(String, TypeId)> {
        if ctx.env.conditional_const_returns.is_empty() || node.kind != "send" {
            return None;
        }
        let receiver = receiver.filter(|r| r.kind == "const")?;
        let base = self.resolved_const_name(receiver);
        let attr = sym(node.children.get(1))?;
        ctx.env
            .conditional_const_returns
            .get(&format!("{base}.{attr}"))
            .cloned()
    }

    /// `method_entry_narrowed_type`.
    fn method_entry_narrowed(
        &self,
        ctx: &Context,
        node: &Tree,
        receiver: Option<&Tree>,
    ) -> Option<TypeId> {
        let env = &ctx.env;
        if (env.unconditional_method_returns.is_empty()
            && env.unconditional_const_returns.is_empty())
            || node.kind != "send"
        {
            return None;
        }
        let attr = sym(node.children.get(1))?;
        if self_receiver(receiver) {
            return env.unconditional_method_returns.get(&attr).copied();
        }
        let base = match receiver {
            Some(r) if r.kind == "const" => self.resolved_const_name(r),
            _ => self.memoized_accessor_base(receiver)?,
        };
        env.unconditional_const_returns
            .get(&format!("{base}.{attr}"))
            .copied()
    }

    /// `ivar_known_falsy?`: the gate ivar holds nothing truthy.
    fn ivar_known_falsy(&self, ctx: &Context, ivar: &str) -> bool {
        fn falsy_only(steep: &crate::types::Steep, ty: TypeId) -> bool {
            let kind = steep.kind(ty);
            if kind == steep.k.nil {
                return true;
            }
            if kind == steep.k.literal {
                return steep.types.text(steep.atom(ty)) == "b:false";
            }
            if kind == steep.k.name_instance {
                return steep.types.text(steep.atom(ty)) == "::FalseClass";
            }
            kind == steep.k.union && steep.kids(ty).iter().all(|&m| falsy_only(steep, m))
        }
        ctx.env
            .ivars
            .get(ivar)
            .is_some_and(|&ty| falsy_only(&self.builder.factory.steep, ty))
    }
}

/// What one partition of the argument entry facts holds: its consts and
/// ivars, parsed.
pub(crate) type Partition = (Vec<(String, TypeId)>, Vec<(String, TypeId)>);

/// `Postconditions::LiteralKey.of`.
pub(crate) fn literal_key(node: &Tree) -> Option<String> {
    match (node.kind, node.children.first()) {
        ("sym", Some(Child::Sym(name))) => Some(format!(":{}", String::from_utf8_lossy(name))),
        ("str", Some(Child::Str(text))) => inspect(text),
        ("int", Some(Child::Int(text))) => Some(text.clone()),
        ("float", Some(Child::Float(value))) => {
            if value.fract() == 0.0 && value.abs() < 1e16 {
                Some(format!("{value:.1}"))
            } else {
                let text = format!("{value}");
                (!text.contains('e')).then_some(text)
            }
        }
        ("true" | "false" | "nil", _) => Some(node.kind.to_string()),
        _ => None,
    }
}

/// `String#inspect` of a UTF-8 string; none where it is not one or holds a
/// character whose escape is not one of these.
fn inspect(text: &[u8]) -> Option<String> {
    let text = std::str::from_utf8(text).ok()?;
    let mut out = String::from("\"");
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '#' if matches!(chars.peek(), Some('{' | '$' | '@')) => out.push_str("\\#"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\x0c' => out.push_str("\\f"),
            '\x0b' => out.push_str("\\v"),
            '\x08' => out.push_str("\\b"),
            '\x07' => out.push_str("\\a"),
            '\x1b' => out.push_str("\\e"),
            '\0'..='\x1f' => out.push_str(&format!("\\u{:04X}", c as u32)),
            ' '..='~' => out.push(c),
            _ if (c as u32) > 0xa0 && !c.is_control() => out.push(c),
            _ => return None,
        }
    }
    out.push('"');
    Some(out)
}

impl Construction<'_, '_> {
    /// `ArgumentFacts.partitions_for`: `{ literal key => partition }` for
    /// `param` of the method being checked, none where the body reassigns it.
    pub(crate) fn argument_partitions(
        &mut self,
        ctx: &Context,
        param: &str,
    ) -> Vec<(String, Partition)> {
        let Some(method) = ctx.method.clone() else {
            return Vec::new();
        };
        if self.analyses(&method).reassigned.contains(param) {
            return Vec::new();
        }
        let Some(class_name) = ctx.class_name.clone() else {
            return Vec::new();
        };
        let rows = self
            .postconditions
            .lookup_argument_entry_facts(&class_name, &method.name)
            .to_vec();
        let mut partitions: Vec<(String, Partition)> = Vec::new();
        for row in rows {
            if row.param_name != param {
                continue;
            }
            let mut convert = |list: &[(String, Option<String>)]| -> Vec<(String, TypeId)> {
                list.iter()
                    .filter_map(|(key, text)| {
                        Some((key.clone(), self.sidecar_type(text.as_deref()?)?))
                    })
                    .collect()
            };
            let consts = convert(&row.consts);
            let ivars = convert(&row.ivars);
            if consts.is_empty() && ivars.is_empty() {
                continue;
            }
            match partitions
                .iter_mut()
                .find(|(pattern, _)| *pattern == row.pattern)
            {
                Some(slot) => slot.1 = (consts, ivars),
                None => partitions.push((row.pattern.clone(), (consts, ivars))),
            }
        }
        partitions
    }

    /// `ArgumentFacts.apply(facts_for(partitions, keys))`.
    pub(crate) fn apply_argument_facts(
        &mut self,
        ctx: Context,
        partitions: &[(String, Partition)],
        keys: &[String],
    ) -> Context {
        let mut consts: Vec<(String, TypeId)> = Vec::new();
        let mut ivars: Vec<(String, TypeId)> = Vec::new();
        for key in keys {
            let Some((_, (c, i))) = partitions.iter().find(|(pattern, _)| pattern == key) else {
                continue;
            };
            for (name, ty) in c {
                match consts.iter_mut().find(|(n, _)| n == name) {
                    Some(slot) => slot.1 = *ty,
                    None => consts.push((name.clone(), *ty)),
                }
            }
            for (name, ty) in i {
                match ivars.iter_mut().find(|(n, _)| n == name) {
                    Some(slot) => slot.1 = *ty,
                    None => ivars.push((name.clone(), *ty)),
                }
            }
        }
        if consts.is_empty() && ivars.is_empty() {
            return ctx;
        }
        let mut env = (*ctx.env).clone();
        if !consts.is_empty() {
            env = env.with_method_entry_facts(&[], &consts);
        }
        if !ivars.is_empty() {
            env = env.refine_types(&[], &ivars, &[]);
        }
        ctx.with_env(env)
    }

    /// `ArgumentFacts.apply_for_condition`: `if param == :literal` (or
    /// `:literal == param`) on its truthy side.
    pub(crate) fn argument_facts_for_condition(&mut self, ctx: Context, cond: &Tree) -> Context {
        if self.postconditions.is_empty() || cond.kind != "send" || cond.children.len() != 3 {
            return ctx;
        }
        if sym(cond.children.get(1)).as_deref() != Some("==") {
            return ctx;
        }
        let (Some(receiver), Some(argument)) = (cond.node(0), cond.node(2)) else {
            return ctx;
        };
        let found = if receiver.kind == "lvar" {
            literal_key(argument).map(|key| (sym(receiver.children.first()), key))
        } else {
            None
        }
        .or_else(|| {
            (argument.kind == "lvar")
                .then(|| literal_key(receiver).map(|key| (sym(argument.children.first()), key)))
                .flatten()
        });
        let Some((Some(param), key)) = found else {
            return ctx;
        };
        let partitions = self.argument_partitions(&ctx, &param);
        if partitions.is_empty() {
            return ctx;
        }
        self.apply_argument_facts(ctx, &partitions, &[key])
    }

    /// `ReturnEstablishmentApplier#apply`: after `name = <call>`, each
    /// attribute the call's method always establishes on what it returns is
    /// a non-nil read of `name`.
    pub(crate) fn return_establishments(
        &mut self,
        ctx: Context,
        name: &str,
        rhs: &Tree,
    ) -> Res<Context> {
        if self.postconditions.is_empty() || !matches!(rhs.kind, "send" | "csend") {
            return Ok(ctx);
        }
        let call = self.typing.borrow().call_of(rhs).cloned();
        let Some(call) = call.filter(|call| call.kind == crate::construction::CallKind::Typed)
        else {
            return Ok(ctx);
        };
        let Some(entry) = self.return_entry(&ctx, &call, rhs) else {
            return Ok(ctx);
        };
        let Some(branch) = &entry.unconditional else {
            return Ok(ctx);
        };
        let mut ctx = ctx;
        for attr in branch.returns_establishes.clone() {
            ctx = self.establish_attribute_non_nil(ctx, name, &attr)?;
        }
        Ok(ctx)
    }

    /// `establish_attribute_non_nil`: the read typed aside, cached as a
    /// pure call that gives its return without `nil`.
    fn establish_attribute_non_nil(
        &mut self,
        ctx: Context,
        name: &str,
        attr: &str,
    ) -> Res<Context> {
        let receiver = Tree {
            kind: "lvar",
            children: vec![Child::Sym(name.as_bytes().to_vec())],
            loc: None,
        };
        let read = Tree {
            kind: "send",
            children: vec![
                Child::Node(receiver.clone()),
                Child::Sym(attr.as_bytes().to_vec()),
            ],
            loc: None,
        };
        self.typing.borrow_mut().new_child();
        let result = self.synthesize(&ctx, &read, None, false);
        let layer = self.typing.borrow_mut().take_child();
        if let Err(error) = result {
            if error.starts_with(crate::construction::UNSUPPORTED) {
                return Err(error);
            }
            return Ok(ctx);
        }
        let Some(call) = crate::construction::Typing::layer_call(&layer, &read).cloned() else {
            return Ok(ctx);
        };
        let pure = call.kind == crate::construction::CallKind::Typed
            && crate::construction::Typing::layer_errors(&layer) == 0
            && call.pure
            && !crate::aliases::labeled(&self.builder.factory.steep, call.return_type)
            && crate::send::pure_arguments(Some(&receiver), &[], &ctx);
        if !pure {
            return Ok(ctx);
        }
        let non_nil = self
            .builder
            .factory
            .unwrap_optional(call.return_type)?
            .unwrap_or(call.return_type);
        let reach = self.pure_reach(
            true,
            &call.decl_names,
            call.receiver_type,
            &read,
            Some(&receiver),
        );
        let env = ctx.env.add_pure_call_typed(
            &read,
            call.return_type,
            call.receiver_type,
            non_nil,
            Some(reach),
            &mut self.builder.factory.steep,
        );
        Ok(ctx.with_env(env))
    }

    /// `lookup_entry`: under the receiver's class, then under each class
    /// that declares the method.
    fn return_entry(
        &self,
        ctx: &Context,
        call: &crate::construction::CallRecord,
        rhs: &Tree,
    ) -> Option<Entry> {
        let receiver_type = match rhs.node(0) {
            Some(receiver) => self.typing.borrow().type_of(receiver),
            None => Some(ctx.self_type()),
        };
        let steep = &self.builder.factory.steep;
        let receiver_type = receiver_type.map(|ty| {
            if steep.kind(ty) == steep.k.self_type {
                ctx.self_type()
            } else {
                ty
            }
        });
        if let Some(ty) = receiver_type {
            if steep.kind(ty) == steep.k.name_instance || steep.kind(ty) == steep.k.singleton {
                let name = steep.types.text(steep.atom(ty));
                if let Some(entry) = self.postconditions.lookup_instance(name, &call.method_name) {
                    return Some(entry.clone());
                }
            }
        }
        call.decl_names.iter().find_map(|decl| {
            let at = decl.rfind(['#', '.'])?;
            self.postconditions
                .lookup_instance(&decl[..at], &decl[at + 1..])
                .cloned()
        })
    }
}

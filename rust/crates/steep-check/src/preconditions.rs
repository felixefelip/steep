//! What `TypeConstruction` reads of the contracts store: the `self` a method
//! is entered with, the reads its own contract proves non-nil, and whether
//! each call to a contracted method satisfies the contract.

use steep_rbs::definition::Res;
use steep_syntax::builder::Map;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::construction::{Construction, Context, UNSUPPORTED};
use crate::contracts::{Expr, MethodContract, Predicate};
use crate::type_env::TypeEnv;

const UNSATISFIED: &str = "Ruby::PreconditionUnsatisfied";

thread_local! {
    /// `Thread.current[:steep_contract_send_stack]`: the reads being proved.
    static PROVING: std::cell::RefCell<Vec<(TypeId, Tree)>> = const { std::cell::RefCell::new(Vec::new()) };
}

fn bare(name: &str) -> &str {
    name.strip_prefix("::").unwrap_or(name)
}

fn send(receiver: Option<Tree>, method: &str, loc: &Option<Map>) -> Tree {
    let mut children = vec![match receiver {
        Some(receiver) => Child::Node(receiver),
        None => Child::Nil,
    }];
    children.push(Child::Sym(method.as_bytes().to_vec()));
    Tree {
        kind: "send",
        children,
        loc: loc.clone(),
    }
}

fn chained(mut node: Tree, chain: &[String], loc: &Option<Map>) -> Tree {
    for segment in chain {
        node = send(Some(node), segment, loc);
    }
    node
}

fn lvar(name: &str) -> Tree {
    Tree {
        kind: "lvar",
        children: vec![Child::Sym(name.as_bytes().to_vec())],
        loc: None,
    }
}

impl Construction<'_, '_> {
    /// `apply_contract_self_type`: the `self` every call site of an
    /// instance method passes, where its enforced contract names one.
    pub(crate) fn contract_self_type(
        &mut self,
        ctx: &Context,
        def_kind: &str,
        method_name: &str,
        env: TypeEnv,
    ) -> TypeEnv {
        if self.contracts.is_empty() || def_kind == "defs" {
            return env;
        }
        let Some(class_name) = ctx.class_name.clone() else {
            return env;
        };
        let Some(contract) = self
            .contracts
            .lookup_instance(bare(&class_name), method_name)
        else {
            return env;
        };
        if !contract.enforced {
            return env;
        }
        let Some(ty) = contract
            .requires
            .iter()
            .find_map(|predicate| match predicate {
                Predicate::SelfType(ty) => Some(ty.clone()),
                Predicate::NotNil(_) => None,
            })
        else {
            return env;
        };
        match self.sidecar_type(&ty) {
            Some(observed) => env.with_refined_self(observed),
            None => env,
        }
    }

    fn contract_for_current_method(&self, ctx: &Context) -> Option<MethodContract> {
        if self.contracts.is_empty() {
            return None;
        }
        let method = ctx.method.as_ref()?;
        let class_name = ctx.class_name.as_ref()?;
        self.contracts
            .lookup_instance(bare(class_name), &method.name)
            .cloned()
    }

    /// `enclosing_contract_guarantees?`.
    fn enclosing_contract_guarantees(&self, ctx: &Context, expr: &Expr) -> bool {
        self.contract_for_current_method(ctx)
            .filter(|contract| contract.enforced)
            .is_some_and(|contract| {
                contract
                    .requires
                    .iter()
                    .any(|predicate| matches!(predicate, Predicate::NotNil(e) if e == expr))
            })
    }

    /// `enclosing_instance_method_key`.
    fn enclosing_instance_method_key(ctx: &Context) -> Option<String> {
        let method = ctx.method.as_ref()?;
        let class_name = ctx.class_name.as_ref()?;
        Some(format!("{}#{}", bare(class_name), method.name))
    }

    /// The `[local, attr]` and local aliases of the method being checked.
    fn current_method_aliases(
        &self,
        ctx: &Context,
    ) -> (
        crate::contracts::AttrAliases,
        crate::contracts::LocalAliases,
    ) {
        let (Some(method), Some(class_name)) = (ctx.method.as_ref(), ctx.class_name.as_ref())
        else {
            return Default::default();
        };
        let body = crate::contracts::method_body(self.source.tree, bare(class_name), &method.name);
        match body {
            Some(body) => (
                crate::contracts::local_attr_aliases(
                    Some(body),
                    bare(class_name),
                    &self.registries.return_aliases,
                ),
                crate::contracts::local_aliases(Some(body)),
            ),
            None => Default::default(),
        }
    }

    /// `contract_narrowed_type`: a read the method's enforced contract
    /// requires non-nil, without nil.
    pub(crate) fn contract_narrowed_type(
        &mut self,
        ctx: &Context,
        node: &Tree,
        original: TypeId,
    ) -> Res<Option<TypeId>> {
        if node.kind != "send" {
            return Ok(None);
        }
        let Some(contract) = self.contract_for_current_method(ctx) else {
            return Ok(None);
        };
        if !contract.enforced {
            return Ok(None);
        }
        for predicate in &contract.requires {
            let Predicate::NotNil(expr) = predicate else {
                continue;
            };
            if !self.contract_expression_matches(ctx, expr, node) {
                continue;
            }
            let (truthy, _) = self.builder.factory.partition_union(original)?;
            if let Some(truthy) = truthy.filter(|&t| t != original) {
                return Ok(Some(truthy));
            }
        }
        Ok(None)
    }

    fn contract_expression_matches(&self, ctx: &Context, expr: &Expr, node: &Tree) -> bool {
        if !matches!(expr, Expr::Send { .. }) {
            return false;
        }
        let mut variants = contract_send_variants(expr, None, &None);
        variants.extend(self.alias_substituted_variants(ctx, expr));
        variants.iter().any(|built| built.same_shape(node))
    }

    /// `alias_substituted_variants`.
    fn alias_substituted_variants(&self, ctx: &Context, expr: &Expr) -> Vec<Tree> {
        let Expr::Send { method, chain, .. } = expr else {
            return Vec::new();
        };
        let (aliases, locals) = self.current_method_aliases(ctx);
        let mut full = vec![method.clone()];
        full.extend(chain.iter().cloned());
        let mut variants = Vec::new();
        for ((local, attr), path) in &aliases {
            if path.len() <= full.len() && full[..path.len()] == path[..] {
                let node = send(Some(lvar(local)), attr, &None);
                variants.push(chained(node, &full[path.len()..], &None));
            }
        }
        for (local, alias) in &locals {
            let path = &alias.path;
            if path.len() < full.len() && full[..path.len()] == path[..] {
                variants.push(chained(lvar(local), &full[path.len()..], &None));
            }
        }
        variants
    }

    /// `check_precondition_at_call_site`.
    pub(crate) fn check_precondition_at_call_site(
        &mut self,
        ctx: &Context,
        node: &Tree,
        receiver: Option<&Tree>,
        receiver_type: TypeId,
        method_name: &str,
        decl_names: &[String],
    ) -> Res<()> {
        if self.contracts.is_empty() {
            return Ok(());
        }
        let steep = &self.builder.factory.steep;
        if method_name == "new" && steep.kind(receiver_type) == steep.k.singleton {
            let name = steep.types.text(steep.atom(receiver_type)).to_string();
            self.check_constructor_precondition(ctx, node, &name)?;
            return Ok(());
        }
        let explicit_receiver = receiver.filter(|r| r.kind != "self");
        let narrowable = match explicit_receiver {
            None => true,
            Some(r) => match r.kind {
                "lvar" | "ivar" => true,
                "send" => ctx.env.pure_call(r).is_some() || self.return_forwarding_receiver(ctx, r),
                _ => false,
            },
        };
        if !narrowable {
            return Ok(());
        }
        let mut names = self.precondition_target_type_names(ctx, receiver_type);
        names.extend(decl_names.iter().filter_map(|name| {
            let (owner, _) = name.rsplit_once('#')?;
            Some(owner.to_string())
        }));
        let Some(contract) = names
            .iter()
            .find_map(|name| self.contracts.lookup_instance(bare(name), method_name))
            .cloned()
        else {
            return Ok(());
        };
        let observed_self = match explicit_receiver {
            Some(_) => receiver_type,
            None => ctx.self_type(),
        };
        let text = crate::type_text::to_s(&self.builder.factory.steep, observed_self);
        self.typing
            .borrow_mut()
            .observe_contract_receiver_type(&contract.key, text);
        let enclosing_key = match explicit_receiver {
            Some(_) => None,
            None => Self::enclosing_instance_method_key(ctx),
        };
        let mut all_satisfied = true;
        for predicate in &contract.requires {
            let expr = match predicate {
                Predicate::SelfType(ty) => {
                    let Some(required) = self.sidecar_type(ty) else {
                        continue;
                    };
                    if self.check_relation(ctx, observed_self, required)?.success() {
                        continue;
                    }
                    all_satisfied = false;
                    let note = self.unsatisfied(method_name, &format!("self: {ty}"));
                    self.typing
                        .borrow_mut()
                        .add_noted_error(UNSATISFIED, node, note);
                    continue;
                }
                Predicate::NotNil(expr) => expr,
            };
            if self.precondition_holds(ctx, expr, explicit_receiver, node)? {
                continue;
            }
            if explicit_receiver.is_none() && self.enclosing_contract_guarantees(ctx, expr) {
                continue;
            }
            let translated =
                explicit_receiver.and_then(|r| self.alias_translated_requirement(ctx, expr, r));
            if let Some(translated) = &translated {
                if self.enclosing_contract_guarantees(ctx, translated) {
                    continue;
                }
            }
            all_satisfied = false;
            match translated {
                Some(translated) => {
                    if let Some(key) = Self::enclosing_instance_method_key(ctx) {
                        self.typing
                            .borrow_mut()
                            .observe_precondition_obligation(&key, translated);
                    }
                }
                None => {
                    if let Some(key) = &enclosing_key {
                        self.typing
                            .borrow_mut()
                            .observe_precondition_obligation(key, expr.clone());
                    }
                }
            }
            let note = self.unsatisfied(method_name, &expr.source());
            self.typing
                .borrow_mut()
                .add_noted_error(UNSATISFIED, node, note);
        }
        self.typing
            .borrow_mut()
            .observe_contract_call_site(&contract.key, all_satisfied);
        Ok(())
    }

    /// `alias_translated_requirement`.
    fn alias_translated_requirement(
        &self,
        ctx: &Context,
        expr: &Expr,
        base_receiver: &Tree,
    ) -> Option<Expr> {
        let Expr::Send { method, chain, .. } = expr else {
            return None;
        };
        let (aliases, locals) = self.current_method_aliases(ctx);
        if aliases.is_empty() && locals.is_empty() {
            return None;
        }
        let node = chained(
            send(Some(base_receiver.clone()), method, &None),
            chain,
            &None,
        );
        let path = crate::contracts::resolve_self_path(&node, &aliases, &locals)?;
        (!path.is_empty()).then(|| Expr::self_path(&path))
    }

    /// `check_constructor_precondition_at_new_site`.
    fn check_constructor_precondition(
        &mut self,
        ctx: &Context,
        node: &Tree,
        class_name: &str,
    ) -> Res<()> {
        let class_key = bare(class_name);
        let Some(contract) = self
            .contracts
            .lookup_instance(class_key, "initialize")
            .cloned()
        else {
            return Ok(());
        };
        let Some(bindings) = self.bindings.borrow().entries.get(class_key).cloned() else {
            return Ok(());
        };
        let arguments: Vec<&Child> = node.children.iter().skip(2).collect();
        let enclosing_key = Self::enclosing_instance_method_key(ctx);
        let mut all_satisfied = true;
        for predicate in &contract.requires {
            let Predicate::NotNil(expr) = predicate else {
                continue;
            };
            match translate_constructor_requirement(expr, &bindings, &arguments) {
                Translated::Trivial => continue,
                Translated::Unknown => all_satisfied = false,
                Translated::Expr(translated) => {
                    if self.precondition_holds(ctx, &translated, None, node)?
                        || self.enclosing_contract_guarantees(ctx, &translated)
                    {
                        continue;
                    }
                    all_satisfied = false;
                    if let Some(key) = &enclosing_key {
                        self.typing
                            .borrow_mut()
                            .observe_precondition_obligation(key, translated);
                    }
                }
            }
        }
        self.typing
            .borrow_mut()
            .observe_contract_call_site(&contract.key, all_satisfied);
        Ok(())
    }

    /// `precondition_target_type_names`.
    fn precondition_target_type_names(&self, ctx: &Context, ty: TypeId) -> Vec<String> {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind == steep.k.name_instance {
            return vec![steep.types.text(steep.atom(ty)).to_string()];
        }
        if kind == steep.k.self_type {
            let self_type = ctx.self_type();
            return if steep.kind(self_type) == steep.k.self_type {
                Vec::new()
            } else {
                self.precondition_target_type_names(ctx, self_type)
            };
        }
        if kind == steep.k.intersection {
            return steep
                .kids(ty)
                .to_vec()
                .into_iter()
                .flat_map(|member| self.precondition_target_type_names(ctx, member))
                .collect();
        }
        Vec::new()
    }

    /// `precondition_holds?`: a read of `expr` the flow already knows
    /// non-nil, or one that types non-nil where the call is.
    fn precondition_holds(
        &mut self,
        ctx: &Context,
        expr: &Expr,
        base_receiver: Option<&Tree>,
        at: &Tree,
    ) -> Res<bool> {
        let mut variants = contract_send_variants(expr, base_receiver, &at.loc);
        if let Some(forwarded) =
            base_receiver.and_then(|base| self.return_forwarded_send(ctx, expr, base, &at.loc))
        {
            variants.push(forwarded);
        }
        for built in variants {
            if let Some(entry) = ctx.env.pure_call(&built) {
                if entry.ty.is_some_and(|ty| !self.contract_nullable(ty)) {
                    return Ok(true);
                }
            }
            if self.contract_send_non_nil(ctx, &built)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `return_forwarded_send`: `X.m.<head>.<chain>` as `X.<chain>`, where
    /// the proxy `m` returns hands `X` back through its reader `<head>`.
    fn return_forwarded_send(
        &self,
        ctx: &Context,
        expr: &Expr,
        base_receiver: &Tree,
        loc: &Option<Map>,
    ) -> Option<Tree> {
        if self.registries.return_forwarding.is_empty() {
            return None;
        }
        let Expr::Send { method, chain, .. } = expr else {
            return None;
        };
        let (inner, forwarding) = self.forwarding_call(base_receiver)?;
        self.typing.borrow().type_of(inner)?;
        let readers = self.forwarding_readers(ctx, inner, &forwarding)?;
        if !readers.contains(method) {
            return None;
        }
        Some(chained(inner.clone(), chain, loc))
    }

    /// `X.m` without arguments: `X` and `m`.
    fn forwarding_call<'t>(&self, node: &'t Tree) -> Option<(&'t Tree, String)> {
        if node.kind != "send" || node.children.len() != 2 {
            return None;
        }
        Some((
            node.node(0)?,
            crate::construction::sym(node.children.get(1))?,
        ))
    }

    /// `forwarding_readers_for`: the readers registered for
    /// `receiver.method`, by the receiver's type.
    fn forwarding_readers(
        &self,
        ctx: &Context,
        receiver: &Tree,
        method: &str,
    ) -> Option<std::collections::BTreeSet<String>> {
        let ty = self.typing.borrow().type_of(receiver)?;
        self.precondition_target_type_names(ctx, ty)
            .iter()
            .find_map(|name| self.registries.forwarded_readers(bare(name), method))
            .cloned()
    }

    /// `return_forwarding_receiver?`.
    fn return_forwarding_receiver(&self, ctx: &Context, node: &Tree) -> bool {
        if self.registries.return_forwarding.is_empty() {
            return false;
        }
        self.forwarding_call(node)
            .is_some_and(|(inner, method)| self.forwarding_readers(ctx, inner, &method).is_some())
    }

    /// `contract_send_type_non_nil?`: the read typed aside, a read already
    /// being proved further up left unproved.
    fn contract_send_non_nil(&mut self, ctx: &Context, read: &Tree) -> Res<bool> {
        let self_type = ctx.self_type();
        let proving = PROVING.with(|stack| {
            stack
                .borrow()
                .iter()
                .any(|(ty, node)| *ty == self_type && node.same_shape(read))
        });
        if proving {
            return Ok(false);
        }
        PROVING.with(|stack| stack.borrow_mut().push((self_type, read.clone())));
        self.typing.borrow_mut().new_child();
        let result = self.synthesize(ctx, read, None, false);
        let layer = self.typing.borrow_mut().take_child();
        PROVING.with(|stack| stack.borrow_mut().pop());
        match result {
            Ok((ty, _)) => Ok(crate::construction::Typing::layer_errors(&layer) == 0
                && !self.contract_nullable(ty)),
            Err(error) if error.starts_with(UNSUPPORTED) => Err(error),
            Err(_) => Ok(false),
        }
    }

    /// `contract_nullable_type?`.
    fn contract_nullable(&self, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind == steep.k.nil {
            return true;
        }
        kind == steep.k.union
            && steep
                .kids(ty)
                .iter()
                .any(|&member| self.contract_nullable(member))
    }
}

/// `build_contract_send_variants`: the read `expr` is, off the implicit and
/// the explicit `self`, or off `base_receiver`.
fn contract_send_variants(
    expr: &Expr,
    base_receiver: Option<&Tree>,
    loc: &Option<Map>,
) -> Vec<Tree> {
    let Expr::Send {
        receiver,
        method,
        chain,
    } = expr
    else {
        return Vec::new();
    };
    if **receiver != Expr::SelfRef {
        return Vec::new();
    }
    let bases: Vec<Option<Tree>> = match base_receiver {
        Some(base) => vec![Some(base.clone())],
        None => vec![
            None,
            Some(Tree {
                kind: "self",
                children: Vec::new(),
                loc: None,
            }),
        ],
    };
    bases
        .into_iter()
        .map(|base| chained(send(base, method, loc), chain, loc))
        .collect()
}

enum Translated {
    Trivial,
    Unknown,
    Expr(Expr),
}

/// `translate_constructor_requirement`.
fn translate_constructor_requirement(
    expr: &Expr,
    bindings: &std::collections::BTreeMap<crate::constructor_bindings::canon::Sym, usize>,
    arguments: &[&Child],
) -> Translated {
    let Expr::Send {
        receiver,
        method,
        chain,
    } = expr
    else {
        return Translated::Unknown;
    };
    if **receiver != Expr::SelfRef {
        return Translated::Unknown;
    }
    let Some(&index) = bindings.get(&crate::constructor_bindings::canon::Sym(method.clone()))
    else {
        return Translated::Unknown;
    };
    match arguments.get(index) {
        Some(Child::Node(argument)) if argument.kind == "self" => {}
        _ => return Translated::Unknown,
    }
    if chain.is_empty() {
        return Translated::Trivial;
    }
    Translated::Expr(Expr::self_path(chain))
}

impl Construction<'_, '_> {
    /// `Diagnostic::Ruby::PreconditionUnsatisfied`.
    fn unsatisfied(&self, method_name: &str, expression_source: &str) -> crate::construction::Note {
        crate::construction::Note {
            header: Some(format!(
                "`{method_name}` requires `{expression_source}` to be non-nil here"
            )),
            detail: self
                .contracts
                .source
                .as_ref()
                .map(|source| format!("Contract source: {source}")),
            ..Default::default()
        }
    }
}

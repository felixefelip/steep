//! `DefinedMethods.harvested_check`: a block the specializations run found
//! to be the body of a method (`HarvestedMethods`), checked, after the call
//! it is written at, as each of those methods.

use std::collections::BTreeSet;
use std::rc::Rc;

use steep_rbs::definition::{Definition, Res};
use steep_syntax::{Child, Tree};
use steep_types::{Symbol, TypeId};

use crate::construction::{Construction, Context, Pair};

impl Construction<'_, '_> {
    /// `DefinedMethods.check` of a `define_method(:name) { … }` in a class
    /// body: the method it defines checked as a `def` of it would be, where
    /// the class declares it.
    pub(crate) fn check_defined(
        &mut self,
        ctx: &Context,
        node: &Tree,
        name: &str,
        singleton: bool,
    ) -> Res<Option<Pair>> {
        let (self_type, definition) = if singleton {
            let definition = ctx.module_definition.clone().map(|owner| (owner, true));
            (ctx.module_type, definition)
        } else {
            (ctx.instance_type, ctx.instance_definition.clone())
        };
        if singleton
            && !ctx
                .instance_type
                .is_some_and(|ty| self.is_kind(ty, |k| k.name_instance))
        {
            return Ok(None);
        }
        let (Some(self_type), Some((owner, on_singleton))) = (self_type, definition) else {
            return Ok(None);
        };
        let builder = &mut self.builder.factory.builder;
        let definition = if on_singleton {
            builder.build_singleton(&owner)?
        } else {
            builder.build_instance(&owner)?
        };
        if definition.method(name).is_none() || !self.module_defines(ctx, singleton) {
            return Ok(None);
        }
        let send = node.node(0).ok_or("block call")?;
        let mut constr = ctx.clone();
        for index in [0, 2] {
            if let Some(child) = send.node(index) {
                constr = self.synthesize(&constr, child, None, false)?.1;
            }
        }
        let definition = (owner, on_singleton, definition);
        self.check_block_method(&constr, node, name, self_type, definition, Vec::new())?;
        {
            let mut defined = ctx.defined.borrow_mut();
            let methods = if singleton {
                &mut defined.module
            } else {
                &mut defined.instance
            };
            methods.insert(name.to_string());
        }
        let symbol = self.instance("::Symbol");
        let k = self.builder.factory.steep.k.literal;
        let atom = format!("y:{}", crate::literal::escape(name.as_bytes()));
        let literal = self.builder.factory.steep.intern(k, &atom, &[]);
        let mut typing = self.typing.borrow_mut();
        typing.add_typing(send, symbol);
        typing.add_typing(node, literal);
        Ok(Some((literal, constr)))
    }

    /// `module_define_method?`.
    fn module_defines(&mut self, ctx: &Context, singleton: bool) -> bool {
        let self_type = ctx.self_type();
        if !self.is_kind(self_type, |k| k.singleton) {
            return false;
        }
        let name: Rc<str> = self.atom_text(self_type).into();
        let builder = &mut self.builder.factory.builder;
        let definition = if singleton {
            builder.build_instance(&"::Class".into())
        } else {
            builder.build_singleton(&name)
        };
        definition.is_ok_and(|definition| {
            definition
                .method("define_method")
                .and_then(|method| method.defs().last())
                .is_some_and(|def| def.defined_in().as_ref() == "::Module")
        })
    }

    /// `harvested_check`: a block a run found to be a method's body,
    /// checked after the call it is written at as that method: under the
    /// arguments a run checks it with, or, where its frame is checked under
    /// its declaration, as each method it was found to be the body of.
    pub(crate) fn harvested_check(&mut self, ctx: &Context, node: &Tree, pair: Pair) -> Res<Pair> {
        if node.kind != "block" {
            return Ok(pair);
        }
        if let Some(arguments) = self.specialization_arguments(node) {
            let offset = crate::local_assignments::expression_begin(node).unwrap_or(0);
            let Some(key) = self
                .specializations
                .defined_method(&self.source.path, offset)
                .map(str::to_string)
            else {
                return Ok(pair);
            };
            return self.check_as(ctx, node, pair, &[key], arguments.self_type);
        }
        let frame = ctx
            .method
            .as_ref()
            .map(|method| method.def_node() as *const Tree);
        // SAFETY: the method context's node is a node of the tree being checked.
        if frame.is_some_and(|frame| self.specialization_arguments(unsafe { &*frame }).is_some()) {
            return Ok(pair);
        }
        let Some(site) = self.block_site(node) else {
            return Ok(pair);
        };
        let Some(keys) = self.specializations.body_methods(&site) else {
            return Ok(pair);
        };
        self.check_as(ctx, node, pair, &keys, None)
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
    fn check_as(
        &mut self,
        ctx: &Context,
        node: &Tree,
        pair: Pair,
        keys: &[String],
        self_type: Option<TypeId>,
    ) -> Res<Pair> {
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
            self.check_method(ctx, node, &owner, &name, singleton, definition, self_type)?;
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
        definition: Rc<Definition>,
        self_type: Option<TypeId>,
    ) -> Res<()> {
        let self_type = if let Some(self_type) = self_type {
            self_type
        } else if singleton {
            let k = self.builder.factory.steep.k.singleton;
            self.builder.factory.steep.intern(k, owner, &[])
        } else {
            self.builder.factory.instance_type(owner)
        };
        let captured = self.captured_locals(ctx, node);
        let definition = (owner.into(), singleton, definition);
        self.check_block_method(ctx, node, name, self_type, definition, captured)
    }

    /// The block `node` checked as the body of the method `name`.
    fn check_block_method(
        &mut self,
        ctx: &Context,
        node: &Tree,
        name: &str,
        self_type: TypeId,
        definition: (Rc<str>, bool, Rc<Definition>),
        captured: Vec<(String, TypeId)>,
    ) -> Res<()> {
        let params = node.node(1).ok_or("block params")?;
        let (method, _) =
            self.for_new_method(ctx, name, node, params, Some(self_type), Some(definition))?;
        let bounds: Vec<(Symbol, Option<TypeId>)> =
            method.upper_bounds().map(|(n, t)| (n, Some(t))).collect();
        self.builder.push_bounds(0, bounds);
        let result = (|| -> Res<()> {
            let mut env = (*method.env).clone();
            for (local, ty) in captured {
                env = env.assign_local_variables_pub(&[(local, ty)]);
            }
            let method = method.with_env(env);
            let method = self.synthesize_children(&method, params)?;
            if let Some(body) = node.node(2) {
                let pair = self.method_body_check(&method, node, body, false)?;
                self.record_exit(&method, node, &pair)?;
            }
            Ok(())
        })();
        self.builder.pop_bounds(0);
        result
    }

    /// `captured_locals`: each local the block reads of its frame, as the
    /// frame holds it. One the frame assigns may hold what the assignments
    /// give it too, or, where those are not known, any value of its class.
    fn captured_locals(&mut self, ctx: &Context, node: &Tree) -> Vec<(String, TypeId)> {
        let assigned = match &ctx.method {
            // SAFETY: the method context's node is a node of the tree being checked.
            Some(method) => assigned_in(unsafe { &*method.node }),
            None => BTreeSet::new(),
        };
        let any = self.base_of(|k| k.any);
        let offset = crate::local_assignments::expression_begin(node).unwrap_or(0);
        let method = self
            .specializations
            .defined_method(&self.source.path, offset)
            .map(str::to_string);
        captured_names(node)
            .iter()
            .map(|local| {
                let ty = ctx.env.name(local).unwrap_or(any);
                if !assigned.contains(local) {
                    return (local.clone(), ty);
                }
                let written = method
                    .as_ref()
                    .and_then(|method| self.specializations.written_local(method, local));
                let ty = match written {
                    Some(written) => {
                        let held: Vec<TypeId> = std::iter::once(ty).chain(written).collect();
                        self.builder.factory.steep.union(&held)
                    }
                    None => self.widen_literals(ty),
                };
                (local.clone(), ty)
            })
            .collect()
    }
}

fn block_parameters(block: &Tree) -> Vec<String> {
    let mut names = Vec::new();
    if let Some(params) = block.node(1) {
        crate::local_assignments::each_node(params, &mut |param| {
            if param.kind != "args" {
                names.extend(crate::construction::sym(param.children.first()));
            }
        });
    }
    names
}

/// Whether a parameter of `block` takes the name of the outer `local`.
pub(crate) fn shadows(block: &Tree, local: &str) -> bool {
    block_parameters(block).iter().any(|name| name == local)
}

/// The locals `block` reads of the frame it is written in.
pub(crate) fn captured_names(block: &Tree) -> BTreeSet<String> {
    let mut own = BTreeSet::new();
    let mut read = BTreeSet::new();
    crate::collector::locals(block.node(1), &mut own, &mut read);
    crate::collector::locals(block.node(2), &mut own, &mut read);
    read.difference(&own).cloned().collect()
}

/// The locals `def_node` assigns, in its blocks too.
pub(crate) fn assigned_in(def_node: &Tree) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    assigned_names(crate::accumulators::body_of(def_node), &[], &mut names);
    names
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
            inner.extend(block_parameters(node));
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

impl Construction<'_, '_> {
    /// `DefinedMethods.definition`: the key of the method a `define_method`
    /// at `node` defines in a body checked under `arguments`, and its block,
    /// where its receiver's type names a class, its name is a literal there,
    /// and its block is written there, is the block the call handed the
    /// body, or is a proc a local holds.
    pub(crate) fn defined_by(
        &mut self,
        node: &Tree,
        def_node: &Tree,
        arguments: &crate::arguments::Arguments,
    ) -> Option<(String, *const Tree)> {
        let send = if node.kind == "block" {
            node.node(0)?
        } else {
            node
        };
        let block: *const Tree = if node.kind == "block" {
            node
        } else {
            let handed = match send.children.last() {
                Some(Child::Node(last)) => last,
                _ => return None,
            };
            handed_block(handed, def_node, arguments)?
        };
        let name = self.literal_name(send.node(2)?)?;
        let (owner, singleton) = self.definee(node, send.node(0))?;
        if !self.module_call(node) {
            return None;
        }
        let separator = if singleton { "." } else { "#" };
        Some((
            format!("{}{separator}{name}", owner.trim_start_matches("::")),
            block,
        ))
    }

    /// `literal_name`: a symbol or string literal's text.
    fn literal_name(&self, node: &Tree) -> Option<String> {
        let ty = self.typing.borrow().type_of(node)?;
        let steep = &self.builder.factory.steep;
        if steep.kind(ty) != steep.k.literal {
            return None;
        }
        let atom = steep.types.text(steep.atom(ty));
        let text = atom
            .strip_prefix("y:")
            .or_else(|| atom.strip_prefix("s:"))?;
        Some(String::from_utf8_lossy(&crate::literal::unescape(text)).into_owned())
    }

    /// `definee`: the class a method is defined on, and whether on its
    /// class object.
    fn definee(&self, node: &Tree, receiver: Option<&Tree>) -> Option<(String, bool)> {
        let typing = self.typing.borrow();
        let ty = match receiver {
            Some(receiver) => typing.type_of(receiver)?,
            None => typing.facts_of(node)?.self_type,
        };
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        let name = steep.types.text(steep.atom(ty)).to_string();
        if kind == steep.k.meta_class {
            Some((name, true))
        } else if kind == steep.k.singleton {
            Some((name, false))
        } else {
            None
        }
    }

    /// `module_call?`: resolved to `Module#define_method`, whether or not
    /// its arguments check.
    fn module_call(&self, node: &Tree) -> bool {
        let typing = self.typing.borrow();
        let Some(call) = typing.call_of(node) else {
            return false;
        };
        matches!(
            call.kind,
            crate::construction::CallKind::Typed | crate::construction::CallKind::Error
        ) && matches!(call.decl_names.as_slice(), [decl] if decl.trim_start_matches("::") == "Module#define_method")
    }

    /// `HarvestedMethods::Walk#entered`'s callee: the arguments a call to a
    /// writer passes, under the `self` it was made with, run on the `self`
    /// the callee's body runs on.
    pub(crate) fn frame_callee(&mut self, node: &Tree) -> Res<Option<crate::arguments::Arguments>> {
        let call = self.typing.borrow().call_of(node).cloned();
        let Some(call) = call else { return Ok(None) };
        let Some(callee) = self.recorded_arguments(node, &call)? else {
            return Ok(None);
        };
        let frame_self = self
            .typing
            .borrow()
            .facts_of(node)
            .map(|facts| facts.self_type);
        let Some(frame_self) = frame_self else {
            return Ok(None);
        };
        let mut callee = callee.resolve_self(&mut self.builder.factory.steep, frame_self);
        let send = if node.kind == "block" {
            node.node(0).unwrap_or(node)
        } else {
            node
        };
        let callee_self = if crate::evals::on_self(send) {
            Some(frame_self)
        } else {
            self.callee_self(send)
        };
        if callee_self.is_some() {
            callee = callee.with_self(callee_self);
        }
        Ok(Some(callee))
    }
}

/// `handed_block`: the block a `&value` hands on: the frame's own block,
/// which the call's arguments hold, or a proc the frame assigns to a local
/// once.
fn handed_block(
    handed: &Tree,
    def_node: &Tree,
    arguments: &crate::arguments::Arguments,
) -> Option<*const Tree> {
    if handed.kind != "block_pass" {
        return None;
    }
    let local = handed.node(0);
    let local_name = local
        .filter(|local| local.kind == "lvar")
        .and_then(|local| crate::construction::sym(local.children.first()));
    if local.is_none() || (local_name.is_some() && local_name == block_param(def_node)) {
        // SAFETY: a block node of a source the run keeps.
        return arguments
            .block_node
            .filter(|&block| unsafe { &*block }.kind == "block");
    }
    assigned_proc(crate::accumulators::body_of(def_node)?, &local_name?)
}

fn block_param(def_node: &Tree) -> Option<String> {
    let args = def_node.node(if def_node.kind == "defs" { 2 } else { 1 })?;
    crate::local_assignments::nodes(args)
        .find(|arg| arg.kind == "blockarg")
        .and_then(|arg| crate::construction::sym(arg.children.first()))
}

/// `assigned_proc`: the proc `local` is assigned once in `body`.
fn assigned_proc(body: &Tree, local: &str) -> Option<*const Tree> {
    let mut assignments: Vec<Option<&Tree>> = Vec::new();
    crate::local_assignments::each_node(body, &mut |node| {
        if node.kind == "lvasgn"
            && crate::construction::sym(node.children.first()).as_deref() == Some(local)
        {
            assignments.push(node.node(1));
        }
    });
    let [Some(value)] = assignments.as_slice() else {
        return None;
    };
    (value.kind == "block" && value.node(0).is_some_and(proc_maker))
        .then_some(*value as *const Tree)
}

/// `proc_maker?`: `proc`, `lambda`, `->` or `Proc.new`.
fn proc_maker(send: &Tree) -> bool {
    if send.kind == "lambda" {
        return true;
    }
    if send.kind != "send" {
        return false;
    }
    let name = crate::construction::sym(send.children.get(1));
    match send.node(0) {
        None => matches!(name.as_deref(), Some("proc" | "lambda")),
        Some(receiver) => {
            name.as_deref() == Some("new")
                && receiver.kind == "const"
                && receiver.node(0).is_none()
                && crate::construction::sym(receiver.children.get(1)).as_deref() == Some("Proc")
        }
    }
}

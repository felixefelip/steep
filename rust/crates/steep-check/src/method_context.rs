//! `Context::MethodContext` and the analyses it memoizes over its method's
//! body: `ValueUses`, `HeldLocals` (with `decided`) and `HeldIvars`.

use steep_types::collections::{HashMap, HashSet};

use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::held_locals::{reassigned_parameters, HeldLocals};
use crate::local_assignments::{argument_values, nodes, sym};

type Id = *const Tree;

const SCOPES: &[&str] = &["def", "defs", "class", "module", "sclass"];
const CLOSURES: &[&str] = &["block", "numblock"];
const LOOPS: &[&str] = &["while", "until", "while_post", "until_post", "for"];

/// The method a body is checked as part of: its `def` node, in the file's
/// tree, and its name.
pub struct MethodContext {
    pub node: Id,
    pub name: String,
    /// `annotations.return_type || method_type.type.return_type || untyped`.
    pub return_type: TypeId,
    /// `method_type&.block`.
    pub block_type: Option<crate::iface::Block>,
    /// Whether the method has a method type, and if so whether its
    /// parameters are known (`method_type.type.params`).
    pub params_known: Option<bool>,
    /// `forward_arg_type`.
    pub forward_arg_type: Option<crate::defs::ForwardArg>,
    /// The definition `for_new_method` was given.
    pub definition: Option<std::rc::Rc<steep_rbs::definition::Definition>>,
    /// The type that definition is of, and whether it is the singleton's.
    pub defined_on: Option<(std::rc::Rc<str>, bool)>,
    /// `method_type`.
    pub method_type: Option<TypeId>,
}

impl MethodContext {
    /// SAFETY: the `def` node outlives every construction over its file.
    pub fn def_node(&self) -> &Tree {
        unsafe { &*self.node }
    }

    /// `block_param_name`: the block parameter's name, `*block` for an
    /// anonymous `&`.
    pub fn block_param_name(&self) -> Option<String> {
        let def_node = self.def_node();
        let args = def_node.node(if def_node.kind == "defs" { 2 } else { 1 })?;
        let blockarg = crate::local_assignments::nodes(args).find(|a| a.kind == "blockarg")?;
        Some(match blockarg.children.first() {
            Some(steep_syntax::Child::Sym(name)) => String::from_utf8_lossy(name).into_owned(),
            _ => crate::defs::ANONYMOUS_BLOCK.to_string(),
        })
    }
}

fn body(def_node: &Tree) -> Option<&Tree> {
    def_node.node(if def_node.kind == "defs" { 3 } else { 2 })
}

/// `TypeInference::ValueUses`: how a method body uses each value.
#[derive(Default)]
pub struct ValueUses {
    discarded: HashSet<Id>,
    returned: HashSet<Id>,
    receivers: HashSet<Id>,
    /// `@receiving`: the call each receiver is the receiver of, a block's
    /// for a call written with one.
    receiving: steep_types::collections::HashMap<Id, Id>,
    arguments: HashSet<Id>,
    assignments: HashMap<Id, Id>,
    repeated: HashSet<Id>,
}

impl ValueUses {
    pub fn of(def_node: &Tree) -> ValueUses {
        let mut uses = ValueUses::default();
        if let Some(body) = body(def_node) {
            crate::held_locals::each_value_of(body, &mut |node| {
                uses.returned.insert(node as Id);
            });
            uses.walk(body, false);
        }
        uses
    }

    fn walk(&mut self, node: &Tree, repeated: bool) {
        if SCOPES.contains(&node.kind) {
            return;
        }
        if repeated {
            self.repeated.insert(node as Id);
        }
        match node.kind {
            "begin" | "kwbegin" => {
                let children: Vec<&Tree> = nodes(node).collect();
                if let Some((_, rest)) = children.split_last() {
                    for child in rest {
                        self.discarded.insert(*child as Id);
                    }
                }
            }
            "block" | "numblock" | "itblock" => {
                if let Some(call) = node.node(0).filter(|call| call.kind != "lambda") {
                    if let Some(receiver) = call.node(0) {
                        self.receiving.insert(receiver as Id, node as Id);
                    }
                }
            }
            "send" | "csend" => {
                if let Some(receiver) = node.node(0) {
                    self.receiving.entry(receiver as Id).or_insert(node as Id);
                    self.receivers.insert(receiver as Id);
                }
                let args: Vec<&Tree> = node
                    .children
                    .iter()
                    .skip(2)
                    .filter_map(|c| match c {
                        Child::Node(t) => Some(t),
                        _ => None,
                    })
                    .collect();
                for argument in argument_values(&args) {
                    self.arguments.insert(argument as Id);
                }
            }
            "ivasgn" => {
                if let Some(value) = node.node(1) {
                    self.assignments.insert(value as Id, node as Id);
                }
            }
            _ => {}
        }
        for (index, child) in node.children.iter().enumerate() {
            if let Child::Node(child) = child {
                self.walk(
                    child,
                    repeated || crate::local_assignments::repeats(node, index),
                );
            }
        }
    }

    /// `repeated?`: the node may run more than once in one run of the body.
    pub fn repeated(&self, node: &Tree) -> bool {
        self.repeated.contains(&(node as Id))
    }

    pub fn receiver(&self, node: &Tree) -> bool {
        self.receivers.contains(&(node as Id))
    }

    /// `receiving_call`: the call `node` is the receiver of.
    pub fn receiving_call(&self, node: &Tree) -> Option<&Tree> {
        let call = *self.receiving.get(&(node as Id))?;
        // SAFETY: a node of the same body.
        Some(unsafe { &*call })
    }

    pub fn argument(&self, node: &Tree) -> bool {
        self.arguments.contains(&(node as Id))
    }

    pub fn left(&self, node: &Tree) -> bool {
        self.discarded.contains(&(node as Id)) || self.returned.contains(&(node as Id))
    }

    pub fn taken(&self, node: &Tree) -> bool {
        !self.left(node) && !self.receiver(node)
    }

    /// `kept_in`: the ivar a statement assigns the node to.
    /// `return_dropped`: the caller drops what the body returns
    /// (`initialize`), so a returned assignment is a statement too.
    pub fn kept_in(&self, node: &Tree, return_dropped: bool) -> Option<String> {
        let assignment = *self.assignments.get(&(node as Id))?;
        if !self.discarded.contains(&assignment)
            && !(return_dropped && self.returned.contains(&assignment))
        {
            return None;
        }
        // SAFETY: an assignment node of the same body.
        sym(unsafe { &*assignment }.children.first())
    }
}

/// `HeldLocals.without_decided_branches`: the body with each `if` whose
/// condition is typed `true`, `false` or `nil` replaced by the branch taken.
pub fn without_decided_branches(
    node: &Tree,
    decided: &dyn Fn(&Tree) -> Option<usize>,
) -> Option<Tree> {
    if node.kind == "if" {
        if let Some(index) = node.node(0).and_then(decided) {
            return Some(match node.node(index) {
                Some(taken) => {
                    without_decided_branches(taken, decided).unwrap_or_else(|| taken.clone())
                }
                None => Tree {
                    kind: "nil",
                    children: Vec::new(),
                    loc: None,
                },
            });
        }
    }
    let mut changed = false;
    let children: Vec<Child> = node
        .children
        .iter()
        .map(|child| match child {
            Child::Node(tree) => match without_decided_branches(tree, decided) {
                Some(pruned) => {
                    changed = true;
                    Child::Node(pruned)
                }
                None => child.clone(),
            },
            other => other.clone(),
        })
        .collect();
    changed.then(|| Tree {
        kind: node.kind,
        children,
        loc: node.loc.clone(),
    })
}

/// The analyses a method context memoizes.
pub struct MethodAnalyses {
    pub value_uses: ValueUses,
    pub held_locals: HeldLocals,
    pub reassigned: HashSet<String>,
}

impl MethodAnalyses {
    pub fn of(def_node: &Tree) -> MethodAnalyses {
        let reassigned = reassigned_parameters(def_node);
        MethodAnalyses {
            value_uses: ValueUses::of(def_node),
            held_locals: HeldLocals::of(def_node, &reassigned),
            reassigned,
        }
    }
}

/// `TypeInference::HeldIvars`: which ivars a method body holds, the way
/// `HeldLocals` holds locals.
#[derive(Default)]
pub struct HeldIvars {
    names: HashSet<String>,
    values: HashMap<Id, String>,
    escaped: HashSet<String>,
}

/// What `HeldIvars` asks of a self call `name`: the ivar it reads, if it is
/// an attribute reader.
pub type Reader<'r> = dyn FnMut(&str) -> Result<Option<String>, String> + 'r;

impl HeldIvars {
    /// `held?`: nothing but `self` names what the ivar holds.
    pub fn held(&self, ivar: &str) -> bool {
        self.names.contains(ivar)
    }

    /// `held_name`: the ivar a held value is assigned to.
    pub fn held_name(&self, node: &Tree) -> Option<&str> {
        self.values
            .get(&(node as Id))
            .filter(|name| self.names.contains(*name))
            .map(String::as_str)
    }

    /// `escapes?`: the body reaches `name` other than through calls on it.
    pub fn escapes(&self, name: &str) -> bool {
        self.escaped.contains(name)
    }

    pub fn held_value(&self, node: &Tree) -> bool {
        self.values
            .get(&(node as Id))
            .is_some_and(|name| self.names.contains(name))
    }

    /// `taken`: whether a caller may take what a method of the `def`'s name
    /// answers (`ConstructorBindingRegistry#answer_taken?`).
    pub fn of(def_node: &Tree, reader: &mut Reader<'_>, taken: bool) -> Result<HeldIvars, String> {
        let answer_dropped = def_node.kind == "def" && !taken;
        let initializer = def_node.kind == "def"
            && sym(def_node.children.first()).as_deref() == Some("initialize");
        let mut walk = IvarWalk {
            reader,
            answer_dropped,
            initializer,
            mentioned: Vec::new(),
            escaped: HashSet::default(),
            assigned: Vec::new(),
        };
        if let Some(body) = body(def_node) {
            walk.walk(body, &mut Vec::new(), false)?;
        }
        let mut held = HeldIvars {
            escaped: walk.escaped.clone(),
            ..HeldIvars::default()
        };
        for name in &walk.mentioned {
            if !walk.escaped.contains(name) {
                held.names.insert(name.clone());
            }
        }
        for (name, value) in &walk.assigned {
            if held.names.contains(name) {
                for leaf in branch_values(Some(value)) {
                    held.values.insert(leaf as Id, name.clone());
                }
            }
        }
        Ok(held)
    }
}

fn branch_values(node: Option<&Tree>) -> Vec<&Tree> {
    let Some(node) = node else { return vec![] };
    match node.kind {
        "if" => node.children[1..]
            .iter()
            .filter_map(|c| match c {
                Child::Node(t) => Some(t),
                _ => None,
            })
            .flat_map(|branch| branch_values(Some(branch)))
            .collect(),
        "begin" => match node.children.last() {
            Some(Child::Node(last)) => branch_values(Some(last)),
            _ => vec![],
        },
        _ => vec![node],
    }
}

struct IvarWalk<'w, 'r, 't> {
    reader: &'w mut Reader<'r>,
    answer_dropped: bool,
    initializer: bool,
    mentioned: Vec<String>,
    escaped: HashSet<String>,
    assigned: Vec<(String, &'t Tree)>,
}

impl<'t> IvarWalk<'_, '_, 't> {
    fn walk(
        &mut self,
        node: &'t Tree,
        parents: &mut Vec<&'t Tree>,
        detached: bool,
    ) -> Result<(), String> {
        if SCOPES.contains(&node.kind) {
            return Ok(());
        }
        if let Some(name) = self.ivar_of(node)? {
            if !self.mentioned.contains(&name) {
                self.mentioned.push(name.clone());
            }
            self.visit_ivar(node, name, parents, detached)?;
        }
        parents.push(node);
        for (index, child) in node.children.iter().enumerate() {
            if let Child::Node(child) = child {
                let detaches = detached
                    || if CLOSURES.contains(&node.kind)
                        || node.kind == "rescue"
                        || node.kind == "ensure"
                    {
                        index > 0
                    } else {
                        LOOPS.contains(&node.kind)
                    };
                self.walk(child, parents, detaches)?;
            }
        }
        parents.pop();
        Ok(())
    }

    fn ivar_of(&mut self, node: &Tree) -> Result<Option<String>, String> {
        match node.kind {
            "ivar" | "ivasgn" => Ok(sym(node.children.first())),
            "send" if node.children.len() == 2 && node.node(0).is_none_or(|r| r.kind == "self") => {
                match sym(node.children.get(1)) {
                    Some(name) => (self.reader)(&name),
                    None => Ok(None),
                }
            }
            _ => Ok(None),
        }
    }

    fn visit_ivar(
        &mut self,
        node: &'t Tree,
        name: String,
        parents: &[&'t Tree],
        detached: bool,
    ) -> Result<(), String> {
        if node.kind == "ivasgn" {
            let value = node.node(1);
            let (statement, around): (Option<&Tree>, &[&Tree]) = match value {
                Some(_) => (Some(node), parents),
                None => {
                    let len = parents.len();
                    (
                        if len >= 2 {
                            Some(parents[len - 2])
                        } else {
                            None
                        },
                        if len >= 2 { &parents[..len - 2] } else { &[] },
                    )
                }
            };
            let value = value.or_else(|| parallel_value(node, parents));
            let is_statement = statement.is_some_and(|s| self.statement(s, around));
            match value {
                Some(value) if !detached && is_statement => self.assigned.push((name, value)),
                _ => {
                    self.escaped.insert(name);
                }
            }
        } else if detached || !self.received(node, parents, &name)? {
            self.escaped.insert(name);
        }
        Ok(())
    }

    fn statement(&self, node: &Tree, parents: &[&Tree]) -> bool {
        let Some((parent, rest)) = parents.split_last() else {
            return self.initializer || self.answer_dropped;
        };
        match parent.kind {
            "begin" => {
                let last_is_node =
                    matches!(parent.children.last(), Some(Child::Node(l)) if std::ptr::eq(l, node));
                !last_is_node || self.statement(parent, rest)
            }
            "if" => {
                !parent.node(0).is_some_and(|c| std::ptr::eq(c, node))
                    && self.statement(parent, rest)
            }
            _ => false,
        }
    }

    fn received(&mut self, node: &Tree, parents: &[&Tree], name: &str) -> Result<bool, String> {
        let Some(call) = parents.last() else {
            return Ok(false);
        };
        if !matches!(call.kind, "send" | "csend")
            || !call.node(0).is_some_and(|r| std::ptr::eq(r, node))
        {
            return Ok(false);
        }
        Ok(self.mentions(call, name)? == 1)
    }

    fn mentions(&mut self, node: &Tree, name: &str) -> Result<usize, String> {
        let mut count = usize::from(self.ivar_of(node)?.as_deref() == Some(name));
        for child in nodes(node) {
            count += self.mentions(child, name)?;
        }
        Ok(count)
    }
}

fn parallel_value<'t>(node: &Tree, parents: &[&'t Tree]) -> Option<&'t Tree> {
    let len = parents.len();
    let mlhs = *parents.get(len.checked_sub(1)?)?;
    let masgn = *parents.get(len.checked_sub(2)?)?;
    let values = masgn.node(1)?;
    if mlhs.kind != "mlhs" || values.kind != "array" || nodes(values).any(|v| v.kind == "splat") {
        return None;
    }
    let index = mlhs
        .children
        .iter()
        .position(|c| matches!(c, Child::Node(t) if std::ptr::eq(t, node)))?;
    values.node(index)
}

//! What the language server asks about the code at a position: hover, "go to
//! definition", signature help and completion.

use std::cell::RefCell;

use steep_rbs::definition::{Name, Res};
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use super::{call_decls, decls, CallDecl, CharLines, CheckError, Checked, Session};
use crate::builder::{Builder, Config};
use crate::construction::{CallKind, CallRecord, Context};
use crate::literal::Folder;
use crate::literal_method_registry::LiteralMethodRegistry;
use crate::shape::Overload;
use crate::types::Steep;

/// A node's kind, and its expression's range as `CharLines` counts it.
pub type NodeKey = (String, [usize; 4]);

/// The context the code at the cursor is checked in, its types as text.
pub struct Scope {
    pub locals: Vec<(String, String)>,
    pub ivars: Vec<(String, String)>,
    /// `module_context.nesting` and `constant_env.context`, outermost first.
    pub nesting: Vec<Option<String>>,
    pub constant_context: Vec<Option<String>>,
    pub type_params: Vec<String>,
    pub method: Option<MethodScope>,
}

/// The `def` the cursor is in, and the type whose definition declares it.
pub struct MethodScope {
    pub name: String,
    pub defined_on: Option<(String, bool)>,
    pub method_type: Option<String>,
}

/// A call as `MethodCall` tells it.
pub struct CallAt {
    pub kind: CallKind,
    pub special: bool,
    pub method_name: String,
    pub return_type: String,
    /// `actual_method_type`, and the type it returns.
    pub method_type: Option<(String, String)>,
    /// The type the cursor's facts give the call, where the declared one
    /// does not say it.
    pub narrowed: Option<String>,
    pub decls: Vec<CallDecl>,
    pub owners: Vec<Owner>,
}

/// A class, module or interface a receiver is of, and whether the receiver
/// is its singleton.
pub type Owner = (String, bool);

/// What a method lookup starts from.
pub enum Receiver {
    SelfType,
    Node { key: NodeKey, unwrap_optional: bool },
}

/// The overloads a receiver has for a method.
#[derive(Default)]
pub struct Overloads {
    pub overloads: Vec<OverloadAt>,
    pub owners: Vec<Owner>,
}

/// An overload a shape has for a method, as RBS writes its type.
pub struct OverloadAt {
    pub method_type: String,
    pub decls: Vec<CallDecl>,
}

/// The methods of a receiver.
pub struct Methods {
    /// Whether the receiver is of one class, module or interface.
    pub named: bool,
    pub methods: Vec<(String, Vec<OverloadAt>)>,
    pub owners: Vec<Owner>,
}

impl Checked {
    fn node(&self, (kind, range): &NodeKey) -> Option<&Tree> {
        fn find<'t>(
            node: &'t Tree,
            kind: &str,
            range: [usize; 4],
            lines: &CharLines,
        ) -> Option<&'t Tree> {
            if node.kind == kind && lines.range(node) == Some(range) {
                return Some(node);
            }
            node.children.iter().find_map(|child| match child {
                Child::Node(child) => find(child, kind, range, lines),
                _ => None,
            })
        }
        let lines = CharLines::new(&self.code);
        find(self._parsed.node.as_ref()?, kind, *range, &lines)
    }

    fn call(&self, key: &NodeKey) -> Option<&CallRecord> {
        self.typing.call_of(self.node(key)?)
    }

    fn type_of(&self, key: &NodeKey) -> Option<TypeId> {
        self.typing.type_of(self.node(key)?)
    }

    /// The constant the node names or defines.
    pub fn constant_at(&self, key: &NodeKey) -> Option<String> {
        let name = self.typing.constant_name(self.node(key)?)?;
        Some(name.to_string())
    }
}

impl Session {
    /// `check` of what the code around `cursor`, a line from 1 and a column
    /// in characters, needs.
    pub fn check_at<F: Folder + 'static>(
        &mut self,
        code: &[u8],
        path: &str,
        registry: &LiteralMethodRegistry,
        folder: &RefCell<F>,
        cursor: (usize, usize),
    ) -> Result<Checked, CheckError> {
        let entry = self.module_self_types_of(path);
        let code = match &entry {
            Some(entry) => crate::module_self_types::inject(code, path, entry),
            None => code.to_vec(),
        };
        self.check_code(code, path, entry, registry, folder, Some(cursor))
    }

    pub fn scope_at(&mut self, checked: &Checked) -> Option<Scope> {
        let ctx = checked.typing.cursor_context()?;
        let names = |context: &[Option<Name>]| {
            context
                .iter()
                .map(|name| name.as_ref().map(|name| name.to_string()))
                .collect()
        };
        Some(self.with_steep(|steep| {
            Scope {
                locals: ctx
                    .env
                    .locals
                    .iter()
                    .map(|(name, (ty, _))| (name.clone(), text(steep, *ty)))
                    .collect(),
                ivars: ctx
                    .env
                    .ivars
                    .iter()
                    .map(|(name, ty)| (name.clone(), text(steep, *ty)))
                    .collect(),
                nesting: names(ctx.nesting.as_deref().unwrap_or_default()),
                constant_context: names(&ctx.constant_context),
                type_params: ctx
                    .type_variables
                    .iter()
                    .map(|&(name, _)| steep.types.text(name).to_string())
                    .collect(),
                method: ctx.method.as_ref().map(|method| MethodScope {
                    name: method.name.clone(),
                    defined_on: method
                        .defined_on
                        .as_ref()
                        .map(|(name, singleton)| (name.to_string(), *singleton)),
                    method_type: method.method_type.map(|ty| method_text(steep, ty)),
                }),
            }
        }))
    }

    pub fn type_at(&mut self, checked: &Checked, key: &NodeKey) -> Option<String> {
        let ty = checked.type_of(key)?;
        Some(self.with_steep(|steep| text(steep, ty)))
    }

    /// `GotoService#each_type_name`: the types the node's type names.
    pub fn type_names_at(&mut self, checked: &Checked, key: &NodeKey) -> Option<Vec<String>> {
        let ty = checked.type_of(key)?;
        Some(self.with_builder(|builder| {
            let mut names = Vec::new();
            type_names(builder, ty, &mut names);
            names
        }))
    }

    pub fn call_at(&mut self, checked: &Checked, key: &NodeKey) -> Option<CallAt> {
        let node = checked.node(key)?;
        let call = checked.typing.call_of(node)?;
        let in_env = checked
            .typing
            .cursor_context()
            .and_then(|ctx| ctx.env.node(node));
        let self_type = checked.typing.cursor_context().map(|ctx| ctx.self_type);
        Some(self.with_builder(|builder| {
            let owners = owners(builder, call.receiver_type, self_type);
            let steep = &mut builder.factory.steep;
            let declared = call
                .actual_method_type
                .filter(|_| call.kind == CallKind::Typed)
                .map(|ty| steep.read_method_type(ty).function.return_type);
            let narrowed = in_env
                .into_iter()
                .chain(declared.map(|_| call.return_type))
                .find(|&ty| declared.is_none_or(|declared| !steep.same(ty, declared)));
            CallAt {
                kind: call.kind,
                special: call.special,
                method_name: call.method_name.clone(),
                return_type: text(steep, call.return_type),
                method_type: call
                    .actual_method_type
                    .zip(declared)
                    .map(|(ty, returned)| (method_text(steep, ty), text(steep, returned))),
                narrowed: narrowed.map(|ty| text(steep, ty)),
                decls: call_decls(call),
                owners,
            }
        }))
    }

    /// The overloads the receiver of the call at `key` has for the method it
    /// names, its private ones left out with `public`.
    pub fn call_overloads(
        &mut self,
        checked: &Checked,
        key: &NodeKey,
        public: bool,
    ) -> Res<Overloads> {
        let (Some(call), Some(ctx)) = (checked.call(key), checked.typing.cursor_context()) else {
            return Ok(Overloads::default());
        };
        let config = Config {
            class_type: None,
            instance_type: None,
            ..config_of(ctx)
        };
        self.with_builder(|builder| {
            let Some(shape) = builder.shape(call.receiver_type, &config)? else {
                return Ok(Overloads::default());
            };
            let shape = if public { shape.public_shape() } else { shape };
            let entry = builder.entry(&shape.methods, &call.method_name)?;
            Ok(Overloads {
                overloads: entry.map_or(Vec::new(), |entry| {
                    written(builder, &entry.overloads, &call.method_name)
                }),
                owners: owners(builder, call.receiver_type, Some(ctx.self_type)),
            })
        })
    }

    /// The methods of `receiver` that start with `prefix`, or `None` where
    /// it has no shape.
    pub fn methods_at(
        &mut self,
        checked: &Checked,
        receiver: &Receiver,
        prefix: &str,
        private: bool,
    ) -> Res<Option<Methods>> {
        let Some(ctx) = checked.typing.cursor_context() else {
            return Ok(None);
        };
        let (found, unwrap_optional) = match receiver {
            Receiver::SelfType => (Some(ctx.self_type), false),
            Receiver::Node {
                key,
                unwrap_optional,
            } => (checked.type_of(key), *unwrap_optional),
        };
        let Some(ty) = found else { return Ok(None) };
        let mut config = config_of(ctx);
        if config.class_type.is_none() || config.instance_type.is_none() {
            config.class_type = None;
            config.instance_type = None;
        }
        self.with_builder(|builder| {
            let steep = &mut builder.factory.steep;
            let ty = if steep.kind(ty) == steep.k.self_type {
                ctx.self_type
            } else if unwrap_optional {
                without_nil(steep, ty)
            } else {
                ty
            };
            let kind = steep.kind(ty);
            let k = &steep.k;
            let named = [k.name_instance, k.interface, k.singleton].contains(&kind);
            let Some(shape) = builder.shape(ty, &config)? else {
                return Ok(None);
            };
            let shape = if private { shape } else { shape.public_shape() };
            let mut methods = Vec::new();
            for name in shape.methods.names() {
                if !name.starts_with(prefix) {
                    continue;
                }
                if let Some(entry) = builder.entry(&shape.methods, name)? {
                    methods.push((name.to_string(), written(builder, &entry.overloads, name)));
                }
            }
            Ok(Some(Methods {
                named,
                methods,
                owners: owners(builder, ty, Some(ctx.self_type)),
            }))
        })
    }

    fn with_builder<R>(&mut self, read: impl FnOnce(&mut Builder<'_>) -> R) -> R {
        self.cell
            .with_dependent_mut(|_, checker| read(&mut checker.builder))
    }

    fn with_steep<R>(&mut self, read: impl FnOnce(&mut Steep) -> R) -> R {
        self.with_builder(|builder| read(&mut builder.factory.steep))
    }
}

fn config_of(ctx: &Context) -> Config {
    Config {
        self_type: Some(ctx.self_type),
        class_type: ctx.module_type,
        instance_type: ctx.instance_type,
        variable_bounds: ctx.upper_bounds().collect(),
    }
}

fn written(builder: &mut Builder<'_>, overloads: &[Overload], name: &str) -> Vec<OverloadAt> {
    let steep = &mut builder.factory.steep;
    overloads
        .iter()
        .map(|overload| {
            let ty = logic_as_bool(steep, overload.method_type);
            let ty = crate::specializations_runner::rbs_writable(steep, ty);
            let method_type = steep.read_method_type(ty);
            OverloadAt {
                method_type: crate::type_text::rbs_method_type(steep, &method_type),
                decls: decls(
                    &crate::send::decl_names(overload, name),
                    &crate::send::decl_locations(overload),
                ),
            }
        })
        .collect()
}

/// The types whose definitions a method of `ty` comes from.
fn owners(builder: &mut Builder<'_>, ty: TypeId, self_type: Option<TypeId>) -> Vec<Owner> {
    fn walk(
        builder: &mut Builder<'_>,
        ty: TypeId,
        self_type: Option<TypeId>,
        out: &mut Vec<Owner>,
    ) {
        let steep = &builder.factory.steep;
        let k = steep.k;
        let kind = steep.kind(ty);
        let class = [
            (k.nil, "::NilClass"),
            (k.tuple, "::Array"),
            (k.record, "::Hash"),
            (k.proc, "::Proc"),
            (k.closed_proc, "::Proc"),
        ];
        if [k.name_instance, k.interface, k.singleton].contains(&kind) {
            let name = steep.types.text(steep.atom(ty)).to_string();
            out.push((name, kind == k.singleton));
        } else if [k.union, k.intersection].contains(&kind) {
            for member in steep.kids(ty).to_vec() {
                walk(builder, member, self_type, out);
            }
        } else if kind == k.self_type {
            if let Some(self_type) = self_type {
                walk(builder, self_type, None, out);
            }
        } else if kind == k.object_state {
            let back = steep.kids(ty)[0];
            walk(builder, back, self_type, out);
        } else if kind == k.literal {
            let back = builder.literal_back_type(ty);
            walk(builder, back, self_type, out);
        } else if kind == k.alias {
            if let Ok(expanded) = builder.factory.expand_alias(ty) {
                if expanded != ty {
                    walk(builder, expanded, self_type, out);
                }
            }
        } else if let Some((_, name)) = class.iter().find(|(of, _)| *of == kind) {
            out.push((name.to_string(), false));
        } else if let Some(back) =
            crate::types::not_in_rbs_back_type(&mut builder.factory.steep, ty)
        {
            walk(builder, back, self_type, out);
        }
    }
    let mut out = Vec::new();
    walk(builder, ty, self_type, &mut out);
    out
}

/// `Factory#type_1` of a `Logic::*` type, wherever it is in `ty`.
fn logic_as_bool(steep: &mut Steep, ty: TypeId) -> TypeId {
    if steep.is_logic(ty) {
        return steep.base(steep.k.boolean);
    }
    crate::specializations_runner::map_children(steep, ty, logic_as_bool)
}

/// `CompletionProvider::Ruby#unwrap_optional`.
fn without_nil(steep: &mut Steep, ty: TypeId) -> TypeId {
    if steep.kind(ty) != steep.k.union {
        return ty;
    }
    let nil = steep.k.nil;
    let members: Vec<TypeId> = steep
        .kids(ty)
        .iter()
        .copied()
        .filter(|&member| steep.kind(member) != nil)
        .collect();
    steep.union(&members)
}

fn text(steep: &Steep, ty: TypeId) -> String {
    crate::type_text::to_s(steep, ty)
}

fn method_text(steep: &mut Steep, ty: TypeId) -> String {
    let method_type = steep.read_method_type(ty);
    crate::type_text::method_type(steep, &method_type)
}

fn type_names(builder: &mut Builder<'_>, ty: TypeId, out: &mut Vec<String>) {
    let steep = &builder.factory.steep;
    let kind = steep.kind(ty);
    let k = &steep.k;
    if [k.name_instance, k.alias, k.singleton, k.interface].contains(&kind) {
        out.push(steep.types.text(steep.atom(ty)).to_string());
    } else if kind == k.literal {
        let back = builder.literal_back_type(ty);
        return type_names(builder, back, out);
    } else if kind == k.nil {
        out.push("::NilClass".to_string());
    } else if kind == k.boolean {
        out.extend(["::TrueClass", "::FalseClass"].map(str::to_string));
    }
    for kid in children(&builder.factory.steep, ty) {
        type_names(builder, kid, out);
    }
}

/// `each_child`: of the self a proc is bound to only its own children count,
/// and of a block's none.
fn children(steep: &Steep, ty: TypeId) -> Vec<TypeId> {
    let mut kids = steep.kids(ty).to_vec();
    let kind = steep.kind(ty);
    let bound = steep.types.text(steep.atom(ty)).ends_with('1');
    if kind == steep.k.block && bound {
        kids.pop();
    } else if kind == steep.k.proc && bound {
        let self_type = kids.pop().expect("a self type");
        kids.extend(steep.kids(self_type));
    }
    kids
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_session::TestSession;

    const SHOP_RBS: &str = "class Shop\n  @name: String?\n  def name: () -> String?\n  def label: (Integer | String x, ?loud: bool) -> String\n  def self.open: () -> Shop\n  def names: () -> Array[String]\n  private\n  def secret: () -> nil\nend\n";

    const SHOP: &str = "class Shop\n  def name = @name\n  def label(x, loud: false)\n    if x\n      y = 1\n      x\n    end\n    z = \"é\"; name\n    name.size\n  end\n  def self.open\n    new\n  end\n  def names\n    [name].map do |n|\n      n\n      \n    end\n  end\nend\n";

    fn at(line: usize, column: usize) -> (TestSession, Checked) {
        let mut test = TestSession::new(SHOP_RBS, &[("shop.rb", SHOP)]);
        let checked = test.check_at("shop.rb", SHOP, (line, column));
        (test, checked)
    }

    fn scope(line: usize, column: usize) -> Scope {
        let (mut test, checked) = at(line, column);
        test.session.scope_at(&checked).unwrap()
    }

    fn locals(line: usize, column: usize) -> Vec<String> {
        let locals = scope(line, column).locals;
        locals
            .into_iter()
            .map(|(name, ty)| format!("{name}: {ty}"))
            .collect()
    }

    fn key(kind: &str, range: [usize; 4]) -> NodeKey {
        (kind.to_string(), range)
    }

    #[test]
    fn a_source_with_no_code_has_the_scope_of_the_top_level() {
        for code in ["", "# @\n"] {
            let mut test = TestSession::new(SHOP_RBS, &[("empty.rb", code)]);
            let checked = test.check_at("empty.rb", code, (1, 0));
            let scope = test.session.scope_at(&checked).unwrap();
            assert!(scope.locals.is_empty() && scope.nesting.is_empty());
        }
    }

    #[test]
    fn a_scope_holds_what_is_known_at_the_cursor() {
        assert_eq!(locals(4, 7), ["loud: bool", "x: (::Integer | ::String)"]);
        assert_eq!(
            locals(6, 7),
            ["loud: bool", "x: (::Integer | ::String)", "y: ::Integer"]
        );
        assert!(locals(8, 14).contains(&"z: ::String".to_string()));
        assert_eq!(locals(17, 6), ["n: (::String | nil)"]);
        assert_eq!(locals(20, 3), [""; 0]);
    }

    #[test]
    fn a_scope_names_the_method_and_where_it_is() {
        let label = scope(9, 5);
        assert_eq!(label.nesting, [Some("::Shop".to_string())]);
        let method = label.method.unwrap();
        assert_eq!(method.name, "label");
        assert_eq!(method.defined_on, Some(("::Shop".to_string(), false)));
        assert_eq!(
            method.method_type.unwrap(),
            "((::Integer | ::String), ?loud: bool) -> ::String"
        );
        let open = scope(12, 5).method.unwrap();
        assert_eq!(open.defined_on, Some(("::Shop".to_string(), true)));
        assert!(scope(20, 3).method.is_none());
    }

    #[test]
    fn only_the_method_around_the_cursor_is_checked() {
        let (mut test, checked) = at(12, 5);
        let name = key("send", [9, 4, 9, 8]);
        assert_eq!(test.session.type_at(&checked, &name), None);
        let new = key("send", [12, 4, 12, 7]);
        assert_eq!(test.session.type_at(&checked, &new).unwrap(), "::Shop");
    }

    #[test]
    fn a_node_is_asked_for_by_its_characters() {
        let (mut test, checked) = at(8, 14);
        let name = key("send", [8, 13, 8, 17]);
        assert_eq!(
            test.session.type_at(&checked, &name).unwrap(),
            "(::String | nil)"
        );
        assert_eq!(
            test.session.type_names_at(&checked, &name).unwrap(),
            ["::String", "::NilClass"]
        );
        let call = test.session.call_at(&checked, &name).unwrap();
        assert_eq!(call.kind, CallKind::Typed);
        assert_eq!(call.decls[0].name, "::Shop#name");
        assert_eq!(
            call.method_type.unwrap(),
            (
                "() -> (::String | nil)".to_string(),
                "(::String | nil)".to_string()
            )
        );
    }

    #[test]
    fn a_constant_is_named_where_it_is_read_and_where_it_is_defined() {
        let code = "class Shop\nend\nclass Mall < Shop\nend\nShop\n";
        let rbs = format!("{SHOP_RBS}class Mall < Shop\nend\n");
        let mut test = TestSession::new(&rbs, &[("mall.rb", code)]);
        let checked = test.check_at("mall.rb", code, (5, 1));
        for (range, name) in [
            ([1, 6, 1, 10], "::Shop"),
            ([3, 6, 3, 10], "::Mall"),
            ([3, 13, 3, 17], "::Shop"),
            ([5, 0, 5, 4], "::Shop"),
        ] {
            assert_eq!(checked.constant_at(&key("const", range)).unwrap(), name);
        }
    }

    #[test]
    fn a_constant_a_case_tests_is_named() {
        let code = "case 1\nwhen Integer then 2\nend\n";
        let mut test = TestSession::new("", &[("case.rb", code)]);
        let checked = test.check_at("case.rb", code, (1, 0));
        assert_eq!(
            checked.constant_at(&key("const", [2, 5, 2, 12])).as_deref(),
            Some("::Integer")
        );
    }

    #[test]
    fn overloads_and_methods_are_written_as_rbs() {
        let (mut test, checked) = at(9, 13);
        let size = key("send", [9, 4, 9, 13]);
        let overloads = test.session.call_overloads(&checked, &size, false);
        assert!(overloads.unwrap().overloads.is_empty());
        let mut names = |receiver: Receiver, private| {
            let found = test.session.methods_at(&checked, &receiver, "s", private);
            let found = found.unwrap().unwrap();
            let names = found.methods.into_iter().map(|(name, _)| name);
            (found.named, names.collect::<Vec<_>>())
        };
        assert_eq!(names(Receiver::SelfType, true).1, ["secret"]);
        assert!(names(Receiver::SelfType, false).1.is_empty());
        let name = |unwrap_optional| Receiver::Node {
            key: key("send", [9, 4, 9, 8]),
            unwrap_optional,
        };
        assert_eq!(names(name(true), false), (true, vec!["size".to_string()]));
        assert_eq!(names(name(false), false), (false, Vec::new()));
    }
}

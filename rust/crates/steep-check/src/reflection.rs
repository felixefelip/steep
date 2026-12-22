//! The fork's reflection intrinsics (`ReflectionIntrinsics`): a call that
//! asks a class about itself (`Module#name`, `Kernel#respond_to?`) answered
//! from the declarations, as a literal.

use steep_types::collections::HashMap;

use steep_rbs::definition::Name;
use steep_syntax::Tree;
use steep_types::TypeId;

use crate::factory::Factory;
use crate::literal_method_registry::LiteralMethodRegistry;

pub(crate) const MAX_DESCENDANTS: usize = 128;

/// `DescendantIndex`: each class's direct subclasses, from the superclass
/// every declaration of it names (`Object` where one names none).
pub struct DescendantIndex {
    children: HashMap<Name, Vec<Name>>,
    /// Each class's direct subclasses by the superclass its primary
    /// declaration names, none where it names none (`Overrides`).
    primary_children: HashMap<Name, Vec<Name>>,
}

impl DescendantIndex {
    pub fn new(factory: &Factory) -> DescendantIndex {
        let mut children: HashMap<Name, Vec<Name>> = HashMap::default();
        let mut primary_children: HashMap<Name, Vec<Name>> = HashMap::default();
        let object: Name = "::Object".into();
        for (name, supers) in factory.builder.env().class_supers() {
            if let Some(parent) = supers.iter().flatten().next() {
                primary_children
                    .entry(parent.clone())
                    .or_default()
                    .push(name.clone());
            }
            for parent in supers {
                let parent = parent.unwrap_or_else(|| object.clone());
                if parent == name {
                    continue;
                }
                let list = children.entry(parent).or_default();
                if !list.contains(&name) {
                    list.push(name.clone());
                }
            }
        }
        DescendantIndex {
            children,
            primary_children,
        }
    }

    /// `Overrides#subclasses`: every class below `name` by the superclass
    /// its primary declaration names, breadth first.
    pub(crate) fn primary_subclasses(&self, name: &str) -> Vec<Name> {
        let mut found: Vec<Name> = Vec::new();
        let mut queue: std::collections::VecDeque<Name> = self
            .primary_children
            .get(name)
            .cloned()
            .unwrap_or_default()
            .into();
        while let Some(child) = queue.pop_front() {
            if found.contains(&child) {
                continue;
            }
            found.push(child.clone());
            queue.extend(
                self.primary_children
                    .get(&child)
                    .cloned()
                    .unwrap_or_default(),
            );
        }
        found
    }

    /// `descendants(name, limit:)`: breadth first, `None` past the limit.
    pub(crate) fn descendants(&self, name: &str, limit: usize) -> Option<Vec<Name>> {
        let mut found: Vec<Name> = Vec::new();
        let mut queue: std::collections::VecDeque<Name> =
            self.children.get(name).cloned().unwrap_or_default().into();
        while let Some(child) = queue.pop_front() {
            if found.contains(&child) {
                continue;
            }
            found.push(child.clone());
            if found.len() > limit {
                return None;
            }
            queue.extend(self.children.get(&child).cloned().unwrap_or_default());
        }
        Some(found)
    }
}

fn literal(factory: &mut Factory, atom: &str) -> TypeId {
    let k = factory.steep.k.literal;
    factory.steep.intern(k, atom, &[])
}

/// The method a reflection's key names.
fn method_name_of(key: &str) -> &str {
    key.rsplit(['#', '.']).next().unwrap_or(key)
}

/// `dispatch_chain`: `method_name` keyed against every ancestor of the
/// receiver, in the order Ruby searches them.
fn dispatch_chain(
    factory: &mut Factory,
    receiver: TypeId,
    method_name: &str,
) -> Option<Vec<String>> {
    let k = factory.steep.k;
    let kind = factory.steep.kind(receiver);
    let (name, singleton) = if kind == k.singleton {
        let name = factory
            .steep
            .types
            .text(factory.steep.atom(receiver))
            .to_string();
        (name, true)
    } else if kind == k.meta_class || kind == k.method_object {
        let unbound = factory
            .steep
            .types
            .text(factory.steep.atom(receiver))
            .starts_with('1');
        let back = if kind == k.meta_class {
            "::Class"
        } else if unbound {
            "::UnboundMethod"
        } else {
            "::Method"
        };
        (back.to_string(), false)
    } else {
        (instance_class_name(factory, receiver)?, false)
    };
    let chain = factory.builder.ancestor_chain(&name, singleton)?;
    Some(
        chain
            .iter()
            .map(|(ancestor, singleton)| {
                let separator = if *singleton { "." } else { "#" };
                format!(
                    "::{}{separator}{method_name}",
                    ancestor.trim_start_matches("::")
                )
            })
            .collect(),
    )
}

/// `overridden_before?`: whether the project redefines the method on
/// `chain` before Ruby reaches `key`, the core declaration. A chain that
/// never reaches it is one whose implementation is not the core's.
fn overridden_before(chain: &[String], key: &str, registry: &LiteralMethodRegistry) -> bool {
    match chain.iter().position(|candidate| candidate == key) {
        Some(index) => chain[..index]
            .iter()
            .any(|candidate| registry.blocked(candidate)),
        None => true,
    }
}

/// `shadowed?`: whether the project redefines the reflection `key`
/// somewhere Ruby reaches before the class the core declares it on.
fn shadowed(
    factory: &mut Factory,
    registry: &LiteralMethodRegistry,
    receiver: TypeId,
    key: &str,
) -> bool {
    if registry.is_empty() {
        return false;
    }
    let method_name = method_name_of(key);
    if registry.name_blocked(method_name) {
        return true;
    }
    if factory.steep.kind(receiver) == factory.steep.k.union {
        let members = factory.steep.kids(receiver).to_vec();
        return members
            .into_iter()
            .any(|member| shadowed(factory, registry, member, key));
    }
    match dispatch_chain(factory, receiver, method_name) {
        Some(chain) => overridden_before(&chain, key, registry),
        None => true,
    }
}

/// `ReflectionIntrinsics::TO_STR`.
const TO_STR: &[&str] = &["::BasicObject#to_str"];

/// `ReflectionIntrinsics::Entry`'s hooks: what the reflection runs on its
/// receiver, what it converts a class it is handed by, and whether it
/// calls back into the project.
struct Hooks {
    runs: &'static [&'static str],
    converts: &'static [&'static str],
    calls_back: bool,
}

fn hooks(key: &str) -> Option<Hooks> {
    let (runs, converts, calls_back): (&[&str], &[&str], bool) = match key {
        "::Class#allocate"
        | "::Module#equal?"
        | "::Kernel#singleton_class"
        | "::Module#singleton_class?"
        | "::Method#parameters"
        | "::UnboundMethod#parameters"
        | "::Module#name"
        | "::Module#to_s" => (&[], &[], false),
        "::Class.new" => (&[], &[], true),
        "::Module#instance_method"
        | "::Module#public_instance_method"
        | "::Kernel#method"
        | "::Module#private_constant" => (&[], TO_STR, false),
        "::Module#const_set" => (&["::Module#const_added"], TO_STR, false),
        "::Module#const_get" => (&["::Module#const_missing"], TO_STR, false),
        "::Kernel#respond_to?" => (&["::Kernel#respond_to_missing?"], TO_STR, false),
        _ => return None,
    };
    Some(Hooks {
        runs,
        converts,
        calls_back,
    })
}

/// `ReflectionIntrinsics.reaches_no_ivar?`: the reflection `key` runs the
/// core's method on `receiver` and none of the hooks it runs there is the
/// project's, nor, for `handed`, a class it was passed, any of the methods
/// it converts that by.
pub fn reaches_no_ivar(
    factory: &mut Factory,
    registry: &LiteralMethodRegistry,
    key: &str,
    receiver: TypeId,
    handed: Option<TypeId>,
) -> bool {
    let Some(hooks) = hooks(key) else {
        return false;
    };
    if hooks.calls_back || !open(factory, registry, key, receiver) {
        return false;
    }
    if let Some(handed) = handed {
        if hooks
            .converts
            .iter()
            .any(|hook| hooked(factory, registry, handed, hook))
        {
            return false;
        }
    }
    !hooks
        .runs
        .iter()
        .any(|hook| hooked(factory, registry, receiver, hook))
}

/// `hooked?`: whether the project writes `hook`, a core method's key,
/// where Ruby finds it on `receiver`.
fn hooked(
    factory: &mut Factory,
    registry: &LiteralMethodRegistry,
    receiver: TypeId,
    hook: &str,
) -> bool {
    let name = hook.rsplit('#').next().unwrap_or(hook);
    if registry.name_blocked(name) {
        return true;
    }
    if factory.steep.kind(receiver) == factory.steep.k.union {
        let members = factory.steep.kids(receiver).to_vec();
        return members
            .into_iter()
            .any(|member| hooked(factory, registry, member, hook));
    }
    match dispatch_chain(factory, receiver, name) {
        Some(chain) => overridden_before(&chain, hook, registry),
        None => true,
    }
}

/// Whether `ReflectionIntrinsics.fold` runs the entry `key` on `receiver`:
/// the project replaced neither the method nor anything Ruby finds first.
pub fn open(
    factory: &mut Factory,
    registry: &LiteralMethodRegistry,
    key: &str,
    receiver: TypeId,
) -> bool {
    !registry.blocked(key) && !shadowed(factory, registry, receiver, key)
}

/// `ReflectionIntrinsics.fold` for the keys ported so far, on a receiver
/// `open` lets it run on.
pub fn fold(
    factory: &mut Factory,
    index: &DescendantIndex,
    registry: &LiteralMethodRegistry,
    key: &str,
    receiver: TypeId,
    arguments: &[TypeId],
) -> Option<TypeId> {
    match key {
        "::Module#name" | "::Module#to_s" => {
            if !arguments.is_empty() || factory.steep.kind(receiver) != factory.steep.k.singleton {
                return None;
            }
            let name = factory
                .steep
                .types
                .text(factory.steep.atom(receiver))
                .trim_start_matches("::")
                .to_string();
            Some(literal(
                factory,
                &format!("s:{}", crate::literal::escape(name.as_bytes())),
            ))
        }
        "::Kernel#respond_to?" => responds_to(factory, index, registry, receiver, arguments),
        "::Class#allocate" => {
            let steep = &factory.steep;
            if !arguments.is_empty() || steep.kind(receiver) != steep.k.singleton {
                return None;
            }
            let name = steep.types.text(steep.atom(receiver)).to_string();
            Some(factory.instance_type(&name))
        }
        "::Module#equal?" => {
            let steep = &factory.steep;
            let [other] = arguments else { return None };
            let singleton = |t: TypeId| steep.kind(t) == steep.k.singleton;
            if !singleton(receiver) || !singleton(*other) {
                return None;
            }
            let same = steep.atom(receiver) == steep.atom(*other);
            Some(literal(factory, &format!("b:{same}")))
        }
        "::Module#singleton_class?" => {
            let steep = &factory.steep;
            let kind = steep.kind(receiver);
            if !arguments.is_empty() {
                None
            } else if kind == steep.k.singleton {
                Some(literal(factory, "b:false"))
            } else if kind == steep.k.meta_class {
                Some(literal(factory, "b:true"))
            } else {
                None
            }
        }
        "::Kernel#singleton_class" => {
            let steep = &factory.steep;
            if !arguments.is_empty() || steep.kind(receiver) != steep.k.singleton {
                return None;
            }
            let name = steep.types.text(steep.atom(receiver)).to_string();
            let k = factory.steep.k.meta_class;
            Some(factory.steep.intern(k, &name, &[]))
        }
        "::Module#instance_method" => {
            unbound_method_object(factory, index, receiver, arguments, false)
        }
        "::Module#public_instance_method" => {
            unbound_method_object(factory, index, receiver, arguments, true)
        }
        "::Kernel#method" => bound_method_object(factory, receiver, arguments),
        "::Method#parameters" | "::UnboundMethod#parameters" => {
            parameters(factory, index, receiver, arguments)
        }
        "::Class.new" => subclass(factory, arguments),
        "::Module#const_set" => each_member(factory, receiver, |factory, member| {
            const_set(factory, member, arguments)
        }),
        _ => None,
    }
}

/// `each_member`: the union of what `fold` answers for each member of a
/// union receiver, or `None` where one declines.
fn each_member(
    factory: &mut Factory,
    receiver: TypeId,
    mut fold: impl FnMut(&mut Factory, TypeId) -> Option<TypeId>,
) -> Option<TypeId> {
    let members = if factory.steep.kind(receiver) == factory.steep.k.union {
        factory.steep.kids(receiver).to_vec()
    } else {
        vec![receiver]
    };
    let answers = members
        .into_iter()
        .map(|member| fold(factory, member))
        .collect::<Option<Vec<_>>>()?;
    Some(factory.steep.union(&answers))
}

/// A constant name Ruby accepts: `\A[A-Z]\w*\z`.
pub(crate) fn constant_name(name: &str) -> bool {
    let mut chars = name.chars();
    chars.next().is_some_and(|c| c.is_ascii_uppercase())
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// A `Symbol` or `String` literal's text.
fn symbol_or_string(factory: &Factory, ty: TypeId) -> Option<(char, String)> {
    let steep = &factory.steep;
    if steep.kind(ty) != steep.k.literal {
        return None;
    }
    let (tag, rest) = steep.types.text(steep.atom(ty)).split_once(':')?;
    let tag = match tag {
        "y" => 'y',
        "s" => 's',
        _ => return None,
    };
    Some((
        tag,
        String::from_utf8_lossy(&crate::literal::unescape(rest)).into_owned(),
    ))
}

/// `CONST_SET` on one member: the class a constant of that name declares,
/// where the value is the kind of module it declares.
fn const_set(factory: &mut Factory, member: TypeId, arguments: &[TypeId]) -> Option<TypeId> {
    let [name, value] = arguments else {
        return None;
    };
    let steep = &factory.steep;
    if steep.kind(member) != steep.k.singleton {
        return None;
    }
    let (_, name) = symbol_or_string(factory, *name)?;
    if !constant_name(&name) {
        return None;
    }
    let constant = format!("{}::{name}", steep.types.text(steep.atom(member)));
    let value = &crate::types::state_in(steep, *value).map_or(*value, |state| steep.kids(state)[0]);
    let env = factory.builder.env();
    if steep.kind(*value) == steep.k.anonymous_class {
        let superclass = steep.types.text(steep.atom(*value));
        return (env.superclass_of(&constant).as_deref() == Some(superclass)).then(|| {
            let k = factory.steep.k.singleton;
            factory.steep.intern(k, &constant, &[])
        });
    }
    if steep.kind(*value) != steep.k.name_instance {
        return None;
    }
    let declared = match steep.types.text(steep.atom(*value)) {
        "::Module" => env.alias_target(&constant).is_none() && env.is_module(&constant),
        "::Class" => env.is_class(&constant),
        _ => false,
    };
    declared.then(|| {
        let k = factory.steep.k.singleton;
        factory.steep.intern(k, &constant, &[])
    })
}

/// `self_and_descendants`: the class a body is written in, or any subclass
/// of it.
pub fn self_and_descendants(
    factory: &mut Factory,
    index: &DescendantIndex,
    self_type: TypeId,
) -> Option<TypeId> {
    let classes = respondents(factory, index, self_type)?;
    if !classes.iter().all(|(_, singleton)| *singleton) {
        return None;
    }
    let k = factory.steep.k.singleton;
    let members: Vec<TypeId> = classes
        .iter()
        .map(|(name, _)| factory.steep.intern(k, name, &[]))
        .collect();
    Some(factory.steep.union(&members))
}

/// `literal_method_name`: one `Symbol` or `String` literal.
fn literal_method_name(factory: &Factory, arguments: &[TypeId]) -> Option<String> {
    let [argument] = arguments else { return None };
    let steep = &factory.steep;
    if steep.kind(*argument) != steep.k.literal {
        return None;
    }
    let atom = steep.types.text(steep.atom(*argument));
    let (tag, rest) = atom.split_once(':')?;
    matches!(tag, "s" | "y")
        .then(|| String::from_utf8_lossy(&crate::literal::unescape(rest)).into_owned())
}

/// `instance_class_name`: the class of the values a type holds, where it is
/// a class the environment declares.
fn instance_class_name(factory: &Factory, ty: TypeId) -> Option<String> {
    let steep = &factory.steep;
    let k = &steep.k;
    let kind = steep.kind(ty);
    let name = if kind == k.name_instance {
        steep.types.text(steep.atom(ty)).to_string()
    } else if kind == k.nil {
        "::NilClass".to_string()
    } else if kind == k.literal {
        let atom = steep.types.text(steep.atom(ty));
        match atom.split_once(':')?.0 {
            "b" if atom == "b:true" => "::TrueClass".to_string(),
            "b" => "::FalseClass".to_string(),
            "y" => "::Symbol".to_string(),
            "s" => "::String".to_string(),
            "i" => "::Integer".to_string(),
            _ => return None,
        }
    } else {
        return None;
    };
    factory.builder.env().is_class(&name).then_some(name)
}

/// `respondents`: each class, or singleton, a value of the type may be an
/// instance of.
fn respondents(
    factory: &mut Factory,
    index: &DescendantIndex,
    ty: TypeId,
) -> Option<Vec<(String, bool)>> {
    let k = factory.steep.k;
    let kind = factory.steep.kind(ty);
    if kind == k.union {
        let mut all: Vec<(String, bool)> = Vec::new();
        for member in factory.steep.kids(ty).to_vec() {
            for r in respondents(factory, index, member)? {
                if !all.contains(&r) {
                    all.push(r);
                }
            }
        }
        return Some(all);
    }
    if kind == k.boolean {
        let t = literal(factory, "b:true");
        let f = literal(factory, "b:false");
        let both = factory.steep.union(&[t, f]);
        return respondents(factory, index, both);
    }
    let (name, singleton) = if kind == k.singleton {
        (
            factory.steep.types.text(factory.steep.atom(ty)).to_string(),
            true,
        )
    } else {
        (instance_class_name(factory, ty)?, false)
    };
    let descendants = index.descendants(&name, MAX_DESCENDANTS)?;
    let mut out = vec![(name, singleton)];
    out.extend(descendants.iter().map(|d| (d.to_string(), singleton)));
    Some(out)
}

/// `responds?`: whether the class answers `respond_to?(method)` with
/// Kernel's own implementation, and what it answers.
fn responds(
    factory: &mut Factory,
    registry: &LiteralMethodRegistry,
    subject: &(String, bool),
    method_name: &str,
) -> Option<bool> {
    let (type_name, singleton) = subject;
    let name: Name = type_name.as_str().into();
    let builder = &mut factory.builder;
    let definition = if *singleton {
        builder.build_singleton(&name).ok()?
    } else {
        builder.build_instance(&name).ok()?
    };
    let ancestors = builder.ancestor_chain(type_name, *singleton)?;
    // `core?`: the method is Kernel's, and not redefined in Ruby anywhere
    // before it on the lookup chain.
    let core = |method: &str| {
        let declared = definition
            .method(method)
            .and_then(|m| m.defined_in())
            .is_some_and(|d| &**d == "::Kernel");
        if !declared || registry.name_blocked(method) {
            return false;
        }
        let chain: Vec<String> = ancestors
            .iter()
            .map(|(ancestor, singleton)| {
                let separator = if *singleton { "." } else { "#" };
                format!("::{}{separator}{method}", ancestor.trim_start_matches("::"))
            })
            .collect();
        !overridden_before(&chain, &format!("::Kernel#{method}"), registry)
    };
    if !core("respond_to?") {
        return None;
    }
    if definition
        .method(method_name)
        .is_some_and(|m| m.is_public())
    {
        return Some(true);
    }
    if core("respond_to_missing?") {
        return Some(false);
    }
    None
}

fn responds_to(
    factory: &mut Factory,
    index: &DescendantIndex,
    registry: &LiteralMethodRegistry,
    receiver: TypeId,
    arguments: &[TypeId],
) -> Option<TypeId> {
    let method_name = literal_method_name(factory, arguments)?;
    let subjects = respondents(factory, index, receiver)?;
    let mut answer = None;
    for subject in &subjects {
        let this = responds(factory, registry, subject, &method_name)?;
        match answer {
            None => answer = Some(this),
            Some(previous) if previous != this => return None,
            _ => {}
        }
    }
    let answer = answer?;
    Some(literal(factory, if answer { "b:true" } else { "b:false" }))
}

impl crate::construction::Construction<'_, '_> {
    /// `Constants.constant_named` on each member: `const_get` of a literal
    /// name, as `Receiver::Name` is typed, plus the toplevel for the first
    /// segment, a `"A::B"` or `"::A"` path and `inherit: false`.
    pub(crate) fn const_get(
        &mut self,
        receiver: TypeId,
        arguments: &[TypeId],
    ) -> steep_rbs::definition::Res<Option<TypeId>> {
        let steep = &self.builder.factory.steep;
        let members = if steep.kind(receiver) == steep.k.union {
            steep.kids(receiver).to_vec()
        } else {
            vec![receiver]
        };
        let mut answers = Vec::new();
        for member in members {
            match self.constant_named(member, arguments)? {
                Some(answer) => answers.push(answer),
                None => return Ok(None),
            }
        }
        Ok(Some(self.builder.factory.steep.union(&answers)))
    }

    fn constant_named(
        &mut self,
        receiver: TypeId,
        arguments: &[TypeId],
    ) -> steep_rbs::definition::Res<Option<TypeId>> {
        let steep = &self.builder.factory.steep;
        if steep.kind(receiver) != steep.k.singleton || !(1..=2).contains(&arguments.len()) {
            return Ok(None);
        }
        if steep.kind(arguments[0]) != steep.k.literal {
            return Ok(None);
        }
        let inherit = match arguments.get(1) {
            None => Some(true),
            Some(&flag) if steep.kind(flag) == steep.k.literal => {
                Some(steep.types.text(steep.atom(flag)) != "b:false")
            }
            Some(&flag) if steep.kind(flag) == steep.k.nil => Some(false),
            Some(_) => None,
        };
        let mut owner = steep.types.text(steep.atom(receiver)).to_string();
        let segments: Vec<String> = match symbol_or_string(&self.builder.factory, arguments[0]) {
            Some(('y', name)) => vec![name],
            Some((_, path)) => {
                if path.starts_with("::") {
                    owner = "::Object".to_string();
                }
                path.trim_start_matches("::")
                    .split("::")
                    .map(str::to_string)
                    .collect()
            }
            None => return Ok(None),
        };
        if !segments.iter().all(|s| constant_name(s)) {
            return Ok(None);
        }
        let mut found: Option<TypeId> = None;
        for (index, segment) in segments.iter().enumerate() {
            if let Some(ty) = found {
                let steep = &self.builder.factory.steep;
                if steep.kind(ty) != steep.k.singleton {
                    return Ok(None);
                }
                owner = steep.types.text(steep.atom(ty)).to_string();
            }
            let Some(constant) = self.child_constant(&owner, segment, inherit, index == 0)? else {
                return Ok(None);
            };
            found = Some(self.builder.factory.ty(constant.ty));
        }
        Ok(found)
    }

    /// `Constants.child_constant`: `inherit` is `None` for one no literal
    /// fixes.
    fn child_constant(
        &mut self,
        owner: &str,
        name: &str,
        inherit: Option<bool>,
        toplevel: bool,
    ) -> steep_rbs::definition::Res<Option<steep_rbs::constant_resolver::Constant>> {
        let owner = self
            .builder
            .factory
            .builder
            .env()
            .normalize_module_name(owner)
            .unwrap_or_else(|| owner.to_string());
        let own = self
            .resolver
            .borrow()
            .table_children(&owner)
            .and_then(|table| table.get(name).cloned().flatten());
        if own.is_some() || inherit != Some(true) {
            return Ok(own);
        }
        let rbs = &mut self.builder.factory.builder;
        let found = self
            .resolver
            .borrow_mut()
            .resolve_child(rbs, &owner, name)?;
        if found.is_some() || !toplevel || !self.reaches_toplevel(&owner) {
            return Ok(found);
        }
        if let Some(top) = self.resolver.borrow().toplevel(name).cloned() {
            return Ok(Some(top));
        }
        let rbs = &mut self.builder.factory.builder;
        self.resolver
            .borrow_mut()
            .resolve_child(rbs, "::Object", name)
    }

    fn reaches_toplevel(&mut self, owner: &str) -> bool {
        let rbs = &mut self.builder.factory.builder;
        if rbs.env().is_module(owner) && rbs.env().alias_target(owner).is_none() {
            return true;
        }
        rbs.instance_ancestor_names(owner)
            .is_some_and(|names| names.iter().any(|n| &**n == "::Object"))
    }
}

/// `AST::Types::MethodObject`'s fields.
#[derive(Clone)]
struct MethodObject {
    type_name: String,
    method_name: String,
    singleton: bool,
    unbound: bool,
}

impl MethodObject {
    fn read(factory: &Factory, ty: TypeId) -> Option<MethodObject> {
        let steep = &factory.steep;
        if steep.kind(ty) != steep.k.method_object {
            return None;
        }
        let atom = steep.types.text(steep.atom(ty));
        let mut parts = atom.splitn(3, '|');
        let flags = parts.next()?.as_bytes();
        let type_name = parts.next()?.to_string();
        let method_name =
            String::from_utf8_lossy(&crate::literal::unescape(parts.next()?)).into_owned();
        Some(MethodObject {
            type_name,
            method_name,
            unbound: flags.first() == Some(&b'1'),
            singleton: flags.get(1) == Some(&b'1'),
        })
    }

    fn write(&self, factory: &mut Factory) -> TypeId {
        let flag = |on: bool| if on { '1' } else { '0' };
        let atom = format!(
            "{}{}|{}|{}",
            flag(self.unbound),
            flag(self.singleton),
            self.type_name,
            crate::literal::escape(self.method_name.as_bytes())
        );
        let k = factory.steep.k.method_object;
        factory.steep.intern(k, &atom, &[])
    }

    /// `method_definition`: the method's declarations (each def's RBS method
    /// type) where the module has it, publicly where asked.
    fn definition(&self, factory: &mut Factory, public_only: bool) -> Option<Vec<TypeId>> {
        let name: Name = self.type_name.as_str().into();
        let builder = &mut factory.builder;
        let definition = if self.singleton {
            builder.build_singleton(&name).ok()?
        } else {
            builder.build_instance(&name).ok()?
        };
        let method = definition.method(&self.method_name)?;
        if public_only && !method.is_public() {
            return None;
        }
        Some(method.defs().iter().map(|def| def.ty()).collect())
    }

    /// `across_descendants`: the same object once per subclass.
    fn across_descendants(&self, index: &DescendantIndex) -> Option<Vec<MethodObject>> {
        let descendants = index.descendants(&self.type_name, MAX_DESCENDANTS)?;
        Some(
            descendants
                .iter()
                .map(|name| MethodObject {
                    type_name: name.to_string(),
                    ..self.clone()
                })
                .collect(),
        )
    }
}

/// `reflected_target`: a module named exactly, and whether the call reads
/// its singleton side.
fn reflected_target(factory: &Factory, receiver: TypeId) -> Option<(String, bool)> {
    let steep = &factory.steep;
    let kind = steep.kind(receiver);
    let name = steep.types.text(steep.atom(receiver)).to_string();
    if kind == steep.k.meta_class {
        Some((name, true))
    } else if kind == steep.k.singleton {
        Some((name, false))
    } else {
        None
    }
}

fn unbound_method_object(
    factory: &mut Factory,
    index: &DescendantIndex,
    receiver: TypeId,
    arguments: &[TypeId],
    public_only: bool,
) -> Option<TypeId> {
    let (type_name, singleton) = reflected_target(factory, receiver)?;
    let method_name = literal_method_name(factory, arguments)?;
    let object = MethodObject {
        type_name,
        method_name,
        singleton,
        unbound: true,
    };
    object.definition(factory, public_only)?;
    if public_only {
        for subject in object.across_descendants(index)? {
            subject.definition(factory, true)?;
        }
    }
    Some(object.write(factory))
}

/// `bound_method_object`: only on a class object.
fn bound_method_object(
    factory: &mut Factory,
    receiver: TypeId,
    arguments: &[TypeId],
) -> Option<TypeId> {
    let steep = &factory.steep;
    if steep.kind(receiver) != steep.k.singleton {
        return None;
    }
    let type_name = steep.types.text(steep.atom(receiver)).to_string();
    let method_name = literal_method_name(factory, arguments)?;
    let object = MethodObject {
        type_name,
        method_name,
        singleton: true,
        unbound: false,
    };
    object.definition(factory, false)?;
    Some(object.write(factory))
}

/// `Method#parameters`, read off the one method type the declaration
/// states, and the same in every subclass.
fn parameters(
    factory: &mut Factory,
    index: &DescendantIndex,
    receiver: TypeId,
    arguments: &[TypeId],
) -> Option<TypeId> {
    if !arguments.is_empty() {
        return None;
    }
    let object = MethodObject::read(factory, receiver)?;
    let entries = parameter_entries_of(factory, &object)?;
    for subject in object.across_descendants(index)? {
        if parameter_entries_of(factory, &subject)? != entries {
            return None;
        }
    }
    let k = factory.steep.k;
    let types: Vec<TypeId> = entries
        .iter()
        .map(|(kind, name)| {
            let kind = factory.steep.intern(k.literal, &format!("y:{kind}"), &[]);
            let name = factory.steep.intern(
                k.literal,
                &format!("y:{}", crate::literal::escape(name.as_bytes())),
                &[],
            );
            factory.steep.intern(k.tuple, "", &[kind, name])
        })
        .collect();
    Some(factory.steep.intern(k.tuple, "", &types))
}

/// `parameter_entries_of`: the `[kind, name]` pairs of a method declared
/// with exactly one method type that states its parameters.
fn parameter_entries_of(
    factory: &mut Factory,
    object: &MethodObject,
) -> Option<Vec<(&'static str, String)>> {
    let types = object.definition(factory, false)?;
    let [method_type] = types.as_slice() else {
        return None;
    };
    let (atom, kids) = factory.rbs_parts(*method_type);
    let (names, _) = atom.split_once('|')?;
    let param_count = names.split(',').filter(|name| !name.is_empty()).count();
    let function = *kids.get(param_count)?;
    let (shape, _) = factory.rbs_parts(function);
    let shape: Vec<&str> = shape.split('|').collect();
    if shape.len() < 8 {
        return None;
    }
    let count = |text: &str| text.parse::<usize>().ok();
    let words = |text: &str| -> Vec<String> {
        text.split(',')
            .filter(|w| !w.is_empty())
            .map(str::to_string)
            .collect()
    };
    let (required, optional, rest, trailing) = (
        count(shape[0])?,
        count(shape[1])?,
        shape[2] == "1",
        count(shape[3])?,
    );
    let (required_keywords, optional_keywords) = (words(shape[4]), words(shape[5]));
    let rest_keywords = shape[6] == "1";
    let names: Vec<Option<String>> = shape[7]
        .split(',')
        .map(|n| (n != "~").then(|| n.to_string()))
        .collect();
    let mut taken: Vec<String> = names.iter().flatten().cloned().collect();
    taken.extend(required_keywords.iter().cloned());
    taken.extend(optional_keywords.iter().cloned());
    let mut entries = Vec::new();
    let mut index = 0;
    let mut position = 0;
    let mut emit =
        |kind: &'static str, position: usize, entries: &mut Vec<(&'static str, String)>| {
            let name = match names.get(position).cloned().flatten() {
                Some(name) => name,
                None => invented_name(index, &mut taken),
            };
            index += 1;
            entries.push((kind, name));
        };
    for _ in 0..required {
        emit("req", position, &mut entries);
        position += 1;
    }
    for _ in 0..optional {
        emit("opt", position, &mut entries);
        position += 1;
    }
    if rest {
        emit("rest", position, &mut entries);
        position += 1;
    }
    for _ in 0..trailing {
        emit("req", position, &mut entries);
        position += 1;
    }
    for name in &required_keywords {
        entries.push(("keyreq", name.clone()));
    }
    for name in &optional_keywords {
        entries.push(("key", name.clone()));
    }
    position += required_keywords.len() + optional_keywords.len();
    if rest_keywords {
        emit("keyrest", position, &mut entries);
    }
    Some(entries)
}

/// `invented_name`: `argN`, suffixed with `_` past any name in use.
fn invented_name(index: usize, taken: &mut Vec<String>) -> String {
    let mut candidate = format!("arg{}", index + 1);
    while taken.contains(&candidate) {
        candidate.push('_');
    }
    taken.push(candidate.clone());
    candidate
}

/// `SUBCLASS`: `Class.new(superclass)` builds a subclass of it no constant
/// names.
fn subclass(factory: &mut Factory, arguments: &[TypeId]) -> Option<TypeId> {
    let k = factory.steep.k.anonymous_class;
    match arguments {
        [] => Some(factory.steep.intern(k, "::Object", &[])),
        [superclass] => each_member(factory, *superclass, |factory, member| {
            let steep = &factory.steep;
            if steep.kind(member) != steep.k.singleton {
                return None;
            }
            let name = steep.types.text(steep.atom(member)).to_string();
            factory
                .builder
                .env()
                .is_class(&name)
                .then(|| factory.steep.intern(k, &name, &[]))
        }),
        _ => None,
    }
}

impl MethodObject {
    /// `declares?`: whether the module has the method (publicly, where
    /// asked), `None` where the module cannot be built.
    fn declares(&self, factory: &mut Factory, public_only: bool) -> Option<bool> {
        let name: Name = self.type_name.as_str().into();
        let builder = &mut factory.builder;
        let definition = if self.singleton {
            builder.build_singleton(&name).ok()?
        } else {
            builder.build_instance(&name).ok()?
        };
        Some(
            definition
                .method(&self.method_name)
                .is_some_and(|method| !public_only || method.is_public()),
        )
    }
}

/// `ReflectionIntrinsics::RAISING_KEYS`: the reflections that raise
/// `NameError` for a missing method, with whether a private one counts as
/// missing, and `const_get`, for a missing constant.
fn raising_public_only(key: &str) -> Option<Option<bool>> {
    match key {
        "::Module#instance_method" => Some(Some(false)),
        "::Module#public_instance_method" => Some(Some(true)),
        "::Module#const_get" => Some(None),
        _ => None,
    }
}

impl crate::construction::Construction<'_, '_> {
    /// `TypeConstruction#raising_reflection?`: a reflection that certainly
    /// raises `NameError`.
    pub(crate) fn raising_reflection(
        &mut self,
        ctx: &crate::construction::Context,
        node: &Tree,
    ) -> steep_rbs::definition::Res<bool> {
        if node.kind != "send" {
            return Ok(false);
        }
        let call = self.typing.borrow().call_of(node).cloned();
        let Some(call) = call.filter(|call| call.kind == crate::construction::CallKind::Typed)
        else {
            return Ok(false);
        };
        let Some(receiver) = node.node(0) else {
            return Ok(false);
        };
        let mut argument_types = Vec::new();
        for argument in crate::local_assignments::nodes(node).skip(1) {
            let Some(ty) = self.typing.borrow().type_of(argument) else {
                return Ok(false);
            };
            argument_types.push(self.literal_operand_type(ctx, Some(argument), ty)?);
        }
        let Some(receiver_type) = self.typing.borrow().type_of(receiver) else {
            return Ok(false);
        };
        let Some(key) = call.key.as_deref() else {
            return Ok(false);
        };
        self.raises_name_error(key, receiver_type, &argument_types)
    }

    /// `ReflectionIntrinsics.raises_name_error?`.
    fn raises_name_error(
        &mut self,
        key: &str,
        receiver_type: TypeId,
        argument_types: &[TypeId],
    ) -> steep_rbs::definition::Res<bool> {
        let Some(public_only) = raising_public_only(key) else {
            return Ok(false);
        };
        let factory = &mut self.builder.factory;
        if self.registry.blocked(key) || shadowed(factory, self.registry, receiver_type, key) {
            return Ok(false);
        }
        let Some(public_only) = public_only else {
            return self.missing_constant(receiver_type, argument_types);
        };
        let Some((type_name, singleton)) = reflected_target(factory, receiver_type) else {
            return Ok(false);
        };
        let Some(method_name) = literal_method_name(factory, argument_types) else {
            return Ok(false);
        };
        let object = MethodObject {
            type_name,
            method_name,
            singleton,
            unbound: true,
        };
        let Some(subjects) = object.across_descendants(self.descendants) else {
            return Ok(false);
        };
        Ok(std::iter::once(&object)
            .chain(&subjects)
            .all(|subject| subject.declares(factory, public_only) == Some(false)))
    }

    /// `missing_constant?`: a literal path whose segments all resolve to
    /// modules but one, which nothing declares where Ruby looks for it, and
    /// no `const_missing` of the project's answers in its place.
    fn missing_constant(
        &mut self,
        receiver: TypeId,
        argument_types: &[TypeId],
    ) -> steep_rbs::definition::Res<bool> {
        let steep = &self.builder.factory.steep;
        if steep.kind(receiver) != steep.k.singleton || !(1..=2).contains(&argument_types.len()) {
            return Ok(false);
        }
        if steep.kind(argument_types[0]) != steep.k.literal {
            return Ok(false);
        }
        let inherit = match argument_types.get(1) {
            None => true,
            Some(&flag) if steep.kind(flag) == steep.k.literal => {
                steep.types.text(steep.atom(flag)) != "b:false"
            }
            Some(&flag) if steep.kind(flag) == steep.k.nil => false,
            Some(_) => return Ok(false),
        };
        let mut owner = steep.types.text(steep.atom(receiver)).to_string();
        let segments: Vec<String> = match symbol_or_string(&self.builder.factory, argument_types[0])
        {
            Some(('y', name)) => vec![name],
            Some((_, path)) => {
                if path.starts_with("::") {
                    owner = "::Object".to_string();
                }
                path.trim_start_matches("::")
                    .split("::")
                    .map(str::to_string)
                    .collect()
            }
            None => return Ok(false),
        };
        if !segments.iter().all(|segment| constant_name(segment)) {
            return Ok(false);
        }
        for (index, segment) in segments.iter().enumerate() {
            let Some(constant) = self.child_constant(&owner, segment, Some(inherit), index == 0)?
            else {
                let k = self.builder.factory.steep.k.singleton;
                let owner_type = self.builder.factory.steep.intern(k, &owner, &[]);
                return Ok(!hooked(
                    &mut self.builder.factory,
                    self.registry,
                    owner_type,
                    "::Module#const_missing",
                ));
            };
            let ty = self.builder.factory.ty(constant.ty);
            let steep = &self.builder.factory.steep;
            if steep.kind(ty) != steep.k.singleton {
                return Ok(false);
            }
            owner = steep.types.text(steep.atom(ty)).to_string();
        }
        Ok(false)
    }
}

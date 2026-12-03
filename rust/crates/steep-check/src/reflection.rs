//! The fork's reflection intrinsics (`ReflectionIntrinsics`): a call that
//! asks a class about itself (`Module#name`, `Kernel#respond_to?`) answered
//! from the declarations, as a literal.

use std::collections::HashMap;

use steep_rbs::definition::Name;
use steep_types::TypeId;

use crate::factory::Factory;

const MAX_DESCENDANTS: usize = 128;

/// `DescendantIndex`: each class's direct subclasses, from the superclass
/// every declaration of it names (`Object` where one names none).
pub struct DescendantIndex {
    children: HashMap<Name, Vec<Name>>,
}

impl DescendantIndex {
    pub fn new(factory: &Factory) -> DescendantIndex {
        let mut children: HashMap<Name, Vec<Name>> = HashMap::new();
        let object: Name = "::Object".into();
        for (name, supers) in factory.builder.env().class_supers() {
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
        DescendantIndex { children }
    }

    /// `descendants(name, limit:)`: breadth first, `None` past the limit.
    fn descendants(&self, name: &str, limit: usize) -> Option<Vec<Name>> {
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

/// `ReflectionIntrinsics.fold` for the keys ported so far.
pub fn fold(
    factory: &mut Factory,
    index: &DescendantIndex,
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
        "::Kernel#respond_to?" => responds_to(factory, index, receiver, arguments),
        _ => None,
    }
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
fn responds(factory: &mut Factory, subject: &(String, bool), method_name: &str) -> Option<bool> {
    let (type_name, singleton) = subject;
    let name: Name = type_name.as_str().into();
    let builder = &mut factory.builder;
    let definition = if *singleton {
        builder.build_singleton(&name).ok()?
    } else {
        builder.build_instance(&name).ok()?
    };
    let kernel_in_chain = if *singleton {
        builder.singleton_ancestor_instance_names(type_name)?
    } else {
        builder.instance_ancestor_names(type_name)?
    }
    .iter()
    .any(|n| &**n == "::Kernel");
    let core = |method: &str| {
        kernel_in_chain
            && definition
                .method(method)
                .and_then(|m| m.defined_in())
                .is_some_and(|d| &**d == "::Kernel")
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
    receiver: TypeId,
    arguments: &[TypeId],
) -> Option<TypeId> {
    let method_name = literal_method_name(factory, arguments)?;
    let subjects = respondents(factory, index, receiver)?;
    let mut answer = None;
    for subject in &subjects {
        let this = responds(factory, subject, &method_name)?;
        match answer {
            None => answer = Some(this),
            Some(previous) if previous != this => return None,
            _ => {}
        }
    }
    let answer = answer?;
    Some(literal(factory, if answer { "b:true" } else { "b:false" }))
}

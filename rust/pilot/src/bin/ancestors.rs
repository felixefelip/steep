//! Port of RBS's `DefinitionBuilder::AncestorBuilder`, run over an RBS
//! environment the Ruby side dumped, checked against the ancestors RBS computed.
//!
//! usage: ancestors <env.tsv> <oracle.tsv> [passes]

use std::collections::HashMap;
use std::fs::File;
use std::io::{BufRead, BufReader};
use std::rc::Rc;
use std::time::Instant;

type Name = Rc<str>;

struct Node {
    kind: Name,
    atom: Name,
    kids: Vec<Ty>,
}

type Ty = Rc<Node>;

fn canonical(ty: &Ty, out: &mut String) {
    out.push('(');
    out.push_str(&ty.kind);
    out.push(' ');
    out.push_str(&ty.atom);
    for kid in &ty.kids {
        out.push(' ');
        canonical(kid, out);
    }
    out.push(')');
}

/// `from` type variables replaced by `to`, as `RBS::Substitution` does.
struct Subst {
    mapping: Vec<(Name, Ty)>,
}

impl Subst {
    fn build(variables: &[Name], types: &[Ty]) -> Subst {
        assert_eq!(variables.len(), types.len(), "broken substitution");
        Subst {
            mapping: variables
                .iter()
                .cloned()
                .zip(types.iter().cloned())
                .collect(),
        }
    }

    fn add(&mut self, from: &Name, to: Ty) {
        self.mapping.push((from.clone(), to));
    }

    fn lookup(&self, name: &str) -> Option<&Ty> {
        // Later additions win, as a Hash assignment does.
        self.mapping
            .iter()
            .rev()
            .find(|(from, _)| &**from == name)
            .map(|(_, to)| to)
    }

    fn sub(&self, ty: &Ty) -> Ty {
        if &*ty.kind == "Variable" {
            return self.lookup(&ty.atom).cloned().unwrap_or_else(|| ty.clone());
        }
        if ty.kids.is_empty() {
            return ty.clone();
        }
        let kids: Vec<Ty> = ty.kids.iter().map(|kid| self.sub(kid)).collect();
        if kids.iter().zip(&ty.kids).all(|(a, b)| Rc::ptr_eq(a, b)) {
            return ty.clone();
        }
        Rc::new(Node {
            kind: ty.kind.clone(),
            atom: ty.atom.clone(),
            kids,
        })
    }
}

struct Param {
    name: Name,
    default: Option<Ty>,
}

struct Mixin {
    op: Name,
    target: Name,
    args: Vec<Ty>,
}

struct Decl {
    params: Vec<Name>,
    super_class: Option<(Name, Vec<Ty>)>,
    mixins: Vec<Mixin>,
}

struct ClassEntry {
    is_class: bool,
    params: Vec<Param>,
    decls: Vec<Decl>,
    self_types: Vec<(Name, Vec<Ty>)>,
}

struct InterfaceEntry {
    params: Vec<Param>,
    includes: Vec<(Name, Vec<Ty>)>,
}

struct Env {
    classes: HashMap<Name, ClassEntry>,
    interfaces: HashMap<Name, InterfaceEntry>,
    aliases: HashMap<Name, Name>,
    any: Ty,
    object: Name,
    basic_object: Name,
    class: Name,
    module: Name,
}

impl Env {
    fn normalize(&self, name: &Name) -> Name {
        self.aliases
            .get(name)
            .cloned()
            .unwrap_or_else(|| name.clone())
    }

    fn is_interface(name: &str) -> bool {
        name.rsplit("::")
            .next()
            .is_some_and(|last| last.starts_with('_'))
    }

    fn application(&self, params: &[Param], args: &[Ty]) -> Option<Subst> {
        if params.is_empty() {
            return None;
        }
        let required: Vec<&Param> = params.iter().filter(|p| p.default.is_none()).collect();
        let optional: Vec<&Param> = params.iter().filter(|p| p.default.is_some()).collect();
        let mut param_subst = Subst { mapping: vec![] };
        let mut app_subst = Subst { mapping: vec![] };
        for (index, param) in required.iter().enumerate() {
            let arg = args.get(index).cloned().unwrap_or_else(|| self.any.clone());
            param_subst.add(&param.name, arg.clone());
            app_subst.add(&param.name, arg);
        }
        for param in &optional {
            param_subst.add(&param.name, self.any.clone());
        }
        for (index, param) in optional.iter().enumerate() {
            match args.get(required.len() + index) {
                Some(arg) => app_subst.add(&param.name, arg.clone()),
                None => app_subst.add(
                    &param.name,
                    param_subst.sub(param.default.as_ref().unwrap()),
                ),
            }
        }
        Some(app_subst)
    }

    fn normalize_args(&self, params: &[Param], args: Vec<Ty>) -> Vec<Ty> {
        let Some(app) = self.application(params, &args) else {
            return args;
        };
        let min_count = params.iter().filter(|p| p.default.is_none()).count();
        if !(min_count <= args.len() && args.len() <= params.len()) {
            return args;
        }
        params
            .iter()
            .enumerate()
            .map(|(index, param)| match args.get(index) {
                Some(arg) => arg.clone(),
                None => match &param.default {
                    Some(default) => app.sub(default),
                    None => self.any.clone(),
                },
            })
            .collect()
    }

    fn class_params(&self, name: &Name) -> &[Param] {
        &self.classes[&self.normalize(name)].params
    }
}

#[derive(Clone)]
enum Ancestor {
    Instance(Name, Vec<Ty>),
    Singleton(Name),
}

impl Ancestor {
    fn canonical(&self, out: &mut String) {
        match self {
            Ancestor::Instance(name, args) => {
                out.push_str("I:");
                out.push_str(name);
                out.push('[');
                for (index, arg) in args.iter().enumerate() {
                    if index > 0 {
                        out.push(',');
                    }
                    canonical(arg, out);
                }
                out.push(']');
            }
            Ancestor::Singleton(name) => {
                out.push_str("S:");
                out.push_str(name);
            }
        }
    }
}

#[derive(Default)]
struct OneAncestors {
    super_class: Option<Ancestor>,
    self_types: Vec<Ancestor>,
    included_modules: Vec<Ancestor>,
    included_interfaces: Vec<Ancestor>,
    prepended_modules: Vec<Ancestor>,
    extended_modules: Vec<Ancestor>,
    extended_interfaces: Vec<Ancestor>,
}

struct Ancestors {
    params: Vec<Name>,
    ancestors: Vec<Ancestor>,
}

impl Ancestors {
    fn apply(&self, args: &[Ty]) -> Vec<Ancestor> {
        let subst = Subst::build(&self.params, args);
        self.ancestors
            .iter()
            .map(|ancestor| match ancestor {
                Ancestor::Instance(name, ancestor_args) if !ancestor_args.is_empty() => {
                    Ancestor::Instance(
                        name.clone(),
                        ancestor_args.iter().map(|arg| subst.sub(arg)).collect(),
                    )
                }
                other => other.clone(),
            })
            .collect()
    }
}

struct Builder<'a> {
    env: &'a Env,
    one_instance: HashMap<Name, Rc<OneAncestors>>,
    one_singleton: HashMap<Name, Rc<OneAncestors>>,
    one_interface: HashMap<Name, Rc<OneAncestors>>,
    instance: HashMap<Name, Rc<Ancestors>>,
    singleton: HashMap<Name, Rc<Ancestors>>,
    interface: HashMap<Name, Rc<Ancestors>>,
}

fn prepend_all(ancestors: &mut Vec<Ancestor>, front: Vec<Ancestor>) {
    ancestors.splice(0..0, front);
}

impl<'a> Builder<'a> {
    fn new(env: &'a Env) -> Builder<'a> {
        Builder {
            env,
            one_instance: HashMap::new(),
            one_singleton: HashMap::new(),
            one_interface: HashMap::new(),
            instance: HashMap::new(),
            singleton: HashMap::new(),
            interface: HashMap::new(),
        }
    }

    fn align_params(entry: &ClassEntry, decl: &Decl) -> Option<Subst> {
        if decl.params.len() == entry.params.len()
            && decl
                .params
                .iter()
                .zip(&entry.params)
                .all(|(a, b)| *a == b.name)
        {
            return None;
        }
        let variables: Vec<Ty> = entry
            .params
            .iter()
            .map(|param| {
                Rc::new(Node {
                    kind: Rc::from("Variable"),
                    atom: param.name.clone(),
                    kids: vec![],
                })
            })
            .collect();
        Some(Subst::build(&decl.params, &variables))
    }

    fn mixins(&self, entry: &ClassEntry, one: &mut OneAncestors, instance_side: bool) {
        let env = self.env;
        for decl in &entry.decls {
            let align = Builder::align_params(entry, decl);
            for mixin in &decl.mixins {
                let aligned = |args: &[Ty]| -> Vec<Ty> {
                    args.iter()
                        .map(|arg| align.as_ref().map_or_else(|| arg.clone(), |s| s.sub(arg)))
                        .collect()
                };
                match (&*mixin.op, instance_side) {
                    ("include", true) => {
                        if Env::is_interface(&mixin.target) {
                            let args = env.normalize_args(
                                &env.interfaces[&mixin.target].params,
                                aligned(&mixin.args),
                            );
                            one.included_interfaces
                                .push(Ancestor::Instance(mixin.target.clone(), args));
                        } else {
                            let args = env.normalize_args(
                                env.class_params(&mixin.target),
                                aligned(&mixin.args),
                            );
                            one.included_modules
                                .push(Ancestor::Instance(env.normalize(&mixin.target), args));
                        }
                    }
                    ("prepend", true) => {
                        let name = env.normalize(&mixin.target);
                        let args =
                            env.normalize_args(&env.classes[&name].params, aligned(&mixin.args));
                        one.prepended_modules.push(Ancestor::Instance(name, args));
                    }
                    ("extend", false) => {
                        if Env::is_interface(&mixin.target) {
                            let args = env.normalize_args(
                                &env.interfaces[&mixin.target].params,
                                mixin.args.clone(),
                            );
                            one.extended_interfaces
                                .push(Ancestor::Instance(mixin.target.clone(), args));
                        } else {
                            let args = env.normalize_args(
                                env.class_params(&mixin.target),
                                mixin.args.clone(),
                            );
                            one.extended_modules
                                .push(Ancestor::Instance(env.normalize(&mixin.target), args));
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    fn primary_decl(entry: &ClassEntry) -> &Decl {
        entry
            .decls
            .iter()
            .find(|decl| decl.super_class.is_some())
            .unwrap_or(&entry.decls[0])
    }

    fn one_instance_ancestors(&mut self, type_name: &Name) -> Rc<OneAncestors> {
        let env = self.env;
        let name = env.normalize(type_name);
        if let Some(found) = self.one_instance.get(&name) {
            return found.clone();
        }
        let entry = &env.classes[&name];
        let mut one = OneAncestors::default();
        if entry.is_class {
            if name != env.basic_object {
                let primary = Builder::primary_decl(entry);
                let (super_name, super_args) = match &primary.super_class {
                    Some((super_name, args)) => (super_name.clone(), args.clone()),
                    None => (env.object.clone(), vec![]),
                };
                let super_name = env.normalize(&super_name);
                let super_args = env.normalize_args(&env.classes[&super_name].params, super_args);
                one.super_class = Some(Ancestor::Instance(super_name, super_args));
            }
        } else if entry.self_types.is_empty() {
            one.self_types
                .push(Ancestor::Instance(env.object.clone(), vec![]));
        } else {
            for (target, args) in &entry.self_types {
                if Env::is_interface(target) {
                    let args = env.normalize_args(&env.interfaces[target].params, args.clone());
                    one.self_types
                        .push(Ancestor::Instance(target.clone(), args));
                } else {
                    let target = env.normalize(target);
                    let args = env.normalize_args(&env.classes[&target].params, args.clone());
                    one.self_types.push(Ancestor::Instance(target, args));
                }
            }
        }
        self.mixins(entry, &mut one, true);
        let one = Rc::new(one);
        self.one_instance.insert(name, one.clone());
        one
    }

    fn one_singleton_ancestors(&mut self, type_name: &Name) -> Rc<OneAncestors> {
        let env = self.env;
        let name = env.normalize(type_name);
        if let Some(found) = self.one_singleton.get(&name) {
            return found.clone();
        }
        let entry = &env.classes[&name];
        let super_class = Some(if entry.is_class {
            if name != env.basic_object {
                let primary = Builder::primary_decl(entry);
                let super_name = primary
                    .super_class
                    .as_ref()
                    .map_or_else(|| env.object.clone(), |(super_name, _)| super_name.clone());
                Ancestor::Singleton(env.normalize(&super_name))
            } else {
                Ancestor::Instance(env.class.clone(), vec![])
            }
        } else {
            Ancestor::Instance(env.module.clone(), vec![])
        });
        let mut one = OneAncestors {
            super_class,
            ..OneAncestors::default()
        };
        self.mixins(entry, &mut one, false);
        let one = Rc::new(one);
        self.one_singleton.insert(name, one.clone());
        one
    }

    fn one_interface_ancestors(&mut self, type_name: &Name) -> Rc<OneAncestors> {
        let env = self.env;
        if let Some(found) = self.one_interface.get(type_name) {
            return found.clone();
        }
        let entry = &env.interfaces[type_name];
        let mut one = OneAncestors::default();
        for (target, args) in &entry.includes {
            let args = env.normalize_args(&env.interfaces[target].params, args.clone());
            one.included_interfaces
                .push(Ancestor::Instance(target.clone(), args));
        }
        let one = Rc::new(one);
        self.one_interface.insert(type_name.clone(), one.clone());
        one
    }

    fn instance_ancestors(&mut self, type_name: &Name) -> Rc<Ancestors> {
        if let Some(found) = self.instance.get(type_name) {
            return found.clone();
        }
        let env = self.env;
        let entry = &env.classes[type_name];
        let params: Vec<Name> = entry.params.iter().map(|p| p.name.clone()).collect();
        let args: Vec<Ty> = params
            .iter()
            .map(|p| {
                Rc::new(Node {
                    kind: Rc::from("Variable"),
                    atom: p.clone(),
                    kids: vec![],
                })
            })
            .collect();
        let one = self.one_instance_ancestors(type_name);
        let mut ancestors: Vec<Ancestor> = Vec::new();
        if entry.is_class {
            if let Some(Ancestor::Instance(super_name, super_args)) = &one.super_class {
                let applied = self.instance_ancestors(super_name).apply(super_args);
                prepend_all(&mut ancestors, applied);
            }
        }
        for self_type in &one.self_types {
            if let Ancestor::Instance(name, _) = self_type {
                if !Env::is_interface(name) {
                    self.instance_ancestors(name);
                }
            }
        }
        for module in &one.included_modules {
            if let Ancestor::Instance(name, args) = module {
                let applied = self.instance_ancestors(name).apply(args);
                prepend_all(&mut ancestors, applied);
            }
        }
        ancestors.insert(0, Ancestor::Instance(type_name.clone(), args));
        for module in &one.prepended_modules {
            if let Ancestor::Instance(name, args) = module {
                let applied = self.instance_ancestors(name).apply(args);
                prepend_all(&mut ancestors, applied);
            }
        }
        let result = Rc::new(Ancestors { params, ancestors });
        self.instance.insert(type_name.clone(), result.clone());
        result
    }

    fn singleton_ancestors(&mut self, type_name: &Name) -> Rc<Ancestors> {
        if let Some(found) = self.singleton.get(type_name) {
            return found.clone();
        }
        let one = self.one_singleton_ancestors(type_name);
        let mut ancestors: Vec<Ancestor> = Vec::new();
        match &one.super_class {
            Some(Ancestor::Instance(super_name, super_args)) => {
                let applied = self.instance_ancestors(super_name).apply(super_args);
                prepend_all(&mut ancestors, applied);
            }
            Some(Ancestor::Singleton(super_name)) => {
                let inherited = self.singleton_ancestors(super_name).ancestors.clone();
                prepend_all(&mut ancestors, inherited);
            }
            None => {}
        }
        for module in &one.extended_modules {
            if let Ancestor::Instance(name, args) = module {
                let applied = self.instance_ancestors(name).apply(args);
                prepend_all(&mut ancestors, applied);
            }
        }
        ancestors.insert(0, Ancestor::Singleton(type_name.clone()));
        let result = Rc::new(Ancestors {
            params: vec![],
            ancestors,
        });
        self.singleton.insert(type_name.clone(), result.clone());
        result
    }

    fn interface_ancestors(&mut self, type_name: &Name) -> Rc<Ancestors> {
        if let Some(found) = self.interface.get(type_name) {
            return found.clone();
        }
        let env = self.env;
        let params: Vec<Name> = env.interfaces[type_name]
            .params
            .iter()
            .map(|p| p.name.clone())
            .collect();
        let args: Vec<Ty> = params
            .iter()
            .map(|p| {
                Rc::new(Node {
                    kind: Rc::from("Variable"),
                    atom: p.clone(),
                    kids: vec![],
                })
            })
            .collect();
        let one = self.one_interface_ancestors(type_name);
        let mut ancestors: Vec<Ancestor> = Vec::new();
        for included in &one.included_interfaces {
            if let Ancestor::Instance(name, args) = included {
                let applied = self.interface_ancestors(name).apply(args);
                prepend_all(&mut ancestors, applied);
            }
        }
        ancestors.insert(0, Ancestor::Instance(type_name.clone(), args));
        let result = Rc::new(Ancestors { params, ancestors });
        self.interface.insert(type_name.clone(), result.clone());
        result
    }
}

struct Interner(HashMap<String, Name>);

impl Interner {
    fn get(&mut self, s: &str) -> Name {
        if let Some(found) = self.0.get(s) {
            return found.clone();
        }
        let name: Name = Rc::from(s);
        self.0.insert(s.to_string(), name.clone());
        name
    }
}

fn load(path: &str) -> (Env, Vec<Name>, Vec<Name>) {
    let mut names = Interner(HashMap::new());
    let mut types: HashMap<u64, Ty> = HashMap::new();
    let mut classes: HashMap<Name, ClassEntry> = HashMap::new();
    let mut interfaces: HashMap<Name, InterfaceEntry> = HashMap::new();
    let mut aliases: HashMap<Name, Name> = HashMap::new();
    let mut class_order: Vec<Name> = Vec::new();
    let mut interface_order: Vec<Name> = Vec::new();

    let split = |s: &str| -> Vec<String> {
        if s.is_empty() {
            vec![]
        } else {
            s.split(',').map(String::from).collect()
        }
    };
    let type_list = |s: &str, types: &HashMap<u64, Ty>| -> Vec<Ty> {
        split(s)
            .iter()
            .map(|id| types[&id.parse::<u64>().unwrap()].clone())
            .collect()
    };

    for line in BufReader::new(File::open(path).unwrap()).lines() {
        let line = line.unwrap();
        let f: Vec<&str> = line.split('\t').collect();
        let field = |i: usize| f.get(i).copied().unwrap_or("");
        match f[0] {
            "T" => {
                let kids = type_list(field(4), &types);
                let node = Rc::new(Node {
                    kind: names.get(field(2)),
                    atom: names.get(field(3)),
                    kids,
                });
                types.insert(field(1).parse().unwrap(), node);
            }
            "A" => {
                aliases.insert(names.get(field(1)), names.get(field(2)));
            }
            "C" | "I" => {
                let (param_field, default_field) = if f[0] == "C" {
                    (field(3), field(4))
                } else {
                    (field(2), field(3))
                };
                let params: Vec<Param> = split(param_field)
                    .iter()
                    .zip(split(default_field))
                    .map(|(name, default)| Param {
                        name: names.get(name),
                        default: if default == "-" {
                            None
                        } else {
                            Some(types[&default.parse::<u64>().unwrap()].clone())
                        },
                    })
                    .collect();
                let name = names.get(field(1));
                if f[0] == "C" {
                    class_order.push(name.clone());
                    classes.insert(
                        name,
                        ClassEntry {
                            is_class: field(2) == "class",
                            params,
                            decls: vec![],
                            self_types: vec![],
                        },
                    );
                } else {
                    interface_order.push(name.clone());
                    interfaces.insert(
                        name,
                        InterfaceEntry {
                            params,
                            includes: vec![],
                        },
                    );
                }
            }
            "D" => {
                let entry = classes.get_mut(&*names.get(field(1))).unwrap();
                let super_class = if field(4) == "-" {
                    None
                } else {
                    Some((names.get(field(4)), type_list(field(5), &types)))
                };
                entry.decls.push(Decl {
                    params: split(field(3)).iter().map(|p| names.get(p)).collect(),
                    super_class,
                    mixins: vec![],
                });
            }
            "M" => {
                let index: usize = field(2).parse().unwrap();
                let mixin = Mixin {
                    op: names.get(field(3)),
                    target: names.get(field(4)),
                    args: type_list(field(5), &types),
                };
                classes.get_mut(&*names.get(field(1))).unwrap().decls[index]
                    .mixins
                    .push(mixin);
            }
            "S" => {
                let self_type = (names.get(field(2)), type_list(field(3), &types));
                classes
                    .get_mut(&*names.get(field(1)))
                    .unwrap()
                    .self_types
                    .push(self_type);
            }
            "IM" => {
                let include = (names.get(field(2)), type_list(field(3), &types));
                interfaces
                    .get_mut(&*names.get(field(1)))
                    .unwrap()
                    .includes
                    .push(include);
            }
            other => panic!("unknown line {other}"),
        }
    }
    let env = Env {
        classes,
        interfaces,
        aliases,
        any: Rc::new(Node {
            kind: names.get("Any"),
            atom: names.get(""),
            kids: vec![],
        }),
        object: names.get("::Object"),
        basic_object: names.get("::BasicObject"),
        class: names.get("::Class"),
        module: names.get("::Module"),
    };
    (env, class_order, interface_order)
}

fn render(ancestors: &[Ancestor]) -> String {
    let mut out = String::new();
    for (index, ancestor) in ancestors.iter().enumerate() {
        if index > 0 {
            out.push('\t');
        }
        ancestor.canonical(&mut out);
    }
    out
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let passes: usize = args.get(3).map(|p| p.parse().unwrap()).unwrap_or(5);
    let (env, class_order, interface_order) = load(&args[1]);

    let mut expected: HashMap<(String, String), String> = HashMap::new();
    for line in BufReader::new(File::open(&args[2]).unwrap()).lines() {
        let line = line.unwrap();
        let mut parts = line.splitn(4, '\t');
        parts.next();
        let kind = parts.next().unwrap().to_string();
        let name = parts.next().unwrap().to_string();
        expected.insert((kind, name), parts.next().unwrap_or("").to_string());
    }

    let mut builder = Builder::new(&env);
    let mut checked = 0;
    let mut mismatches = 0;
    let mut check = |kind: &str, name: &Name, ancestors: &[Ancestor]| {
        checked += 1;
        let got = render(ancestors);
        if expected.get(&(kind.to_string(), name.to_string())) != Some(&got) {
            if mismatches < 3 {
                eprintln!(
                    "mismatch {kind} {name}\n  got      {got}\n  expected {:?}",
                    expected.get(&(kind.to_string(), name.to_string()))
                );
            }
            mismatches += 1;
        }
    };
    for name in &class_order {
        let instance = builder.instance_ancestors(name);
        check("instance", name, &instance.ancestors);
        let singleton = builder.singleton_ancestors(name);
        check("singleton", name, &singleton.ancestors);
    }
    for name in &interface_order {
        let interface = builder.interface_ancestors(name);
        check("interface", name, &interface.ancestors);
    }
    println!("checked={checked} mismatches={mismatches}");
    if mismatches > 0 {
        std::process::exit(1);
    }

    let mut times = Vec::new();
    for _ in 0..passes {
        let start = Instant::now();
        let mut builder = Builder::new(&env);
        let mut sink = 0;
        for name in &class_order {
            sink += builder.instance_ancestors(name).ancestors.len();
            sink += builder.singleton_ancestors(name).ancestors.len();
        }
        for name in &interface_order {
            sink += builder.interface_ancestors(name).ancestors.len();
        }
        std::hint::black_box(sink);
        times.push(start.elapsed().as_secs_f64());
    }
    let best = times.iter().cloned().fold(f64::INFINITY, f64::min);
    println!(
        "rust ancestors passes(s)={:?} best={:.4}",
        times
            .iter()
            .map(|t| (t * 10000.0).round() / 10000.0)
            .collect::<Vec<_>>(),
        best
    );
}

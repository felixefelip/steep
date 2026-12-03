//! Replays a recorded Steep `Union.build` / `Intersection.build` workload with
//! a Rust model of Steep's types, and times it.
//!
//! usage: union_build <workload.tsv> [passes]

use std::cell::Cell;
use std::collections::hash_map::DefaultHasher;
use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::hash::{Hash, Hasher};
use std::io::{BufRead, BufReader};
use std::rc::Rc;
use std::time::Instant;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Kind {
    NameInstance,
    NameInterface,
    NameAlias,
    NameSingleton,
    Literal,
    RegexpLiteral,
    RangeLiteral,
    Tuple,
    Union,
    Intersection,
    FiniteSet,
    Record,
    ObjectState,
    Var,
    MetaClass,
    AnonymousClass,
    MethodObject,
    Logic,
    Opaque,
    Any,
    Top,
    Bot,
    Void,
    Nil,
    Boolean,
    SelfType,
    Instance,
    Class,
}

impl Kind {
    fn parse(s: &str) -> Kind {
        match s {
            "NameInstance" => Kind::NameInstance,
            "NameInterface" => Kind::NameInterface,
            "NameAlias" => Kind::NameAlias,
            "NameSingleton" => Kind::NameSingleton,
            "Literal" => Kind::Literal,
            "RegexpLiteral" => Kind::RegexpLiteral,
            "RangeLiteral" => Kind::RangeLiteral,
            "Tuple" => Kind::Tuple,
            "Union" => Kind::Union,
            "Intersection" => Kind::Intersection,
            "FiniteSet" => Kind::FiniteSet,
            "Record" => Kind::Record,
            "ObjectState" => Kind::ObjectState,
            "Var" => Kind::Var,
            "MetaClass" => Kind::MetaClass,
            "AnonymousClass" => Kind::AnonymousClass,
            "MethodObject" => Kind::MethodObject,
            "Logic" => Kind::Logic,
            "Opaque" => Kind::Opaque,
            "Any" => Kind::Any,
            "Top" => Kind::Top,
            "Bot" => Kind::Bot,
            "Void" => Kind::Void,
            "Nil" => Kind::Nil,
            "Boolean" => Kind::Boolean,
            "Self" => Kind::SelfType,
            "Instance" => Kind::Instance,
            "Class" => Kind::Class,
            other => panic!("unknown kind {other}"),
        }
    }
}

/// One Steep type. `atom` holds what the Ruby class compares besides its
/// children (a name, a marshalled literal); `kids` its child types.
struct Node {
    kind: Kind,
    atom: Rc<str>,
    kids: Vec<Ty>,
    hash: Cell<u64>,
}

type Ty = Rc<Node>;

impl Node {
    fn new(kind: Kind, atom: Rc<str>, kids: Vec<Ty>) -> Ty {
        Rc::new(Node {
            kind,
            atom,
            kids,
            hash: Cell::new(0),
        })
    }

    fn hash_value(&self) -> u64 {
        let cached = self.hash.get();
        if cached != 0 {
            return cached;
        }
        let mut h = DefaultHasher::new();
        self.kind.hash(&mut h);
        self.atom.hash(&mut h);
        let mut value = h.finish();
        if self.kind == Kind::Union {
            // A union is a set of its members: order does not matter.
            for kid in &self.kids {
                value ^= kid.hash_value();
            }
        } else {
            for kid in &self.kids {
                value = value.rotate_left(5) ^ kid.hash_value();
            }
        }
        let value = value | 1;
        self.hash.set(value);
        value
    }

    fn same(a: &Ty, b: &Ty) -> bool {
        if Rc::ptr_eq(a, b) {
            return true;
        }
        if a.kind != b.kind || a.atom != b.atom || a.hash_value() != b.hash_value() {
            return false;
        }
        if a.kind == Kind::Union {
            if a.kids.len() == b.kids.len()
                && a.kids.iter().zip(&b.kids).all(|(x, y)| Node::same(x, y))
            {
                return true;
            }
            return a
                .kids
                .iter()
                .all(|x| b.kids.iter().any(|y| Node::same(x, y)))
                && b.kids
                    .iter()
                    .all(|y| a.kids.iter().any(|x| Node::same(x, y)));
        }
        a.kids.len() == b.kids.len() && a.kids.iter().zip(&b.kids).all(|(x, y)| Node::same(x, y))
    }
}

/// A type as a hash key, compared as Steep compares types.
#[derive(Clone)]
struct Key(Ty);

impl PartialEq for Key {
    fn eq(&self, other: &Key) -> bool {
        Node::same(&self.0, &other.0)
    }
}
impl Eq for Key {}
impl Hash for Key {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.0.hash_value());
    }
}

struct Builtins {
    top: Ty,
    bot: Ty,
    any: Ty,
}

/// Keeps the first of each equal type, in order, as Ruby's `Array#uniq` does.
// A node caches its hash in a `Cell`, but the cached value never changes once
// computed, so a node is a stable key.
#[allow(clippy::mutable_key_type)]
fn uniq(types: Vec<Ty>) -> Vec<Ty> {
    if types.len() <= 8 {
        let mut out: Vec<Ty> = Vec::with_capacity(types.len());
        for ty in types {
            if !out.iter().any(|kept| Node::same(kept, &ty)) {
                out.push(ty);
            }
        }
        return out;
    }
    let mut seen: HashSet<Key> = HashSet::with_capacity(types.len());
    types
        .into_iter()
        .filter(|ty| seen.insert(Key(ty.clone())))
        .collect()
}

fn union_build(types: &[Ty], b: &Builtins) -> Ty {
    match types.len() {
        0 => return b.bot.clone(),
        1 => return types[0].clone(),
        _ => {}
    }
    let mut flat: Vec<Ty> = Vec::with_capacity(types.len());
    for ty in types {
        let members: &[Ty] = if ty.kind == Kind::Union {
            &ty.kids
        } else {
            std::slice::from_ref(ty)
        };
        for member in members {
            match member.kind {
                Kind::Top => return b.top.clone(),
                Kind::Bot => {}
                _ => flat.push(member.clone()),
            }
        }
    }
    let tys = uniq(flat);
    match tys.len() {
        0 => b.bot.clone(),
        1 => tys.into_iter().next().unwrap(),
        _ => Node::new(Kind::Union, Rc::from(""), tys),
    }
}

fn intersection_build(types: &[Ty], b: &Builtins) -> Ty {
    let mut flat: Vec<Ty> = Vec::with_capacity(types.len());
    for ty in types {
        let members: &[Ty] = if ty.kind == Kind::Intersection {
            &ty.kids
        } else {
            std::slice::from_ref(ty)
        };
        for member in members {
            match member.kind {
                Kind::Any => return b.any.clone(),
                Kind::Bot => return b.bot.clone(),
                Kind::Top => {}
                _ => flat.push(member.clone()),
            }
        }
    }
    let tys = uniq(flat);
    match tys.len() {
        0 => b.top.clone(),
        1 => tys.into_iter().next().unwrap(),
        _ => Node::new(Kind::Intersection, Rc::from(""), tys),
    }
}

struct Call {
    union: bool,
    inputs: Vec<Ty>,
    expected: Ty,
}

fn ids(field: &str, nodes: &HashMap<u64, Ty>) -> Vec<Ty> {
    if field.is_empty() {
        return Vec::new();
    }
    field
        .split(',')
        .map(|id| nodes[&id.parse::<u64>().unwrap()].clone())
        .collect()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let path = &args[1];
    let passes: usize = args.get(2).map(|p| p.parse().unwrap()).unwrap_or(5);

    let mut nodes: HashMap<u64, Ty> = HashMap::new();
    let mut atoms: HashMap<String, Rc<str>> = HashMap::new();
    let mut calls: Vec<Call> = Vec::new();
    for line in BufReader::new(File::open(path).unwrap()).lines() {
        let line = line.unwrap();
        let fields: Vec<&str> = line.split('\t').collect();
        match fields[0] {
            "N" => {
                let id: u64 = fields[1].parse().unwrap();
                let atom = atoms
                    .entry(fields[3].to_string())
                    .or_insert_with(|| Rc::from(fields[3]))
                    .clone();
                let kids = ids(fields.get(4).copied().unwrap_or(""), &nodes);
                nodes.insert(id, Node::new(Kind::parse(fields[2]), atom, kids));
            }
            tag @ ("U" | "I") => calls.push(Call {
                union: tag == "U",
                expected: nodes[&fields[1].parse::<u64>().unwrap()].clone(),
                inputs: ids(fields.get(2).copied().unwrap_or(""), &nodes),
            }),
            other => panic!("unknown line {other}"),
        }
    }
    let empty: Rc<str> = Rc::from("");
    let builtins = Builtins {
        top: Node::new(Kind::Top, empty.clone(), vec![]),
        bot: Node::new(Kind::Bot, empty.clone(), vec![]),
        any: Node::new(Kind::Any, empty, vec![]),
    };
    eprintln!("loaded nodes={} calls={}", nodes.len(), calls.len());

    let build = |call: &Call| {
        if call.union {
            union_build(&call.inputs, &builtins)
        } else {
            intersection_build(&call.inputs, &builtins)
        }
    };
    let mismatches = calls
        .iter()
        .filter(|call| !Node::same(&build(call), &call.expected))
        .count();
    if let Some(call) = calls
        .iter()
        .find(|call| !Node::same(&build(call), &call.expected))
    {
        let show = |t: &Ty| {
            format!(
                "{:?}[{}]",
                t.kind,
                t.kids
                    .iter()
                    .map(|k| format!("{:?}", k.kind))
                    .collect::<Vec<_>>()
                    .join(",")
            )
        };
        eprintln!(
            "first mismatch: union={} inputs={:?} got={} expected={}",
            call.union,
            call.inputs.iter().map(show).collect::<Vec<_>>(),
            show(&build(call)),
            show(&call.expected)
        );
    }
    println!("mismatches={mismatches}");

    let mut times = Vec::new();
    for _ in 0..passes {
        let start = Instant::now();
        let mut sink = 0usize;
        for call in &calls {
            sink += Rc::strong_count(&build(call));
        }
        times.push(start.elapsed().as_secs_f64());
        std::hint::black_box(sink);
    }
    let best = times.iter().cloned().fold(f64::INFINITY, f64::min);
    println!(
        "rust passes(s)={:?} best={:.4} calls={}",
        times
            .iter()
            .map(|t| (t * 1000.0).round() / 1000.0)
            .collect::<Vec<_>>(),
        best,
        calls.len()
    );
}

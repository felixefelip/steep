//! Builds, with `Interface::Builder`, the shape of every type
//! `scripts/steep_shapes.rb` shapes — each class instance, interface,
//! singleton, literal, nil, tuple, record, proc, union, intersection and bool
//! the converted definitions hold, and each class and interface applied to
//! `untyped` — and checks each one's canonical text against it; then
//! `subtype?` between every two members of every union; then times it all.
//!
//! usage: shapes_check <files.tsv> <shapes.tsv> [passes] [implicitly_returns_nil: 1|0] [canonical type to print]

use std::collections::BTreeMap;
use std::fs;
use std::time::Instant;
use steep_types::collections::HashMap;

use steep_check::builder::{Builder as InterfaceBuilder, Config};
use steep_check::differential::{self, crc32};
use steep_check::factory::Factory;
use steep_check::shape::Shape;
use steep_check::types::Steep;
use steep_rbs::definition::{Builder, Res};
use steep_types::{TypeId, Types};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let passes: usize = args.get(3).map(|p| p.parse().expect("passes")).unwrap_or(3);
    let implicitly_returns_nil = args.get(4).is_none_or(|flag| flag == "1");
    let print = args.get(5).cloned();
    let mut types = Types::new();
    let entries = differential::entries(&args[1], &mut types);

    let oracle = fs::read_to_string(&args[2]).expect("shapes oracle");
    let mut expected: HashMap<String, (u32, usize)> = HashMap::default();
    let mut expected_subtypes: HashMap<(String, String), String> = HashMap::default();
    for line in oracle.lines() {
        let f: Vec<&str> = line.split('\t').collect();
        if f[0] == "subtype" {
            expected_subtypes.insert((f[1].to_string(), f[2].to_string()), f[3].to_string());
        } else {
            expected.insert(
                f[1].to_string(),
                (f[2].parse().unwrap(), f[3].parse().unwrap()),
            );
        }
    }

    let mut factory = Factory::new(Builder::new(&entries, &mut types));
    let mut corpus: BTreeMap<String, TypeId> = BTreeMap::new();
    for name in &entries.class_order {
        let (Ok(instance), Ok(singleton)) = (
            factory.builder.build_instance(name),
            factory.builder.build_singleton(name),
        ) else {
            continue;
        };
        let any = factory.steep.base(factory.steep.k.any);
        let params = entries.declared_params(name).map_or(0, |p| p.len());
        let (instance_kind, singleton_kind) =
            (factory.steep.k.name_instance, factory.steep.k.singleton);
        let instance_type = factory
            .steep
            .intern(instance_kind, name, &vec![any; params]);
        let singleton_type = factory.steep.intern(singleton_kind, name, &[]);
        for definition in [instance, singleton] {
            collect_definition(&mut factory, &definition, &mut corpus);
        }
        for root in [instance_type, singleton_type] {
            corpus
                .entry(render_type(&factory.steep, root))
                .or_insert(root);
        }
    }
    for name in &entries.interface_order {
        let Ok(interface) = factory.builder.build_interface(name) else {
            continue;
        };
        collect_definition(&mut factory, &interface, &mut corpus);
        let any = factory.steep.base(factory.steep.k.any);
        let params = entries.declared_params(name).map_or(0, |p| p.len());
        let kind = factory.steep.k.interface;
        let root = factory.steep.intern(kind, name, &vec![any; params]);
        corpus
            .entry(render_type(&factory.steep, root))
            .or_insert(root);
    }

    let mut builder = InterfaceBuilder::new(factory, implicitly_returns_nil);
    let (mut checked, mut mismatches, mut missing) = (0, 0, 0);
    for (text, &ty) in &corpus {
        let rendered = if folded(&builder, ty) {
            builder.with_fresh_caches(|own| {
                let shape = own.shape(ty, &Config::default());
                render(shape, own)
            })
        } else {
            let shape = builder.shape(ty, &Config::default());
            render(shape, &mut builder)
        };
        if print.as_deref() == Some(text) {
            print!("{rendered}");
        }
        checked += 1;
        match expected.get(text) {
            None => missing += 1,
            Some(&expected) if expected == (crc32(rendered.as_bytes()), rendered.len()) => {}
            Some(_) => {
                mismatches += 1;
                if mismatches <= 10 {
                    eprintln!("mismatch {text}");
                }
            }
        }
    }
    let unshaped = expected.len().saturating_sub(checked - missing);
    println!("checked={checked} mismatches={mismatches} missing={missing} unshaped={unshaped}");
    let (mut relations, mut relation_mismatches) = (0, 0);
    for (sub, sup, result) in subtype_all(&mut builder, &corpus) {
        relations += 1;
        if expected_subtypes.get(&(sub.clone(), sup.clone())) != Some(&result) {
            relation_mismatches += 1;
            if relation_mismatches <= 10 {
                eprintln!("subtype mismatch {sub} <: {sup} = {result}");
            }
        }
    }
    let relation_missing = expected_subtypes.len().saturating_sub(relations);
    println!("relations={relations} mismatches={relation_mismatches} unchecked={relation_missing}");

    let mut factory = builder.factory;
    let mut times = Vec::new();
    for _ in 0..passes {
        let start = Instant::now();
        let mut fresh = InterfaceBuilder::new(factory, implicitly_returns_nil);
        for &ty in corpus.values() {
            if folded(&fresh, ty) {
                fresh.with_fresh_caches(|own| {
                    let shape = own.shape(ty, &Config::default());
                    std::hint::black_box(render(shape, own).len());
                });
            } else {
                let shape = fresh.shape(ty, &Config::default());
                std::hint::black_box(render(shape, &mut fresh).len());
            }
        }
        std::hint::black_box(subtype_all(&mut fresh, &corpus).len());
        factory = fresh.factory;
        times.push(start.elapsed().as_secs_f64());
    }
    let best = times.iter().copied().fold(f64::INFINITY, f64::min);
    println!("rust shapes passes(s)={times:.3?} best={best:.3}");
    if mismatches > 0
        || missing > 0
        || unshaped > 0
        || relation_mismatches > 0
        || relation_missing > 0
    {
        std::process::exit(1);
    }
}

fn collect_definition(
    factory: &mut Factory<'_>,
    definition: &steep_rbs::definition::Definition,
    corpus: &mut BTreeMap<String, TypeId>,
) {
    for (_, method_types) in definition.method_types() {
        for method_type in method_types {
            let ty = factory.method_type(method_type);
            collect(&factory.steep, ty, corpus);
        }
    }
    for (_, _, variable) in definition.variable_types() {
        let ty = factory.ty(variable);
        collect(&factory.steep, ty, corpus);
    }
}

fn collect(steep: &Steep, ty: TypeId, corpus: &mut BTreeMap<String, TypeId>) {
    let k = &steep.k;
    let shaped = [
        k.name_instance,
        k.interface,
        k.singleton,
        k.literal,
        k.nil,
        k.tuple,
        k.record,
        k.proc,
        k.union,
        k.intersection,
        k.boolean,
    ];
    if shaped.contains(&steep.kind(ty)) {
        corpus.entry(render_type(steep, ty)).or_insert(ty);
    }
    for &kid in steep.kids(ty) {
        collect(steep, kid, corpus);
    }
}

fn render_type(steep: &Steep, ty: TypeId) -> String {
    let mut out = String::new();
    steep.canonical(ty, &mut out);
    out
}

/// A union, an intersection or bool, whose shape is built on a builder of its
/// own, as `steep_shapes.rb` does.
fn folded(builder: &InterfaceBuilder<'_>, ty: TypeId) -> bool {
    let steep = &builder.factory.steep;
    [steep.k.union, steep.k.intersection, steep.k.boolean].contains(&steep.kind(ty))
}

fn subtype_all(
    builder: &mut InterfaceBuilder<'_>,
    corpus: &BTreeMap<String, TypeId>,
) -> Vec<(String, String, String)> {
    let mut out = Vec::new();
    for &ty in corpus.values() {
        if builder.factory.steep.kind(ty) != builder.factory.steep.k.union {
            continue;
        }
        let members = builder.factory.steep.kids(ty).to_vec();
        for (i, &sub) in members.iter().enumerate() {
            for (j, &sup) in members.iter().enumerate() {
                if i == j {
                    continue;
                }
                let result = match builder.subtype(0, sub, sup) {
                    Ok(true) => "1",
                    Ok(false) => "0",
                    Err(_) => "!",
                };
                out.push((
                    render_type(&builder.factory.steep, sub),
                    render_type(&builder.factory.steep, sup),
                    result.to_string(),
                ));
            }
        }
    }
    out
}

fn render(shape: Res<Option<Shape>>, builder: &mut InterfaceBuilder<'_>) -> String {
    let shape = match shape {
        Err(_) => return "!".to_string(),
        Ok(None) => return "-".to_string(),
        Ok(Some(shape)) => shape,
    };
    let Ok(rendered) = render_shape(&shape, builder) else {
        return "!".to_string();
    };
    rendered
}

fn render_shape(shape: &Shape, builder: &mut InterfaceBuilder<'_>) -> Res<String> {
    let mut out = format!(
        "type:{} private:{}\n",
        render_type(&builder.factory.steep, shape.ty),
        if shape.private { 1 } else { 0 }
    );
    let mut names = builder.method_names(&shape.methods)?;
    names.sort();
    for name in names {
        let Some(entry) = builder.entry(&shape.methods, &name)? else {
            continue;
        };
        out.push_str(&name);
        out.push('=');
        out.push(if entry.private { '1' } else { '0' });
        out.push('|');
        for overload in entry.overloads.iter() {
            builder
                .factory
                .steep
                .canonical(overload.method_type, &mut out);
            out.push('@');
            let mut defs: Vec<String> = overload
                .defs
                .iter()
                .map(|def| {
                    format!(
                        "{}>{}",
                        def.defined_in,
                        def.implemented_in.as_deref().unwrap_or("-")
                    )
                })
                .collect();
            defs.sort();
            defs.dedup();
            out.push_str(&defs.join(","));
            out.push(';');
        }
        out.push('\n');
    }
    Ok(out)
}

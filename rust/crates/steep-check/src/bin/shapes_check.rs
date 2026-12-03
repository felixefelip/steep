//! Builds, with `Interface::Builder`, the shape of every type
//! `scripts/steep_shapes.rb` shapes — each class instance, interface,
//! singleton, literal, nil, tuple, record and proc the converted definitions
//! hold, and each class and interface applied to `untyped` — and checks each
//! one's canonical text against it; then times building them all.
//!
//! usage: shapes_check <files.tsv> <shapes.tsv> [passes] [implicitly_returns_nil: 1|0] [canonical type to print]

use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::time::Instant;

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
    let expected: HashMap<String, (u32, usize)> = oracle
        .lines()
        .map(|line| {
            let f: Vec<&str> = line.split('\t').collect();
            (
                f[1].to_string(),
                (f[2].parse().unwrap(), f[3].parse().unwrap()),
            )
        })
        .collect();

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
        let rendered = render(
            builder.shape(ty, &Config::default()),
            &mut builder.factory.steep,
        );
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

    let mut factory = builder.factory;
    let mut times = Vec::new();
    for _ in 0..passes {
        let start = Instant::now();
        let mut fresh = InterfaceBuilder::new(factory, implicitly_returns_nil);
        for &ty in corpus.values() {
            let shape = fresh.shape(ty, &Config::default());
            std::hint::black_box(render(shape, &mut fresh.factory.steep).len());
        }
        factory = fresh.factory;
        times.push(start.elapsed().as_secs_f64());
    }
    let best = times.iter().copied().fold(f64::INFINITY, f64::min);
    println!("rust shapes passes(s)={times:.3?} best={best:.3}");
    if mismatches > 0 || missing > 0 || unshaped > 0 {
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

fn render(shape: Res<Option<Shape>>, steep: &mut Steep) -> String {
    let shape = match shape {
        Err(_) => return "!".to_string(),
        Ok(None) => return "-".to_string(),
        Ok(Some(shape)) => shape,
    };
    let mut out = format!(
        "type:{} private:{}\n",
        render_type(steep, shape.ty),
        if shape.private { 1 } else { 0 }
    );
    let mut names = shape.methods.names().to_vec();
    names.sort();
    for name in names {
        let Some(entry) = shape.methods.get(&name, steep) else {
            continue;
        };
        out.push_str(&name);
        out.push('=');
        out.push(if entry.private { '1' } else { '0' });
        out.push('|');
        for overload in entry.overloads.iter() {
            steep.canonical(overload.method_type, &mut out);
            out.push('@');
            let defs: Vec<String> = overload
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
            out.push_str(&defs.join(","));
            out.push(';');
        }
        out.push('\n');
    }
    out
}

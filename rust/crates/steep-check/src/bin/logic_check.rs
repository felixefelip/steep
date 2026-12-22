//! Replays every `LogicTypeInterpreter#eval` call `scripts/steep_logic.rb`
//! recorded, in the same environment, and checks the truthy and falsy
//! results of each against Ruby's; then times the replay.
//!
//! usage: logic_check <files.tsv> <logic.txt> [passes] [query number to print]
//! files.tsv is any listing whose first column is the environment's files in
//! load order (`RESOLVE=1 canonical_signatures.rb` writes one).

use std::fs;
use std::time::Instant;
use steep_types::collections::{HashMap, HashSet};

use steep_check::builder::{Builder as InterfaceBuilder, Config};
use steep_check::differential;
use steep_check::factory::Factory;
use steep_check::logic::{Call, Interpreter, Outcome, Typing};
use steep_check::record::{fields, preorder, unescape, Records};
use steep_check::type_env::Env;
use steep_rbs::definition::Builder;
use steep_syntax::Tree;
use steep_types::Types;

/// One recorded query, as text: the lines going in and the lines Ruby's
/// results rendered to.
struct Query {
    number: usize,
    path: String,
    self_type: String,
    logic: Vec<(String, String, Vec<String>)>,
    tree: String,
    config: Vec<String>,
    bounds: Vec<(String, String)>,
    types: Vec<(usize, String)>,
    calls: Vec<(usize, String, String, Vec<String>)>,
    env: Vec<String>,
    expected: String,
}

fn read_queries(text: &str) -> (bool, bool, Vec<Query>) {
    let mut lines = text.lines();
    let header: Vec<&str> = lines.next().expect("header").split(' ').collect();
    let flags = (header[1] == "1", header[2] == "1");
    let mut queries = Vec::new();
    let mut current: Option<Query> = None;
    let mut section = "";
    for line in lines {
        if let Some(path) = line.strip_prefix("Q ! ") {
            current = Some(Query {
                number: queries.len(),
                path: path.to_string(),
                self_type: "!".to_string(),
                logic: Vec::new(),
                tree: String::new(),
                config: Vec::new(),
                bounds: Vec::new(),
                types: Vec::new(),
                calls: Vec::new(),
                env: Vec::new(),
                expected: String::new(),
            });
            continue;
        }
        if let Some(rest) = line.strip_prefix("Q ") {
            let (self_type, path) = match fields(rest).as_slice() {
                [self_type, ..] => (
                    self_type.to_string(),
                    rest[self_type.len() + 1..].to_string(),
                ),
                _ => panic!("query line"),
            };
            current = Some(Query {
                number: queries.len(),
                path,
                self_type,
                logic: Vec::new(),
                tree: String::new(),
                config: Vec::new(),
                bounds: Vec::new(),
                types: Vec::new(),
                calls: Vec::new(),
                env: Vec::new(),
                expected: String::new(),
            });
            section = "";
            continue;
        }
        let query = current.as_mut().expect("a query");
        if line == "." {
            queries.push(current.take().unwrap());
            continue;
        }
        let f = fields(line);
        match f[0] {
            "V" => {
                query
                    .logic
                    .push((f[1].to_string(), f[2].to_string(), Vec::new()));
                section = "V";
            }
            "G" => query.tree = line[2..].to_string(),
            "C" => query.config = f[1..].iter().map(|s| s.to_string()).collect(),
            "B" => query.bounds.push((f[1].to_string(), f[2].to_string())),
            "T" => query.types.push((f[1].parse().unwrap(), f[2].to_string())),
            "M" => query.calls.push((
                f[1].parse().unwrap(),
                unescape(f[2]),
                f[3].to_string(),
                f[4..].iter().map(|s| s.to_string()).collect(),
            )),
            "E" => section = "E",
            "R" => {
                section = "R";
                query.expected.push_str(line);
                query.expected.push('\n');
            }
            _ => match section {
                "V" => query.logic.last_mut().unwrap().2.push(line.to_string()),
                "E" => query.env.push(line.to_string()),
                "R" => {
                    query.expected.push_str(line);
                    query.expected.push('\n');
                }
                _ => panic!("unexpected line {line}"),
            },
        }
    }
    (flags.0, flags.1, queries)
}

fn render(r: &Records, results: &(Outcome, Outcome)) -> String {
    let mut out = String::new();
    for (role, result) in [("truthy", &results.0), ("falsy", &results.1)] {
        out.push_str(&format!("R {role} "));
        r.render_type(result.ty, &mut out);
        out.push_str(if result.unreachable { " 1\n" } else { " 0\n" });
        r.render_env(&result.env, &mut out);
    }
    out
}

/// Replays one query: `Ok` with the rendered results, or the error the
/// replay stopped at.
fn replay(
    builder: &mut InterfaceBuilder<'_>,
    query: &Query,
    underscore_casts: bool,
    eval_time: &mut f64,
) -> Result<String, String> {
    let mut r = Records {
        builder,
        prefix: format!("q{}:", query.number),
        logic_types: HashSet::default(),
        logic_base: 0,
        logic_order: Default::default(),
    };
    let tree = Tree::parse_canonical(&query.tree)?;
    let mut nodes = Vec::new();
    preorder(&tree, &mut nodes);

    let mut envs_by_id: HashMap<String, (Env, Env)> = HashMap::default();
    let mut pending: HashMap<String, Env> = HashMap::default();
    for (id, role, lines) in &query.logic {
        let env = r.env(lines);
        let id = format!("{}{id}", r.prefix);
        if role == "truthy" {
            pending.insert(id, env);
        } else {
            let truthy = pending.remove(&id).expect("truthy env first");
            envs_by_id.insert(id, (truthy, env));
        }
    }

    let mut typing = Typing::default();
    for (index, text) in &query.types {
        let ty = r.ty(text);
        typing.types.insert(nodes[*index] as *const Tree, ty);
    }
    for (index, method, ret, decls) in &query.calls {
        let call = Call {
            method_name: method.clone(),
            return_type: r.ty(ret),
            decls: decls.iter().map(|d| r.ty(d)).collect(),
            decl_names: Vec::new(),
        };
        typing.calls.insert(nodes[*index] as *const Tree, call);
    }
    let mut config = Config {
        self_type: r.optional(&query.config[0]),
        instance_type: r.optional(&query.config[1]),
        class_type: r.optional(&query.config[2]),
        variable_bounds: HashMap::default(),
    };
    for (name, bound) in &query.bounds {
        if let Some(bound) = r.optional(bound) {
            let name = r.builder.factory.steep.types.symbol(name);
            config.variable_bounds.insert(name, bound);
        }
    }
    let self_type = r.optional(&query.self_type);
    let env = r.env(&query.env);

    let empty_postconditions = steep_check::postconditions::Store::default();
    let mut logic_envs = HashMap::default();
    for &ty in &r.logic_types {
        let steep = &r.builder.factory.steep;
        let id = steep.types.text(steep.atom(ty)).to_string();
        logic_envs.insert(
            ty,
            envs_by_id
                .get(&id)
                .cloned()
                .ok_or("an unrecorded Logic::Env")?,
        );
    }

    let results = {
        let mut interpreter = Interpreter {
            builder: &mut *r.builder,
            typing: &typing,
            config: &config,
            underscore_casts,
            self_type,
            logic_envs: &logic_envs,
            postconditions: &empty_postconditions,
        };
        let start = Instant::now();
        let results = interpreter.eval(&env, &tree);
        *eval_time += start.elapsed().as_secs_f64();
        results?
    };
    Ok(render(&r, &results))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let passes: usize = args.get(3).map(|p| p.parse().expect("passes")).unwrap_or(1);
    let print: Option<usize> = args.get(4).map(|n| n.parse().expect("query number"));
    let (underscore_casts, implicitly_returns_nil, queries) =
        read_queries(&fs::read_to_string(&args[2]).expect("logic oracle"));

    let mut types = Types::new();
    let entries = differential::entries(&args[1], &mut types);
    let mut builder = InterfaceBuilder::new(
        Factory::new(Builder::new(&entries, &mut types)),
        implicitly_returns_nil,
    );
    let (mut checked, mut mismatches, mut skipped) = (0, 0, 0);
    for query in &queries {
        if query.self_type == "!" {
            skipped += 1;
            continue;
        }
        let got = replay(&mut builder, query, underscore_casts, &mut 0.0);
        if print == Some(query.number) {
            println!("{}\n--- ruby\n{}--- rust", query.tree, query.expected);
            match &got {
                Ok(text) => print!("{text}"),
                Err(error) => println!("error: {error}"),
            }
        }
        checked += 1;
        if got.as_deref() != Ok(query.expected.as_str()) {
            mismatches += 1;
            if mismatches <= 15 {
                let reason = got.err().unwrap_or_default();
                eprintln!("mismatch #{} {} {reason}", query.number, query.path);
            }
        }
    }
    println!("checked={checked} mismatches={mismatches} skipped (fork types)={skipped}");

    let mut times = Vec::new();
    for _ in 0..passes {
        let mut types = Types::new();
        let entries = differential::entries(&args[1], &mut types);
        let mut fresh = InterfaceBuilder::new(
            Factory::new(Builder::new(&entries, &mut types)),
            implicitly_returns_nil,
        );
        let mut eval_time = 0.0;
        for query in queries.iter().filter(|q| q.self_type != "!") {
            std::hint::black_box(
                replay(&mut fresh, query, underscore_casts, &mut eval_time).is_ok(),
            );
        }
        times.push(eval_time);
    }
    println!("rust eval passes(s)={times:.3?}");
    if mismatches > 0 {
        std::process::exit(1);
    }
}

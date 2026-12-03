//! Replays every `LogicTypeInterpreter#eval` call `scripts/steep_logic.rb`
//! recorded, in the same environment, and checks the truthy and falsy
//! results of each against Ruby's; then times the replay.
//!
//! usage: logic_check <files.tsv> <logic.txt> [passes] [query number to print]
//! files.tsv is any listing whose first column is the environment's files in
//! load order (`RESOLVE=1 canonical_signatures.rb` writes one).

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::rc::Rc;
use std::time::Instant;

use steep_check::builder::{Builder as InterfaceBuilder, Config};
use steep_check::differential;
use steep_check::factory::Factory;
use steep_check::logic::{Call, Interpreter, Outcome, Typing};
use steep_check::type_env::{Env, PureCall, TypeEnv};
use steep_rbs::definition::Builder;
use steep_syntax::{Child, Tree};
use steep_types::{TypeId, Types};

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

/// The inverse of `Canon.escape`.
fn unescape(text: &str) -> String {
    let mut out = String::new();
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        out.push(match chars.next() {
            Some('n') => '\n',
            Some('t') => '\t',
            Some('s') => ' ',
            Some('c') => ',',
            Some('q') => '?',
            Some(other) => other,
            None => '\\',
        });
    }
    out
}

/// Splits a line into fields, keeping each parenthesized type or tree whole.
fn fields(line: &str) -> Vec<&str> {
    let bytes = line.as_bytes();
    let mut out = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        let start = at;
        let mut depth = 0i32;
        while at < bytes.len() {
            match bytes[at] {
                b'\\' => at += 1,
                b'(' => depth += 1,
                b')' => depth -= 1,
                b' ' if depth == 0 => break,
                _ => {}
            }
            at += 1;
        }
        out.push(&line[start..at.min(bytes.len())]);
        at += 1;
    }
    out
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
            "N" => {
                query
                    .logic
                    .push((f[1].to_string(), f[2].to_string(), Vec::new()));
                section = "N";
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
                "N" => query.logic.last_mut().unwrap().2.push(line.to_string()),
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

struct Replay<'b, 'a> {
    builder: &'b mut InterfaceBuilder<'a>,
    prefix: String,
    logic_types: HashSet<TypeId>,
}

impl Replay<'_, '_> {
    fn ty(&mut self, text: &str) -> TypeId {
        let text = text.replace("(Logic::Env ", &format!("(Logic::Env {}", self.prefix));
        let steep = &mut self.builder.factory.steep;
        let id = steep.types.parse_canonical(&text).expect("type");
        if text.contains("(Logic::Env ") {
            let logic = steep.k.logic_env;
            let mut stack = vec![id];
            while let Some(t) = stack.pop() {
                if steep.kind(t) == logic {
                    self.logic_types.insert(t);
                }
                stack.extend(steep.kids(t).iter().copied());
            }
        }
        id
    }

    fn optional(&mut self, text: &str) -> Option<TypeId> {
        (text != "-").then(|| self.ty(text))
    }

    fn env(&mut self, lines: &[String]) -> Env {
        let mut env = TypeEnv::default();
        let mut declared = BTreeMap::new();
        for line in lines {
            let f = fields(line);
            match f[0] {
                "L" => {
                    let enforced = self.optional(f[3]);
                    env.locals
                        .insert(f[1].to_string(), (self.ty(f[2]), enforced));
                }
                "I" => {
                    env.ivars.insert(f[1].to_string(), self.ty(f[2]));
                }
                "D" => {
                    declared.insert(f[1].to_string(), self.ty(f[2]));
                }
                "P" => {
                    let node = Tree::parse_canonical(f[1]).expect("pure call node");
                    let ty = self.optional(f[3]);
                    env.pure_calls.push(PureCall {
                        node: Rc::new(node),
                        return_type: self.ty(f[2]),
                        ty,
                    });
                }
                "S" => env.refined_self = Some(self.ty(f[1])),
                "X" => {
                    for state in line[2..].split(';') {
                        let brace = state.find('{').expect("class state");
                        env.class_states
                            .insert(state[..brace].to_string(), state[brace..].to_string());
                    }
                }
                other => panic!("unexpected env line {other}"),
            }
        }
        env.declared_ivars = Rc::new(declared);
        Rc::new(env)
    }

    fn render_type(&self, ty: TypeId, out: &mut String) {
        let mut text = String::new();
        self.builder.factory.steep.canonical(ty, &mut text);
        out.push_str(&text.replace(&format!("(Logic::Env {}", self.prefix), "(Logic::Env "));
    }

    fn render_env(&self, env: &TypeEnv, out: &mut String) {
        let ty = |t: TypeId| {
            let mut s = String::new();
            self.render_type(t, &mut s);
            s
        };
        for (name, (t, enforced)) in &env.locals {
            out.push_str(&format!(
                "L {name} {} {}\n",
                ty(*t),
                enforced.map_or("-".to_string(), ty)
            ));
        }
        for (name, t) in &env.ivars {
            out.push_str(&format!("I {name} {}\n", ty(*t)));
        }
        for (name, t) in env.declared_ivars.iter() {
            out.push_str(&format!("D {name} {}\n", ty(*t)));
        }
        let mut pure: Vec<String> = env
            .pure_calls
            .iter()
            .map(|call| {
                let mut node = Vec::new();
                call.node.render(&mut node);
                format!(
                    "P {} {} {}",
                    String::from_utf8_lossy(&node),
                    ty(call.return_type),
                    call.ty.map_or("-".to_string(), ty)
                )
            })
            .collect();
        pure.sort();
        for line in pure {
            out.push_str(&line);
            out.push('\n');
        }
        if let Some(refined) = env.refined_self {
            out.push_str(&format!("S {}\n", ty(refined)));
        }
        if !env.class_states.is_empty() {
            let states: Vec<String> = env
                .class_states
                .iter()
                .map(|(name, ivars)| format!("{name}{ivars}"))
                .collect();
            out.push_str(&format!("X {}\n", states.join(";")));
        }
    }

    fn render(&self, results: &(Outcome, Outcome)) -> String {
        let mut out = String::new();
        for (role, result) in [("truthy", &results.0), ("falsy", &results.1)] {
            out.push_str(&format!("R {role} "));
            self.render_type(result.ty, &mut out);
            out.push_str(if result.unreachable { " 1\n" } else { " 0\n" });
            self.render_env(&result.env, &mut out);
        }
        out
    }
}

fn preorder<'t>(tree: &'t Tree, out: &mut Vec<&'t Tree>) {
    out.push(tree);
    for child in &tree.children {
        if let Child::Node(child) = child {
            preorder(child, out);
        }
    }
}

/// Replays one query: `Ok` with the rendered results, or the error the
/// replay stopped at.
fn replay(
    builder: &mut InterfaceBuilder<'_>,
    query: &Query,
    underscore_casts: bool,
    eval_time: &mut f64,
) -> Result<String, String> {
    let mut r = Replay {
        builder,
        prefix: format!("q{}:", query.number),
        logic_types: HashSet::new(),
    };
    let tree = Tree::parse_canonical(&query.tree)?;
    let mut nodes = Vec::new();
    preorder(&tree, &mut nodes);

    let mut envs_by_id: HashMap<String, (Env, Env)> = HashMap::new();
    let mut pending: HashMap<String, Env> = HashMap::new();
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
        };
        typing.calls.insert(nodes[*index] as *const Tree, call);
    }
    let mut config = Config {
        self_type: r.optional(&query.config[0]),
        instance_type: r.optional(&query.config[1]),
        class_type: r.optional(&query.config[2]),
        variable_bounds: HashMap::new(),
    };
    for (name, bound) in &query.bounds {
        if let Some(bound) = r.optional(bound) {
            let name = r.builder.factory.steep.types.symbol(name);
            config.variable_bounds.insert(name, bound);
        }
    }
    let self_type = r.optional(&query.self_type);
    let env = r.env(&query.env);

    let mut logic_envs = HashMap::new();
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
        };
        let start = Instant::now();
        let results = interpreter.eval(&env, &tree);
        *eval_time += start.elapsed().as_secs_f64();
        results?
    };
    Ok(r.render(&results))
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

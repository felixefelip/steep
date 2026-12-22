//! What the record/replay oracles' binaries share (`logic_check`,
//! `construction_check`): reading a record's lines back into types, trees and
//! envs, and writing envs as `rust/scripts/env_canon.rb` does.

use std::rc::Rc;
use steep_types::collections::HashSet;

use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::builder::Builder;
use crate::type_env::{Env, PureCall, TypeEnv};

/// The inverse of `Canon.escape`.
pub fn unescape(text: &str) -> String {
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
pub fn fields(line: &str) -> Vec<&str> {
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

/// Reads a record's types and envs into one builder's store. A `Logic::Env`
/// id is prefixed with the record's own, since every record numbers its own.
pub struct Records<'b, 'a> {
    pub builder: &'b mut Builder<'a>,
    pub prefix: String,
    pub logic_types: HashSet<TypeId>,
    /// The `Logic::Env`s a record numbered before the call's output, and
    /// the indices (`r:<index>`) of those the replay made, in the order the
    /// output first names them.
    pub logic_base: usize,
    pub logic_order: std::cell::RefCell<Vec<usize>>,
}

impl Records<'_, '_> {
    pub fn ty(&mut self, text: &str) -> TypeId {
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

    pub fn optional(&mut self, text: &str) -> Option<TypeId> {
        (text != "-").then(|| self.ty(text))
    }

    pub fn env(&mut self, lines: &[String]) -> Env {
        let mut env = TypeEnv::default();
        let mut declared = indexmap::IndexMap::new();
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
                    let receiver_type = f.get(4).map(|t| self.ty(t));
                    env.pure_calls.push(PureCall {
                        node: Rc::new(node),
                        return_type: self.ty(f[2]),
                        ty,
                        receiver_type,
                        reach: None,
                    });
                }
                "S" => env.refined_self = Some(self.ty(f[1])),
                "Z" => {
                    env.constant_types.insert(f[1].to_string(), self.ty(f[2]));
                }
                "X" => {
                    for (name, ivars) in class_states(&unescape(&line[2..])) {
                        let ivars = ivars
                            .into_iter()
                            .map(|(ivar, t)| (ivar, self.ty(&t)))
                            .collect();
                        env.class_states.insert(name, ivars);
                    }
                }
                other => panic!("unexpected env line {other}"),
            }
        }
        env.declared_ivars = Rc::new(declared);
        Rc::new(env)
    }

    pub fn render_type(&self, ty: TypeId, out: &mut String) {
        let mut text = String::new();
        self.builder.factory.steep.canonical(ty, &mut text);
        let text = text.replace(&format!("(Logic::Env {}", self.prefix), "(Logic::Env ");
        const MADE: &str = "(Logic::Env r:";
        let mut rest = text.as_str();
        while let Some(at) = rest.find(MADE) {
            out.push_str(&rest[..at]);
            rest = &rest[at + MADE.len()..];
            let digits = rest
                .find(|c: char| !c.is_ascii_digit())
                .unwrap_or(rest.len());
            let index: usize = rest[..digits].parse().expect("a made Logic::Env");
            rest = &rest[digits..];
            let mut order = self.logic_order.borrow_mut();
            let position = match order.iter().position(|&i| i == index) {
                Some(position) => position,
                None => {
                    order.push(index);
                    order.len() - 1
                }
            };
            out.push_str(&format!("(Logic::Env {}", self.logic_base + position));
        }
        out.push_str(rest);
    }

    pub fn render_env(&self, env: &TypeEnv, out: &mut String) {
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
        for (name, t) in by_name(env.ivars.iter()) {
            out.push_str(&format!("I {name} {}\n", ty(*t)));
        }
        for (name, t) in by_name(env.declared_ivars.iter()) {
            out.push_str(&format!("D {name} {}\n", ty(*t)));
        }
        let mut pure: Vec<String> = env
            .pure_calls
            .iter()
            .map(|call| {
                let mut node = Vec::new();
                call.node.render(&mut node);
                let mut line = format!(
                    "P {} {} {}",
                    String::from_utf8_lossy(&node),
                    ty(call.return_type),
                    call.ty.map_or("-".to_string(), ty)
                );
                if let Some(receiver) = call.receiver_type {
                    line.push(' ');
                    line.push_str(&ty(receiver));
                }
                line
            })
            .collect();
        pure.sort();
        for line in pure {
            out.push_str(&line);
            out.push('\n');
        }
        for (name, t) in &env.constant_types {
            out.push_str(&format!("Z {name} {}\n", ty(*t)));
        }
        if let Some(refined) = env.refined_self {
            out.push_str(&format!("S {}\n", ty(refined)));
        }
        if !env.class_states.is_empty() {
            let states: Vec<String> = by_name(env.class_states.iter())
                .into_iter()
                .map(|(name, ivars)| {
                    let ivars: Vec<String> = by_name(ivars.iter().map(|(ivar, t)| (ivar, t)))
                        .into_iter()
                        .map(|(ivar, t)| format!("{ivar}:{}", ty(*t)))
                        .collect();
                    format!("{name}{{{}}}", ivars.join(","))
                })
                .collect();
            let text = crate::construction::escape(states.join(";").as_bytes());
            out.push_str(&format!("X {text}\n"));
        }
    }
}

/// Entries sorted by name, as the recorder writes an env.
fn by_name<'e, V>(entries: impl Iterator<Item = (&'e String, V)>) -> Vec<(&'e String, V)> {
    let mut sorted: Vec<(&String, V)> = entries.collect();
    sorted.sort_by(|a, b| a.0.cmp(b.0));
    sorted
}

/// `X` line's class states, unescaped: `Name{@a:(type),@b:(type)};…`, each
/// type a balanced, escaped parenthesized group.
fn class_states(text: &str) -> Vec<(String, Vec<(String, String)>)> {
    let bytes = text.as_bytes();
    let mut states = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        let brace = at + text[at..].find('{').expect("class state");
        let name = text[at..brace].to_string();
        at = brace + 1;
        let mut ivars = Vec::new();
        while bytes[at] != b'}' {
            let colon = at + text[at..].find(':').expect("ivar");
            let ivar = text[at..colon].to_string();
            let start = colon + 1;
            let mut depth = 0;
            let mut end = start;
            while end < bytes.len() {
                match bytes[end] {
                    b'\\' => end += 1,
                    b'(' => depth += 1,
                    b')' => {
                        depth -= 1;
                        if depth == 0 {
                            end += 1;
                            break;
                        }
                    }
                    _ => {}
                }
                end += 1;
            }
            ivars.push((ivar, text[start..end].to_string()));
            at = end;
            if bytes[at] == b',' {
                at += 1;
            }
        }
        states.push((name, ivars));
        at += 1;
        if at < bytes.len() && bytes[at] == b';' {
            at += 1;
        }
    }
    states
}

pub fn preorder<'t>(tree: &'t Tree, out: &mut Vec<&'t Tree>) {
    out.push(tree);
    for child in &tree.children {
        if let Child::Node(child) = child {
            preorder(child, out);
        }
    }
}

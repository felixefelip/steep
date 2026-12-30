//! `Specializations::Writer`: the sidecar a run leaves, as `YAML.dump`
//! writes its payload.

use std::collections::BTreeMap;

use super::{Output, WrittenClasses};
use crate::postconditions::Raw;
use crate::yaml_emit::{self, Value};

const UNTYPED: &str = "untyped";

impl Output {
    fn is_empty(&self) -> bool {
        self.methods.is_empty()
            && self.declarations.is_empty()
            && self.selves.is_empty()
            && self.receivers.is_empty()
            && self.exits.is_empty()
            && self.loaded.is_empty()
            && self.entering.is_empty()
    }

    /// What one run over every target leaves, where each target has its own
    /// runner: a later target's entry replaces an earlier one's, as the
    /// Ruby runner's `merge!`s do, but a receiver read by two targets keeps
    /// what both typed it as, and one either could not type is `untyped`.
    pub fn absorb(&mut self, other: Output) {
        merge_entries(&mut self.methods, other.methods);
        merge_entries(&mut self.exits, other.exits);
        replace(&mut self.declarations, other.declarations);
        replace(&mut self.selves, other.selves);
        replace(&mut self.loaded, other.loaded);
        replace(&mut self.entering, other.entering);
        replace(&mut self.defined_methods, other.defined_methods);
        replace(&mut self.evals, other.evals);
        replace(&mut self.unrecorded_receivers, other.unrecorded_receivers);
        self.folds.absorb(other.folds);
        for (site, types) in other.receivers {
            match self.receivers.iter_mut().find(|(known, _)| *known == site) {
                Some((_, known)) if known.iter().any(|t| t == UNTYPED) => {}
                Some((_, known)) if types.iter().any(|t| t == UNTYPED) => *known = types,
                Some((_, known)) => {
                    for ty in types {
                        if !known.contains(&ty) {
                            known.push(ty);
                        }
                    }
                }
                None => self.receivers.push((site, types)),
            }
        }
    }
}

fn replace<T>(into: &mut Vec<(String, T)>, from: Vec<(String, T)>) {
    for (key, value) in from {
        match into.iter_mut().find(|(known, _)| *known == key) {
            Some((_, known)) => *known = value,
            None => into.push((key, value)),
        }
    }
}

fn merge_entries<T>(
    into: &mut Vec<(String, Vec<(String, T)>)>,
    from: Vec<(String, Vec<(String, T)>)>,
) {
    for (key, entries) in from {
        match into.iter_mut().find(|(known, _)| *known == key) {
            Some((_, known)) => replace(known, entries),
            None => into.push((key, entries)),
        }
    }
}

/// The sidecar's text, `None` where the run found nothing to write.
pub fn dump(output: &Output) -> Option<String> {
    if output.is_empty() {
        return None;
    }
    let mut payload = vec![
        (
            "version".into(),
            Value::Int(crate::specializations::SCHEMA_VERSION),
        ),
        ("methods".into(), by_key(&output.methods)),
    ];
    if !output.declarations.is_empty() {
        let declarations = sorted(&output.declarations)
            .map(|(key, text)| (key.as_str().into(), text.as_str().into()))
            .collect();
        payload.push(("declarations".into(), Value::Map(declarations)));
    }
    if !output.selves.is_empty() {
        let selves = sorted(&output.selves)
            .map(|(key, selves)| (key.as_str().into(), strings(selves.iter())))
            .collect();
        payload.push(("selves".into(), Value::Map(selves)));
    }
    if !output.receivers.is_empty() {
        let receivers = sorted(&output.receivers)
            .map(|(site, types)| {
                let mut types: Vec<&String> = types.iter().collect();
                types.sort();
                (site.as_str().into(), strings(types.into_iter()))
            })
            .collect();
        payload.push(("receivers".into(), Value::Map(receivers)));
    }
    if !output.exits.is_empty() {
        payload.push(("exits".into(), by_key(&output.exits)));
    }
    if !output.loaded.is_empty() {
        payload.push(("loaded".into(), classes(&output.loaded)));
    }
    if !output.entering.is_empty() {
        let entering = sorted(&output.entering)
            .map(|(path, states)| (path.as_str().into(), classes(states)))
            .collect();
        payload.push(("entering".into(), Value::Map(entering)));
    }
    Some(yaml_emit::dump(&Value::Map(payload)))
}

/// `HarvestedMethods.write`: the methods the run found defined, for the
/// generator that declares them; `None` where it found none.
pub fn dump_defined_methods(output: &Output) -> Option<String> {
    if output.defined_methods.is_empty() {
        return None;
    }
    let methods = sorted(&output.defined_methods)
        .map(|(key, [params, returns, block])| {
            let signature = Value::Map(vec![
                ("params".into(), params.as_str().into()),
                ("returns".into(), returns.as_str().into()),
                ("block".into(), block.as_str().into()),
            ]);
            (key.as_str().into(), signature)
        })
        .collect();
    Some(yaml_emit::dump(&Value::Map(vec![
        ("version".into(), Value::Int(1)),
        ("methods".into(), Value::Map(methods)),
    ])))
}

/// `Evals::Writer`: what each call site of a code-writing method writes
/// there, and the evals that folded at every one; `None` where no call site
/// writes any.
pub fn dump_string_evals(output: &Output, base_dir: &str) -> Option<String> {
    if output.evals.is_empty() {
        return None;
    }
    let call_sites = sorted(&output.evals)
        .map(|(site, chunks)| {
            let entries = chunks.iter().map(chunk_entry).collect();
            (site.as_str().into(), Value::Seq(entries))
        })
        .collect();
    let folded = output
        .folds
        .sites(base_dir)
        .into_iter()
        .map(Value::from)
        .collect();
    Some(yaml_emit::dump(&Value::Map(vec![
        (
            "version".into(),
            Value::Int(crate::evals_folds::SCHEMA_VERSION),
        ),
        ("call_sites".into(), Value::Map(call_sites)),
        ("folded".into(), Value::Seq(folded)),
    ])))
}

/// `Writer#entry`: a chunk on the caller's own class stays a bare string.
fn chunk_entry(chunk: &Option<crate::evals::Chunk>) -> Value {
    let Some(chunk) = chunk else {
        return Value::Nil;
    };
    let Some(target) = &chunk.target else {
        return chunk.source.as_str().into();
    };
    let mut entry = vec![
        ("source".into(), chunk.source.as_str().into()),
        ("target".into(), target.as_str().into()),
    ];
    if let Some(kind) = chunk.kind {
        entry.push(("kind".into(), kind.into()));
    }
    Value::Map(entry)
}

fn sorted<T>(pairs: &[(String, T)]) -> impl Iterator<Item = &(String, T)> {
    let by_key: BTreeMap<&str, &(String, T)> =
        pairs.iter().map(|pair| (pair.0.as_str(), pair)).collect();
    by_key.into_values()
}

fn strings<'s>(texts: impl Iterator<Item = &'s String>) -> Value {
    Value::Seq(texts.map(|text| text.as_str().into()).collect())
}

/// Each key's entries, both sorted by key.
fn by_key(entries: &[(String, Vec<(String, Raw)>)]) -> Value {
    Value::Map(
        sorted(entries)
            .map(|(key, entries)| {
                (
                    key.as_str().into(),
                    Value::Map(sorted(entries).map(pair).collect()),
                )
            })
            .collect(),
    )
}

/// Each class's ivars, the classes sorted and the ivars as they were left.
fn classes(states: &WrittenClasses) -> Value {
    Value::Map(
        sorted(states)
            .map(|(name, ivars)| {
                (
                    name.as_str().into(),
                    Value::Map(ivars.iter().map(pair).collect()),
                )
            })
            .collect(),
    )
}

fn pair((key, raw): &(String, Raw)) -> (Value, Value) {
    (key.as_str().into(), value(raw))
}

fn value(raw: &Raw) -> Value {
    match raw {
        Raw::Str(text) | Raw::Other(text) => text.as_str().into(),
        Raw::Int(n) => Value::Int(*n),
        Raw::Bool(b) => Value::Bool(*b),
        Raw::Array(items) => Value::Seq(items.iter().map(value).collect()),
        Raw::Hash(pairs) => Value::Map(pairs.iter().map(|(k, v)| (value(k), value(v))).collect()),
        Raw::Nil => unreachable!("the sidecar spells no value as nil"),
    }
}

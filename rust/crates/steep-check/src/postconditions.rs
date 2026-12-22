//! `Steep::Postconditions::Store`: the conditional postconditions, method
//! effects and entry facts the `.steep_postconditions.yml` sidecars under
//! `sig/` declare, merged as `Postconditions.load` merges them. Type strings
//! are kept as written; a reader parses them where it applies them.

use std::collections::{BTreeMap, BTreeSet};
use steep_types::collections::HashMap;

/// `DEFAULT_SIDECAR_GLOB`, as a suffix under `sig/`.
pub const SIDECAR_NAME: &str = ".steep_postconditions.yml";

/// A value `YAML.safe_load` answers.
#[derive(Clone, Debug, PartialEq)]
pub enum Raw {
    Str(String),
    Int(i64),
    Bool(bool),
    Nil,
    Array(Vec<Raw>),
    Hash(Vec<(Raw, Raw)>),
    /// Any other scalar: a float, a date.
    Other(String),
}

impl Raw {
    /// `hash[key]` for a string key; `Nil` where absent or not a hash.
    pub fn get(&self, key: &str) -> &Raw {
        match self {
            Raw::Hash(pairs) => pairs
                .iter()
                .find(|(k, _)| matches!(k, Raw::Str(s) if s == key))
                .map_or(&Raw::Nil, |(_, v)| v),
            _ => &Raw::Nil,
        }
    }

    pub fn str(&self) -> Option<&str> {
        match self {
            Raw::Str(s) => Some(s),
            _ => None,
        }
    }

    fn truthy(&self) -> bool {
        !matches!(self, Raw::Nil | Raw::Bool(false))
    }

    /// `to_s` of a class name.
    pub fn to_s(&self) -> Option<String> {
        match self {
            Raw::Str(s) => Some(s.clone()),
            Raw::Int(i) => Some(i.to_string()),
            Raw::Bool(b) => Some(b.to_string()),
            Raw::Other(s) => Some(s.clone()),
            _ => None,
        }
    }

    pub fn pairs(&self) -> &[(Raw, Raw)] {
        match self {
            Raw::Hash(pairs) => pairs,
            _ => &[],
        }
    }

    fn items(&self) -> Option<&[Raw]> {
        match self {
            Raw::Array(items) => Some(items),
            _ => None,
        }
    }
}

/// How `RBS::Parser.parse_type` takes a string: a type, no tokens at all
/// (nil), or an error.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Parsed {
    Type,
    Empty,
    Error,
}

/// `[ivar or attribute, type string]` in the order the sidecar writes them.
pub type Typed = Vec<(String, String)>;

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Branch {
    pub self_type: Option<String>,
    /// `[through, as]`.
    pub via_receivers: Vec<(String, String)>,
    pub ivars: Typed,
    pub drops: Vec<String>,
    pub returns_establishes: Vec<String>,
    pub const_establishes: Typed,
    pub param_establishes: BTreeMap<i64, Typed>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Gated {
    pub gate_ivar: String,
    pub type_string: String,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Entry {
    pub class_name: String,
    pub method_name: String,
    pub when_true: Option<Branch>,
    pub when_false: Option<Branch>,
    pub unconditional: Option<Branch>,
    /// In the order the sidecar lists them, without repeats.
    pub may_write_ivars: Vec<String>,
    pub returns_ivar: Option<String>,
    pub conditional_returns: Vec<(String, Gated)>,
    pub conditional_const_returns: Vec<(String, Gated)>,
    pub runs_block: bool,
}

/// What a fact table maps a name to: the type string, absent where it
/// holds no tokens (`parse_type` answered nil).
pub type Facts = Vec<(String, Option<String>)>;

#[derive(Clone, Debug, Default, PartialEq)]
pub struct EntryFacts {
    pub self_methods: Facts,
    pub consts: Facts,
    pub ivars: Facts,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ArgumentFacts {
    pub param_name: String,
    pub pattern: String,
    pub consts: Facts,
    pub ivars: Facts,
}

type Key = (String, String);

#[derive(Default)]
pub struct Store {
    /// In the order they were first read.
    pub entries: Vec<Entry>,
    index: HashMap<Key, usize>,
    pub method_entry_facts: Vec<(Key, EntryFacts)>,
    pub argument_entry_facts: Vec<(Key, Vec<ArgumentFacts>)>,
    pub unreached_definitions: BTreeSet<String>,
    pub conditional_definitions: BTreeSet<String>,
    may_write: BTreeMap<String, BTreeMap<String, BTreeSet<String>>>,
}

fn relative(name: &str) -> &str {
    name.strip_prefix("::").unwrap_or(name)
}

impl Store {
    /// `Postconditions.load` of the sidecars, each already read, in the
    /// order of their sorted paths.
    pub fn load(files: &[Raw], parse: &mut dyn FnMut(&str) -> Parsed) -> Store {
        let mut store = Store::default();
        for raw in files {
            if !raw.truthy() {
                continue;
            }
            let sub = Store::from_raw(raw, parse);
            for entry in sub.entries {
                let key = (entry.class_name.clone(), entry.method_name.clone());
                if store.index.contains_key(&key) {
                    continue;
                }
                store.index.insert(key, store.entries.len());
                store.entries.push(entry);
            }
            for (key, facts) in sub.method_entry_facts {
                if !store.method_entry_facts.iter().any(|(k, _)| *k == key) {
                    store.method_entry_facts.push((key, facts));
                }
            }
            for (key, rows) in sub.argument_entry_facts {
                match store
                    .argument_entry_facts
                    .iter_mut()
                    .find(|(k, _)| *k == key)
                {
                    Some((_, known)) => known.extend(rows),
                    None => store.argument_entry_facts.push((key, rows)),
                }
            }
            store
                .unreached_definitions
                .extend(sub.unreached_definitions);
            store
                .conditional_definitions
                .extend(sub.conditional_definitions);
        }
        store.index_may_write();
        store
    }

    /// `Store.from_hash`: one sidecar.
    fn from_raw(raw: &Raw, parse: &mut dyn FnMut(&str) -> Parsed) -> Store {
        let mut store = Store::default();
        for row in raw.get("postconditions").items().unwrap_or(&[]) {
            let Some(entry) = Entry::parse(row, parse) else {
                continue;
            };
            let key = (entry.class_name.clone(), entry.method_name.clone());
            if store.index.contains_key(&key) {
                continue;
            }
            store.index.insert(key, store.entries.len());
            store.entries.push(entry);
        }
        for row in raw.get("method_entry_facts").items().unwrap_or(&[]) {
            let (klass, method) = (row.get("class"), row.get("method"));
            if !klass.truthy() || !method.truthy() {
                continue;
            }
            let (Some(klass), Some(method)) = (klass.to_s(), method.str()) else {
                continue;
            };
            let facts = EntryFacts {
                self_methods: fact_types(row.get("self_methods"), parse),
                consts: fact_types(row.get("consts"), parse),
                ivars: fact_types(row.get("ivars"), parse),
            };
            if facts.self_methods.is_empty() && facts.consts.is_empty() && facts.ivars.is_empty() {
                continue;
            }
            let key = (klass, method.to_string());
            match store.method_entry_facts.iter_mut().find(|(k, _)| *k == key) {
                Some((_, known)) => *known = facts,
                None => store.method_entry_facts.push((key, facts)),
            }
        }
        for row in raw.get("argument_entry_facts").items().unwrap_or(&[]) {
            let fields = ["class", "method", "param", "pattern"].map(|f| row.get(f));
            if !fields.iter().all(|f| f.truthy()) {
                continue;
            }
            let (Some(klass), Some(method), Some(param), Some(pattern)) = (
                fields[0].to_s(),
                fields[1].str(),
                fields[2].str(),
                fields[3].to_s(),
            ) else {
                continue;
            };
            let consts = fact_types(row.get("consts"), parse);
            let ivars = fact_types(row.get("ivars"), parse);
            if consts.is_empty() && ivars.is_empty() {
                continue;
            }
            let key = (klass, method.to_string());
            let facts = ArgumentFacts {
                param_name: param.to_string(),
                pattern,
                consts,
                ivars,
            };
            match store
                .argument_entry_facts
                .iter_mut()
                .find(|(k, _)| *k == key)
            {
                Some((_, known)) => known.push(facts),
                None => store.argument_entry_facts.push((key, vec![facts])),
            }
        }
        for (field, set) in [
            ("unreached_definitions", &mut store.unreached_definitions),
            (
                "conditional_definitions",
                &mut store.conditional_definitions,
            ),
        ] {
            for item in raw.get(field).items().unwrap_or(&[]) {
                if let Some(text) = item.str() {
                    set.insert(text.to_string());
                }
            }
        }
        store
    }

    fn index_may_write(&mut self) {
        for entry in &self.entries {
            for ivar in &entry.may_write_ivars {
                self.may_write
                    .entry(entry.class_name.clone())
                    .or_default()
                    .entry(ivar.clone())
                    .or_default()
                    .insert(entry.method_name.clone());
            }
        }
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
            && self.method_entry_facts.is_empty()
            && self.argument_entry_facts.is_empty()
            && self.unreached_definitions.is_empty()
            && self.conditional_definitions.is_empty()
    }

    /// `lookup_instance`.
    pub fn lookup_instance(&self, type_name: &str, method_name: &str) -> Option<&Entry> {
        let key = (relative(type_name).to_string(), method_name.to_string());
        self.index.get(&key).map(|&at| &self.entries[at])
    }

    /// `may_write_methods`.
    pub fn may_write_methods(&self, class_name: &str, ivar: &str) -> BTreeSet<String> {
        self.may_write
            .get(relative(class_name))
            .and_then(|ivars| ivars.get(ivar))
            .cloned()
            .unwrap_or_default()
    }

    /// `may_write?`.
    pub fn may_write(&self, class_name: &str, ivar: &str, except: Option<&str>) -> bool {
        self.may_write_methods(class_name, ivar)
            .iter()
            .any(|method| Some(method.as_str()) != except)
    }

    /// `lookup_method_entry_facts`.
    pub fn lookup_method_entry_facts(
        &self,
        class_name: &str,
        method_name: &str,
    ) -> Option<&EntryFacts> {
        self.method_entry_facts
            .iter()
            .find(|((c, m), _)| c == relative(class_name) && m == method_name)
            .map(|(_, facts)| facts)
    }

    /// `lookup_argument_entry_facts`.
    pub fn lookup_argument_entry_facts(
        &self,
        class_name: &str,
        method_name: &str,
    ) -> &[ArgumentFacts] {
        self.argument_entry_facts
            .iter()
            .find(|((c, m), _)| c == relative(class_name) && m == method_name)
            .map_or(&[], |(_, rows)| rows.as_slice())
    }

    /// The may-write index, `class => ivar => methods`, for the oracle.
    pub fn may_write_index(&self) -> &BTreeMap<String, BTreeMap<String, BTreeSet<String>>> {
        &self.may_write
    }
}

/// `parse_fact_types`: the string-valued entries whose type parses.
fn fact_types(raw: &Raw, parse: &mut dyn FnMut(&str) -> Parsed) -> Facts {
    let mut facts: Facts = Vec::new();
    for (key, value) in raw.pairs() {
        let (Some(key), Some(text)) = (key.to_s(), value.str()) else {
            continue;
        };
        let ty = match parse(text) {
            Parsed::Type => Some(text.to_string()),
            Parsed::Empty => None,
            Parsed::Error => continue,
        };
        match facts.iter_mut().find(|(k, _)| *k == key) {
            Some(slot) => slot.1 = ty,
            None => facts.push((key, ty)),
        }
    }
    facts
}

fn non_empty(raw: &Raw) -> Option<&str> {
    raw.str().filter(|s| !s.is_empty())
}

impl Entry {
    /// `Entry.parse`.
    fn parse(row: &Raw, parse: &mut dyn FnMut(&str) -> Parsed) -> Option<Entry> {
        if !matches!(row, Raw::Hash(_)) {
            return None;
        }
        let (klass, method) = (row.get("class"), row.get("method"));
        if !klass.truthy() || !method.truthy() {
            return None;
        }
        let when_true = Branch::parse(row.get("when_true"));
        let when_false = Branch::parse(row.get("when_false"));
        let effects = row.get("effects");
        let mut may_write_ivars: Vec<String> = Vec::new();
        for name in effects.get("may_write").items().unwrap_or(&[]) {
            if let Some(name) = name.str().filter(|n| n.starts_with('@')) {
                if !may_write_ivars.iter().any(|known| known == name) {
                    may_write_ivars.push(name.to_string());
                }
            }
        }
        let returns_ivar = effects
            .get("returns_ivar")
            .str()
            .filter(|n| n.starts_with('@'))
            .map(str::to_string);
        let runs_block = effects.get("runs_block").str() == Some("once");
        let conditional_returns = gated(row.get("conditional_returns"), false, parse);
        let conditional_const_returns = gated(row.get("conditional_const_returns"), true, parse);
        let unconditional = Branch::parse(row.get("unconditional"));
        let any = when_true.is_some()
            || when_false.is_some()
            || unconditional.is_some()
            || !may_write_ivars.is_empty()
            || returns_ivar.is_some()
            || !conditional_returns.is_empty()
            || !conditional_const_returns.is_empty()
            || runs_block;
        if !any {
            return None;
        }
        Some(Entry {
            class_name: klass.to_s()?,
            method_name: method.str()?.to_string(),
            when_true,
            when_false,
            unconditional,
            may_write_ivars,
            returns_ivar,
            conditional_returns,
            conditional_const_returns,
            runs_block,
        })
    }
}

/// `parse_conditional_returns` / `parse_conditional_const_returns`.
fn gated(raw: &Raw, paths: bool, parse: &mut dyn FnMut(&str) -> Parsed) -> Vec<(String, Gated)> {
    let mut found: Vec<(String, Gated)> = Vec::new();
    for (name, spec) in raw.pairs() {
        if !matches!(spec, Raw::Hash(_)) {
            continue;
        }
        let gate = spec.get("gate_ivar").str().filter(|g| g.starts_with('@'));
        let type_string = spec.get("type").str();
        let name = if paths {
            name.str().map(str::to_string)
        } else {
            name.to_s()
        };
        let (Some(name), Some(gate), Some(type_string)) = (name, gate, type_string) else {
            continue;
        };
        if parse(type_string) != Parsed::Type {
            continue;
        }
        let value = Gated {
            gate_ivar: gate.to_string(),
            type_string: type_string.to_string(),
        };
        match found.iter_mut().find(|(known, _)| *known == name) {
            Some(slot) => slot.1 = value,
            None => found.push((name, value)),
        }
    }
    found
}

impl Branch {
    /// `Branch.parse`.
    fn parse(raw: &Raw) -> Option<Branch> {
        if !matches!(raw, Raw::Hash(_)) {
            return None;
        }
        let self_type = raw.get("self").str().map(str::to_string);
        let mut branch = Branch {
            self_type: self_type.clone(),
            ..Branch::default()
        };
        for via in raw.get("via_receiver").items().unwrap_or(&[]) {
            let (Some(through), Some(as_type)) =
                (non_empty(via.get("through")), non_empty(via.get("as")))
            else {
                continue;
            };
            if matches!(via, Raw::Hash(_)) && through.contains('#') {
                branch
                    .via_receivers
                    .push((through.to_string(), as_type.to_string()));
            }
        }
        for (name, value) in raw.get("ivars").pairs() {
            let (Some(name), Some(text)) =
                (name.str().filter(|n| n.starts_with('@')), non_empty(value))
            else {
                continue;
            };
            put(&mut branch.ivars, name, text);
        }
        for drop in raw.get("drops").items().unwrap_or(&[]) {
            if let Some(text) = non_empty(drop) {
                branch.drops.push(text.to_string());
            }
        }
        for name in raw.get("returns").get("establishes").items().unwrap_or(&[]) {
            if let Some(name) = non_empty(name) {
                branch.returns_establishes.push(name.to_string());
            }
        }
        for (name, value) in raw.get("establishes_consts").pairs() {
            let name = non_empty(name).filter(|n| !n.starts_with('@'));
            let (Some(name), Some(text)) = (name, non_empty(value)) else {
                continue;
            };
            put(&mut branch.const_establishes, name, text);
        }
        for (index, attrs) in raw.get("params").pairs() {
            let Raw::Int(index) = index else { continue };
            if *index < 0 || !matches!(attrs, Raw::Hash(_)) {
                continue;
            }
            let mut strings: Typed = Vec::new();
            for (attr, value) in attrs.pairs() {
                if let (Some(attr), Some(text)) = (non_empty(attr), non_empty(value)) {
                    put(&mut strings, attr, text);
                }
            }
            if !strings.is_empty() {
                branch.param_establishes.insert(*index, strings);
            }
        }
        let has_content = self_type.as_deref().is_some_and(|s| !s.is_empty())
            || !branch.via_receivers.is_empty()
            || !branch.ivars.is_empty()
            || !branch.drops.is_empty()
            || !branch.returns_establishes.is_empty()
            || !branch.const_establishes.is_empty()
            || !branch.param_establishes.is_empty();
        has_content.then_some(branch)
    }
}

fn put(list: &mut Typed, name: &str, text: &str) {
    match list.iter_mut().find(|(known, _)| known == name) {
        Some(slot) => slot.1 = text.to_string(),
        None => list.push((name.to_string(), text.to_string())),
    }
}

/// The canonical text `steep_postconditions.rb` writes of a store, one line
/// per entry, fact row and definition key, for the oracle to compare.
pub fn canon(store: &Store) -> Vec<String> {
    let mut lines = Vec::new();
    for entry in &store.entries {
        lines.push(format!(
            "P {} {} wt={} wf={} u={} mw=[{}] ri={} cr={} ccr={} rb={}",
            q(&entry.class_name),
            q(&entry.method_name),
            branch(entry.when_true.as_ref()),
            branch(entry.when_false.as_ref()),
            branch(entry.unconditional.as_ref()),
            entry
                .may_write_ivars
                .iter()
                .map(|i| q(i))
                .collect::<Vec<_>>()
                .join(","),
            entry.returns_ivar.as_deref().map_or("-".to_string(), q),
            gates(&entry.conditional_returns),
            gates(&entry.conditional_const_returns),
            u8::from(entry.runs_block),
        ));
    }
    for ((class, method), facts) in &store.method_entry_facts {
        lines.push(format!(
            "F {} {} sm={} c={} i={}",
            q(class),
            q(method),
            facts_text(&facts.self_methods),
            facts_text(&facts.consts),
            facts_text(&facts.ivars),
        ));
    }
    for ((class, method), rows) in &store.argument_entry_facts {
        for row in rows {
            lines.push(format!(
                "A {} {} {} {} c={} i={}",
                q(class),
                q(method),
                q(&row.param_name),
                q(&row.pattern),
                facts_text(&row.consts),
                facts_text(&row.ivars),
            ));
        }
    }
    for key in &store.unreached_definitions {
        lines.push(format!("U {}", q(key)));
    }
    for key in &store.conditional_definitions {
        lines.push(format!("C {}", q(key)));
    }
    for (class, ivars) in &store.may_write {
        for (ivar, methods) in ivars {
            let methods: Vec<String> = methods.iter().map(|m| q(m)).collect();
            lines.push(format!(
                "W {} {} [{}]",
                q(class),
                q(ivar),
                methods.join(",")
            ));
        }
    }
    lines
}

/// A string written so that nothing in it reads as the canon's syntax.
pub fn q(text: &str) -> String {
    format!("\"{}\"", text.replace('\\', "\\\\").replace('"', "\\\""))
}

fn typed(list: &Typed) -> String {
    let parts: Vec<String> = list
        .iter()
        .map(|(k, v)| format!("{}:{}", q(k), q(v)))
        .collect();
    format!("{{{}}}", parts.join(","))
}

fn branch(branch: Option<&Branch>) -> String {
    let Some(b) = branch else {
        return "-".to_string();
    };
    let via: Vec<String> = b
        .via_receivers
        .iter()
        .map(|(t, a)| format!("{}>{}", q(t), q(a)))
        .collect();
    let params: Vec<String> = b
        .param_establishes
        .iter()
        .map(|(i, attrs)| format!("{i}{}", typed(attrs)))
        .collect();
    format!(
        "(self={} via=[{}] ivars={} drops=[{}] ret=[{}] consts={} params=[{}])",
        b.self_type.as_deref().map_or("-".to_string(), q),
        via.join(","),
        typed(&b.ivars),
        b.drops.iter().map(|d| q(d)).collect::<Vec<_>>().join(","),
        b.returns_establishes
            .iter()
            .map(|r| q(r))
            .collect::<Vec<_>>()
            .join(","),
        typed(&b.const_establishes),
        params.join(","),
    )
}

fn gates(list: &[(String, Gated)]) -> String {
    let parts: Vec<String> = list
        .iter()
        .map(|(name, g)| format!("{}:{}:{}", q(name), q(&g.gate_ivar), q(&g.type_string)))
        .collect();
    format!("{{{}}}", parts.join(","))
}

fn facts_text(facts: &Facts) -> String {
    let parts: Vec<String> = facts
        .iter()
        .map(|(k, v)| format!("{}:{}", q(k), v.as_deref().map_or("-".to_string(), q)))
        .collect();
    format!("{{{}}}", parts.join(","))
}

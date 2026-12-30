//! `Postconditions::Runner`: merges what each file's `Inferrer` proposes,
//! closes it over the call graph, turns each method entry sequence into the
//! facts that hold at a method's entry, and writes the sidecar as
//! `Postconditions::Writer` does.

use std::collections::BTreeMap;
use steep_types::collections::{HashMap, HashSet};

use steep_types::TypeId;

use crate::method_entry_inference::{Event, FileFlows, Sequence, State};
use crate::postcondition_inference::{Gate, InferredEntry};
use crate::type_text;
use crate::types::Steep;
use crate::yaml_emit::{self, Value};

/// A type as the Runner reads it: its `to_s`, and `informative_type?`.
#[derive(Clone, Debug, PartialEq)]
pub struct Ty {
    pub text: String,
    pub informative: bool,
}

#[derive(Clone, Debug)]
pub struct Spec {
    pub gate: Gate,
    pub ty: String,
}

#[derive(Clone, Debug)]
pub struct Site {
    pub keys: Vec<String>,
    pub consts: Vec<(String, String)>,
    pub halt_keys: Vec<String>,
}

/// `InferredEntry` with its types as text, and the facts only the Runner
/// proves.
#[derive(Clone, Debug, Default)]
pub struct Entry {
    pub class_name: String,
    pub method_name: String,
    pub singleton: bool,
    pub ivars: Vec<(String, Ty)>,
    pub self_type_string: Option<String>,
    pub when_true_ivars: Vec<(String, String)>,
    pub when_true_methods: Vec<(String, String)>,
    pub when_true_self_type_string: Option<String>,
    pub returns_establishes: Vec<String>,
    pub may_write_ivars: Vec<String>,
    pub self_call_deps: Vec<String>,
    pub unconditional_call_deps: Vec<String>,
    pub when_true_consts: Vec<(String, String)>,
    pub when_true_call_deps: Vec<String>,
    pub disjunction_chains: Vec<Vec<Vec<String>>>,
    pub when_true_block_truthy: bool,
    pub block_forward_deps: Vec<String>,
    pub block_disjunction: Vec<Vec<String>>,
    pub conditional_block_truthy: Option<String>,
    pub block_call_establishments: Vec<Site>,
    pub param_call_deps: Vec<(usize, Vec<Vec<String>>)>,
    pub param_establishments: Vec<(usize, Vec<(String, String)>)>,
    pub self_arg_calls: Vec<(String, Vec<usize>)>,
    pub halts_via_param: Option<String>,
    pub returns_ivar: Option<String>,
    pub conditional_returns: Vec<(String, Spec)>,
    pub conditional_const_returns: Vec<(String, Spec)>,
    pub establishes_consts: Vec<(String, String)>,
    pub const_establishments: Vec<(String, String)>,
    pub delegates_to_instance: bool,
    pub runs_block: bool,
}

impl Entry {
    pub fn from_inferred(steep: &Steep, entry: &InferredEntry) -> Entry {
        let text = |t: TypeId| type_text::to_s(steep, t);
        let texts = |pairs: &[(String, TypeId)]| -> Vec<(String, String)> {
            pairs.iter().map(|(k, t)| (k.clone(), text(*t))).collect()
        };
        let specs = |specs: &[(String, Gate, TypeId)]| -> Vec<(String, Spec)> {
            specs
                .iter()
                .map(|(k, gate, t)| {
                    let spec = Spec {
                        gate: gate.clone(),
                        ty: text(*t),
                    };
                    (k.clone(), spec)
                })
                .collect()
        };
        Entry {
            class_name: entry.class_name.clone(),
            method_name: entry.method_name.clone(),
            singleton: entry.singleton,
            ivars: entry
                .ivars
                .iter()
                .map(|(k, t)| {
                    let ty = Ty {
                        text: text(*t),
                        informative: informative(steep, *t),
                    };
                    (k.clone(), ty)
                })
                .collect(),
            self_type_string: entry.self_type_string.clone(),
            when_true_ivars: texts(&entry.when_true_ivars),
            when_true_methods: texts(&entry.when_true_methods),
            when_true_self_type_string: entry.when_true_self_type_string.clone(),
            returns_establishes: entry.returns_establishes.clone(),
            may_write_ivars: entry.may_write_ivars.clone(),
            self_call_deps: entry.self_call_deps.clone(),
            unconditional_call_deps: entry.unconditional_call_deps.clone(),
            when_true_consts: texts(&entry.when_true_consts),
            when_true_call_deps: entry.when_true_call_deps.clone(),
            disjunction_chains: entry.disjunction_chains.clone(),
            when_true_block_truthy: entry.when_true_block_truthy,
            block_forward_deps: entry.block_forward_deps.clone(),
            block_disjunction: entry.block_disjunction.clone(),
            conditional_block_truthy: None,
            block_call_establishments: entry
                .block_call_establishments
                .iter()
                .map(|site| Site {
                    keys: site.keys.clone(),
                    consts: texts(&site.consts),
                    halt_keys: site.halt_keys.clone(),
                })
                .collect(),
            param_call_deps: entry.param_call_deps.clone(),
            param_establishments: entry
                .param_establishments
                .iter()
                .map(|(i, attrs)| (*i, texts(attrs)))
                .collect(),
            self_arg_calls: entry.self_arg_calls.clone(),
            halts_via_param: None,
            returns_ivar: entry.returns_ivar.clone(),
            conditional_returns: specs(&entry.conditional_returns),
            conditional_const_returns: specs(&entry.conditional_const_returns),
            establishes_consts: texts(&entry.establishes_consts),
            const_establishments: texts(&entry.const_establishments),
            delegates_to_instance: entry.delegates_to_instance,
            runs_block: entry.runs_block,
        }
    }

    pub fn key(&self) -> String {
        let sep = if self.singleton { "." } else { "#" };
        format!("{}{sep}{}", self.class_name, self.method_name)
    }

    fn is_empty(&self) -> bool {
        self.ivars.is_empty()
            && self.when_true_ivars.is_empty()
            && self.when_true_methods.is_empty()
            && self.when_true_consts.is_empty()
            && self.returns_establishes.is_empty()
            && self.param_establishments.is_empty()
            && self.may_write_ivars.is_empty()
            && self.returns_ivar.is_none()
            && self.conditional_returns.is_empty()
            && self.conditional_const_returns.is_empty()
            && self.establishes_consts.is_empty()
            && self.const_establishments.is_empty()
            && !self.when_true_block_truthy
            && self.conditional_block_truthy.is_none()
            && !self.runs_block
    }
}

/// `Runner#informative_type?`.
fn informative(steep: &Steep, ty: TypeId) -> bool {
    let nil_or_untyped = |t: TypeId| {
        let kind = steep.kind(t);
        kind == steep.k.nil
            || kind == steep.k.any
            || (kind == steep.k.union
                && steep.kids(t).iter().any(|&m| steep.kind(m) == steep.k.any))
    };
    if nil_or_untyped(ty) {
        return false;
    }
    if steep.kind(ty) == steep.k.union {
        return !steep.kids(ty).iter().any(|&m| nil_or_untyped(m));
    }
    true
}

fn get<'a, K: PartialEq + ?Sized, V>(hash: &'a [(String, V)], key: &K) -> Option<&'a V>
where
    String: PartialEq<K>,
{
    hash.iter().find(|(k, _)| k == key).map(|(_, v)| v)
}

fn has<V>(hash: &[(String, V)], key: &str) -> bool {
    hash.iter().any(|(k, _)| k == key)
}

/// `Hash#merge`: a key keeps its first position, the later value wins.
fn merge_hash<K: PartialEq + Clone, V: Clone>(left: &[(K, V)], right: &[(K, V)]) -> Vec<(K, V)> {
    let mut out = left.to_vec();
    for (k, v) in right {
        match out.iter_mut().find(|(key, _)| key == k) {
            Some(slot) => slot.1 = v.clone(),
            None => out.push((k.clone(), v.clone())),
        }
    }
    out
}

fn union<T: PartialEq + Clone>(left: &[T], right: &[T]) -> Vec<T> {
    let mut out = left.to_vec();
    for item in right {
        if !out.contains(item) {
            out.push(item.clone());
        }
    }
    out
}

fn same_set(a: &[String], b: &[String]) -> bool {
    a.len() == b.len() && a.iter().all(|x| b.contains(x))
}

/// `Array#|` over chains whose operands are sets.
fn union_chains(left: &[Vec<Vec<String>>], right: &[Vec<Vec<String>>]) -> Vec<Vec<Vec<String>>> {
    let same = |a: &Vec<Vec<String>>, b: &Vec<Vec<String>>| {
        a.len() == b.len() && a.iter().zip(b).all(|(x, y)| same_set(x, y))
    };
    let mut out: Vec<Vec<Vec<String>>> = Vec::new();
    for chain in left.iter().chain(right) {
        if !out.iter().any(|c| same(c, chain)) {
            out.push(chain.clone());
        }
    }
    out
}

/// `Runner#merge` of two entries for one method.
fn merge_entries(existing: &Entry, entry: &Entry) -> Entry {
    let mut ivars = existing.ivars.clone();
    for (name, ty) in &entry.ivars {
        match get(&ivars, name.as_str()) {
            Some(kept) if kept != ty => continue,
            _ => {}
        }
        match ivars.iter_mut().find(|(k, _)| k == name) {
            Some(slot) => slot.1 = ty.clone(),
            None => ivars.push((name.clone(), ty.clone())),
        }
    }
    let param_establishments = existing
        .param_establishments
        .iter()
        .filter_map(|(index, attrs)| {
            let right = entry
                .param_establishments
                .iter()
                .find(|(i, _)| i == index)
                .map(|(_, a)| a);
            let common: Vec<(String, String)> = attrs
                .iter()
                .filter(|(attr, ty)| right.and_then(|r| get(r, attr.as_str())) == Some(ty))
                .cloned()
                .collect();
            (!common.is_empty()).then_some((*index, common))
        })
        .collect();
    let mut sites = existing.block_call_establishments.clone();
    sites.extend(entry.block_call_establishments.iter().cloned());
    Entry {
        class_name: existing.class_name.clone(),
        method_name: existing.method_name.clone(),
        singleton: existing.singleton,
        ivars,
        self_type_string: existing
            .self_type_string
            .clone()
            .or_else(|| entry.self_type_string.clone()),
        when_true_ivars: existing.when_true_ivars.clone(),
        when_true_methods: merge_hash(&existing.when_true_methods, &entry.when_true_methods),
        when_true_self_type_string: existing.when_true_self_type_string.clone(),
        returns_establishes: union(&existing.returns_establishes, &entry.returns_establishes),
        may_write_ivars: union(&existing.may_write_ivars, &entry.may_write_ivars),
        self_call_deps: union(&existing.self_call_deps, &entry.self_call_deps),
        unconditional_call_deps: union(
            &existing.unconditional_call_deps,
            &entry.unconditional_call_deps,
        ),
        when_true_consts: merge_hash(&existing.when_true_consts, &entry.when_true_consts),
        when_true_call_deps: union(&existing.when_true_call_deps, &entry.when_true_call_deps),
        disjunction_chains: union_chains(&existing.disjunction_chains, &entry.disjunction_chains),
        when_true_block_truthy: existing.when_true_block_truthy || entry.when_true_block_truthy,
        block_forward_deps: union(&existing.block_forward_deps, &entry.block_forward_deps),
        block_disjunction: if existing.block_disjunction.is_empty() {
            entry.block_disjunction.clone()
        } else {
            existing.block_disjunction.clone()
        },
        conditional_block_truthy: existing
            .conditional_block_truthy
            .clone()
            .or_else(|| entry.conditional_block_truthy.clone()),
        block_call_establishments: sites,
        param_call_deps: merge_hash(&existing.param_call_deps, &entry.param_call_deps),
        param_establishments,
        self_arg_calls: merge_hash(&existing.self_arg_calls, &entry.self_arg_calls),
        halts_via_param: existing
            .halts_via_param
            .clone()
            .or_else(|| entry.halts_via_param.clone()),
        returns_ivar: existing
            .returns_ivar
            .clone()
            .or_else(|| entry.returns_ivar.clone()),
        conditional_returns: merge_hash(&existing.conditional_returns, &entry.conditional_returns),
        conditional_const_returns: merge_hash(
            &existing.conditional_const_returns,
            &entry.conditional_const_returns,
        ),
        establishes_consts: merge_hash(&existing.establishes_consts, &entry.establishes_consts),
        const_establishments: merge_hash(
            &existing.const_establishments,
            &entry.const_establishments,
        ),
        delegates_to_instance: existing.delegates_to_instance || entry.delegates_to_instance,
        runs_block: existing.runs_block && entry.runs_block,
    }
}

impl PartialEq for Spec {
    fn eq(&self, other: &Spec) -> bool {
        self.ty == other.ty
            && match (&self.gate, &other.gate) {
                (Gate::Ivar(a), Gate::Ivar(b)) => a == b,
                (Gate::Via(a), Gate::Via(b)) => a == b,
                _ => false,
            }
    }
}

/// The facts holding at a method's entry: self-methods, constant attributes
/// and ivars, each to its type.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Facts {
    pub self_methods: BTreeMap<String, String>,
    pub consts: BTreeMap<String, String>,
    pub ivars: BTreeMap<String, String>,
}

impl Facts {
    fn is_empty(&self) -> bool {
        self.self_methods.is_empty() && self.consts.is_empty() && self.ivars.is_empty()
    }
}

fn intersect(
    a: &BTreeMap<String, String>,
    b: &BTreeMap<String, String>,
) -> BTreeMap<String, String> {
    a.iter()
        .filter(|(k, v)| b.get(*k) == Some(*v))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect()
}

pub struct Partition {
    pub param: String,
    pub pattern: String,
    pub consts: BTreeMap<String, String>,
    pub ivars: BTreeMap<String, String>,
}

#[derive(Default)]
pub struct Runner {
    entries: Vec<Entry>,
    sequences: Vec<Sequence>,
    defined_method_keys: HashSet<String>,
    method_param_names: HashMap<String, Vec<String>>,
    definitions: Vec<(String, HashSet<State>)>,
}

/// What `Runner#run` leaves for `Runner#write`.
pub struct Output {
    pub entries: Vec<Entry>,
    pub method_entry_facts: BTreeMap<String, Facts>,
    pub argument_entry_facts: BTreeMap<String, Vec<Partition>>,
    pub unreached_definitions: Vec<String>,
    pub conditional_definitions: Vec<String>,
}

impl Runner {
    /// What `infer_for_target` gathers of one file.
    pub fn add_file(&mut self, entries: Vec<Entry>, flows: FileFlows) {
        for (key, state) in flows.definitions {
            match self.definitions.iter_mut().find(|(k, _)| *k == key) {
                Some((_, states)) => {
                    states.insert(state);
                }
                None => self
                    .definitions
                    .push((key, [state].into_iter().collect::<HashSet<_>>())),
            }
        }
        self.entries.extend(entries);
        self.sequences.extend(flows.sequences);
        self.defined_method_keys.extend(flows.defined_method_keys);
        self.method_param_names.extend(flows.method_param_names);
    }

    pub fn run(self) -> Output {
        let resolved = close_ivar_effects(merge(&self.entries));
        let method_entry_facts = self.infer_method_entry_facts(&resolved);
        let argument_entry_facts = self.infer_argument_entry_facts(&resolved, &method_entry_facts);
        let keys = |pick: &dyn Fn(&HashSet<State>) -> bool| -> Vec<String> {
            let mut keys: Vec<String> = self
                .definitions
                .iter()
                .filter(|(_, s)| pick(s))
                .map(|(k, _)| k.clone())
                .collect();
            keys.sort();
            keys
        };
        let unreached_definitions = keys(&|s| s.len() == 1 && s.contains(&State::Dead));
        let conditional_definitions =
            keys(&|s| s.contains(&State::Unknown) && !s.contains(&State::Certain));
        Output {
            entries: resolved,
            method_entry_facts,
            argument_entry_facts,
            unreached_definitions,
            conditional_definitions,
        }
    }

    fn infer_method_entry_facts(&self, resolved: &[Entry]) -> BTreeMap<String, Facts> {
        let by_key: HashMap<String, &Entry> = resolved.iter().map(|e| (e.key(), e)).collect();
        let mut prev: BTreeMap<String, Facts> = BTreeMap::new();
        for _ in 0..self.sequences.len() + 2 {
            let mut per_method = self.run_entry_fact_pass(&by_key, &prev);
            per_method
                .retain(|key, facts| self.defined_method_keys.contains(key) && !facts.is_empty());
            if per_method == prev {
                break;
            }
            prev = per_method;
        }
        prev
    }

    fn run_entry_fact_pass(
        &self,
        by_key: &HashMap<String, &Entry>,
        prev: &BTreeMap<String, Facts>,
    ) -> BTreeMap<String, Facts> {
        let mut per_method: BTreeMap<String, Facts> = BTreeMap::new();
        for sequence in &self.sequences {
            let mut accumulated = seed(prev, sequence.owner.as_deref());
            let mut pending: Vec<(&Entry, bool)> = Vec::new();
            for event in &sequence.events {
                match event {
                    Event::Call {
                        class_name,
                        method_name,
                        same_self,
                        ..
                    } => {
                        let key = format!("{class_name}#{method_name}");
                        let entry = by_key.get(&key).copied();
                        if entry.is_some_and(|e| e.returns_ivar.is_some()) {
                            continue;
                        }
                        record_entry_facts(&mut per_method, &key, &accumulated, *same_self);
                        apply_call_ivar_effects(&mut accumulated, entry, *same_self);
                        if let Some(entry) = entry {
                            for (path, ty) in &entry.const_establishments {
                                accumulated.consts.insert(path.clone(), ty.clone());
                            }
                            pending.push((entry, *same_self));
                        }
                    }
                    Event::Halt => {
                        for (entry, same_self) in pending.drain(..) {
                            accumulate_guard_facts(&mut accumulated, entry, same_self);
                        }
                    }
                    Event::ConstWrite { base, attr, nonnil } => {
                        apply_const_write(&mut accumulated, by_key, base, attr, *nonnil)
                    }
                    Event::IvarWrite { name, ty, nonnil } => {
                        apply_ivar_write(&mut accumulated, name, ty, *nonnil)
                    }
                }
            }
        }
        per_method
    }

    fn infer_argument_entry_facts(
        &self,
        resolved: &[Entry],
        entry_facts: &BTreeMap<String, Facts>,
    ) -> BTreeMap<String, Vec<Partition>> {
        let by_key: HashMap<String, &Entry> = resolved.iter().map(|e| (e.key(), e)).collect();
        type Bucket = (BTreeMap<String, String>, BTreeMap<String, String>);
        let mut buckets: Vec<((String, String, String), Bucket)> = Vec::new();
        let mut unpinned: HashSet<(String, String)> = HashSet::default();
        for sequence in &self.sequences {
            let mut accumulated = seed(entry_facts, sequence.owner.as_deref());
            let mut pending: Vec<(&Entry, bool)> = Vec::new();
            for event in &sequence.events {
                match event {
                    Event::Call {
                        class_name,
                        method_name,
                        same_self,
                        arg_keys,
                    } => {
                        let key = format!("{class_name}#{method_name}");
                        let entry = by_key.get(&key).copied();
                        if entry.is_some_and(|e| e.returns_ivar.is_some()) {
                            continue;
                        }
                        if let Some(names) = self.method_param_names.get(&key) {
                            let by_index: HashMap<usize, &String> =
                                arg_keys.iter().map(|(i, k)| (*i, k)).collect();
                            let ivars = if *same_self {
                                accumulated.ivars.clone()
                            } else {
                                BTreeMap::new()
                            };
                            for (index, param) in names.iter().enumerate() {
                                let Some(pattern) = by_index.get(&index) else {
                                    unpinned.insert((key.clone(), param.clone()));
                                    continue;
                                };
                                let bucket_key = (key.clone(), param.clone(), (*pattern).clone());
                                match buckets.iter_mut().find(|(k, _)| *k == bucket_key) {
                                    Some((_, (consts, kept))) => {
                                        *consts = intersect(consts, &accumulated.consts);
                                        *kept = intersect(kept, &ivars);
                                    }
                                    None => buckets.push((
                                        bucket_key,
                                        (accumulated.consts.clone(), ivars.clone()),
                                    )),
                                }
                            }
                        }
                        apply_call_ivar_effects(&mut accumulated, entry, *same_self);
                        if let Some(entry) = entry {
                            pending.push((entry, *same_self));
                        }
                    }
                    Event::Halt => {
                        for (entry, same_self) in pending.drain(..) {
                            accumulate_guard_facts(&mut accumulated, entry, same_self);
                        }
                    }
                    Event::ConstWrite { base, attr, nonnil } => {
                        apply_const_write(&mut accumulated, &by_key, base, attr, *nonnil)
                    }
                    Event::IvarWrite { name, ty, nonnil } => {
                        apply_ivar_write(&mut accumulated, name, ty, *nonnil)
                    }
                }
            }
        }

        let mut result: BTreeMap<String, Vec<Partition>> = BTreeMap::new();
        for ((key, param, pattern), (consts, ivars)) in buckets {
            if !self.defined_method_keys.contains(&key)
                || unpinned.contains(&(key.clone(), param.clone()))
            {
                continue;
            }
            let consts: BTreeMap<String, String> = match entry_facts.get(&key) {
                Some(uncond) => consts
                    .into_iter()
                    .filter(|(path, ty)| uncond.consts.get(path) != Some(ty))
                    .collect(),
                None => consts,
            };
            if consts.is_empty() && ivars.is_empty() {
                continue;
            }
            result.entry(key).or_default().push(Partition {
                param,
                pattern,
                consts,
                ivars,
            });
        }
        result
    }
}

fn seed(prev: &BTreeMap<String, Facts>, owner: Option<&str>) -> Facts {
    owner.and_then(|o| prev.get(o)).cloned().unwrap_or_default()
}

fn record_entry_facts(
    per_method: &mut BTreeMap<String, Facts>,
    key: &str,
    accumulated: &Facts,
    same_self: bool,
) {
    let snapshot = Facts {
        self_methods: if same_self {
            accumulated.self_methods.clone()
        } else {
            BTreeMap::new()
        },
        consts: accumulated.consts.clone(),
        ivars: if same_self {
            accumulated.ivars.clone()
        } else {
            BTreeMap::new()
        },
    };
    match per_method.get_mut(key) {
        Some(existing) => {
            existing.self_methods = intersect(&existing.self_methods, &snapshot.self_methods);
            existing.consts = intersect(&existing.consts, &snapshot.consts);
            existing.ivars = intersect(&existing.ivars, &snapshot.ivars);
        }
        None => {
            per_method.insert(key.to_string(), snapshot);
        }
    }
}

fn accumulate_guard_facts(accumulated: &mut Facts, entry: &Entry, same_self: bool) {
    if same_self {
        for (method, spec) in &entry.conditional_returns {
            accumulated
                .self_methods
                .insert(method.clone(), spec.ty.clone());
        }
    }
    for (path, spec) in &entry.conditional_const_returns {
        accumulated.consts.insert(path.clone(), spec.ty.clone());
    }
}

fn apply_const_write(
    accumulated: &mut Facts,
    by_key: &HashMap<String, &Entry>,
    base: &str,
    attr: &str,
    nonnil: bool,
) {
    let setter = by_key
        .get(&format!("{base}#{attr}="))
        .or_else(|| by_key.get(&format!("{base}.{attr}=")));
    let Some(setter) = setter else {
        return;
    };
    for (other, ty) in &setter.establishes_consts {
        let path = format!("{base}.{other}");
        if nonnil {
            accumulated.consts.insert(path, ty.clone());
        } else {
            accumulated.consts.remove(&path);
        }
    }
}

fn apply_call_ivar_effects(accumulated: &mut Facts, entry: Option<&Entry>, same_self: bool) {
    let Some(entry) = entry.filter(|_| same_self) else {
        return;
    };
    for name in &entry.may_write_ivars {
        accumulated.ivars.remove(name);
    }
    for (name, ty) in &entry.ivars {
        if ty.informative {
            accumulated.ivars.insert(name.clone(), ty.text.clone());
        }
    }
}

fn apply_ivar_write(accumulated: &mut Facts, name: &str, ty: &str, nonnil: bool) {
    if nonnil {
        accumulated.ivars.insert(name.to_string(), ty.to_string());
    } else {
        accumulated.ivars.remove(name);
    }
}

fn merge(entries: &[Entry]) -> Vec<Entry> {
    let mut by_key: Vec<Entry> = Vec::new();
    let mut index: HashMap<String, usize> = HashMap::default();
    for entry in entries {
        let key = entry.key();
        match index.get(&key) {
            Some(&i) => by_key[i] = merge_entries(&by_key[i], entry),
            None => {
                index.insert(key, by_key.len());
                by_key.push(entry.clone());
            }
        }
    }
    by_key
}

/// The entries by key, in their merged order.
struct Resolved {
    entries: Vec<Entry>,
    index: HashMap<String, usize>,
}

impl Resolved {
    fn get(&self, key: &str) -> Option<&Entry> {
        self.index.get(key).map(|&i| &self.entries[i])
    }

    /// `always_halting_ivar`.
    fn always_halting_ivar(&self, keys: &[String], seen: &mut HashSet<String>) -> Option<String> {
        for key in keys {
            if !seen.insert(key.clone()) {
                continue;
            }
            let Some(entry) = self.get(key) else {
                continue;
            };
            if let Some((name, _)) = entry.ivars.iter().find(|(_, ty)| ty.text == "true") {
                return Some(name.clone());
            }
            if let Some(ivar) = &entry.halts_via_param {
                return Some(ivar.clone());
            }
            if let Some(found) = self.always_halting_ivar(&entry.unconditional_call_deps, seen) {
                return Some(found);
            }
        }
        None
    }

    fn halting_ivar(&self, keys: &[String]) -> Option<String> {
        self.always_halting_ivar(keys, &mut HashSet::default())
    }

    /// `call_always_halts`.
    fn call_always_halts(&self, call_keys: &[String]) -> Option<String> {
        let ivars: Vec<Option<String>> = call_keys
            .iter()
            .map(|k| self.halting_ivar(std::slice::from_ref(k)))
            .collect();
        if ivars.is_empty() || ivars.iter().any(Option::is_none) {
            return None;
        }
        let first = ivars[0].clone();
        ivars.iter().all(|i| *i == first).then_some(first).flatten()
    }

    fn param_halt_ivar(&self, entry: &Entry) -> Option<String> {
        for (key, indices) in &entry.self_arg_calls {
            let Some(callee) = self.get(key) else {
                continue;
            };
            for index in indices {
                let calls = callee
                    .param_call_deps
                    .iter()
                    .find(|(i, _)| i == index)
                    .map(|(_, c)| c.as_slice())
                    .unwrap_or(&[]);
                for call_keys in calls {
                    if let Some(found) = self.call_always_halts(call_keys) {
                        return Some(found);
                    }
                }
            }
        }
        None
    }

    /// `unhalted_truthy_facts`.
    fn unhalted_truthy_facts(&self, keys: &[String], gate_ivar: &str) -> Vec<(String, String)> {
        let mut facts: Vec<(String, String)> = Vec::new();
        let mut add = |path: &String, ty: &String| {
            if !has(&facts, path) {
                facts.push((path.clone(), ty.clone()));
            }
        };
        for key in keys {
            let Some(entry) = self.get(key) else {
                continue;
            };
            for (path, ty) in &entry.const_establishments {
                add(path, ty);
            }
            for (path, ty) in &entry.when_true_consts {
                add(path, ty);
            }
            for (path, spec) in &entry.conditional_const_returns {
                if matches!(&spec.gate, Gate::Ivar(g) if g == gate_ivar) {
                    add(path, &spec.ty);
                }
            }
        }
        facts
    }
}

fn close_ivar_effects(entries: Vec<Entry>) -> Vec<Entry> {
    let index: HashMap<String, usize> = entries
        .iter()
        .enumerate()
        .map(|(i, e)| (e.key(), i))
        .collect();
    let mut effects: Vec<Vec<String>> = entries.iter().map(|e| e.may_write_ivars.clone()).collect();
    loop {
        let mut changed = false;
        for (i, entry) in entries.iter().enumerate() {
            for dep in &entry.self_call_deps {
                let Some(&d) = index.get(dep) else {
                    continue;
                };
                let callee = effects[d].clone();
                for ivar in callee {
                    if !effects[i].contains(&ivar) {
                        effects[i].push(ivar);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    let mut resolved = Resolved { entries, index };
    for (i, effect) in effects.iter().enumerate() {
        resolved.entries[i].may_write_ivars = effect.clone();
    }
    for i in 0..resolved.entries.len() {
        let deps = resolved.entries[i].self_call_deps.clone();
        let resolve = |specs: &mut Vec<(String, Spec)>| {
            for (_, spec) in specs.iter_mut() {
                if let Gate::Via(candidates) = &spec.gate {
                    let found = candidates.iter().find_map(|via| {
                        let suffix = format!("#{via}");
                        let dep = deps.iter().find(|d| d.ends_with(&suffix))?;
                        effects[*resolved.index.get(dep)?].first().cloned()
                    });
                    if let Some(ivar) = found {
                        spec.gate = Gate::Ivar(ivar);
                    }
                }
            }
            specs.retain(|(_, spec)| matches!(spec.gate, Gate::Ivar(_)));
        };
        let mut returns = std::mem::take(&mut resolved.entries[i].conditional_returns);
        let mut const_returns = std::mem::take(&mut resolved.entries[i].conditional_const_returns);
        resolve(&mut returns);
        resolve(&mut const_returns);
        resolved.entries[i].conditional_returns = returns;
        resolved.entries[i].conditional_const_returns = const_returns;
    }
    for i in 0..resolved.entries.len() {
        expand_transitive_const_returns(&mut resolved, i);
    }
    for i in 0..resolved.entries.len() {
        expand_transitive_const_establishments(&mut resolved, i);
    }
    close_const_establishments(&mut resolved);
    lift_when_true_consts(&mut resolved);
    close_param_halts(&mut resolved);
    close_block_truthy(&mut resolved);
    apply_disjunction_block_truthy(&mut resolved);
    apply_block_call_establishments(&mut resolved);
    apply_disjunction_facts(&mut resolved);
    gate_establishes_consts_on_delegation(&mut resolved);
    resolved
        .entries
        .into_iter()
        .filter(|e| !e.is_empty())
        .collect()
}

/// The sibling attributes the instance setter `Const#attr=` establishes,
/// when the singleton `Const.attr=` delegates to it.
fn delegated_establishments(
    resolved: &Resolved,
    path: &str,
) -> Option<(String, Vec<(String, String)>)> {
    let (const_name, attr) = path.split_once('.')?;
    let singleton = resolved.get(&format!("{const_name}.{attr}="))?;
    if !singleton.delegates_to_instance {
        return None;
    }
    let instance_setter = resolved.get(&format!("{const_name}#{attr}="))?;
    Some((
        const_name.to_string(),
        instance_setter.establishes_consts.clone(),
    ))
}

fn expand_transitive_const_returns(resolved: &mut Resolved, i: usize) {
    for (path, spec) in resolved.entries[i].conditional_const_returns.clone() {
        let Some((const_name, establishes)) = delegated_establishments(resolved, &path) else {
            continue;
        };
        for (other, ty) in establishes {
            let other_path = format!("{const_name}.{other}");
            let returns = &mut resolved.entries[i].conditional_const_returns;
            if !has(returns, &other_path) {
                returns.push((
                    other_path,
                    Spec {
                        gate: spec.gate.clone(),
                        ty,
                    },
                ));
            }
        }
    }
}

fn expand_transitive_const_establishments(resolved: &mut Resolved, i: usize) {
    for (path, _) in resolved.entries[i].const_establishments.clone() {
        let Some((const_name, establishes)) = delegated_establishments(resolved, &path) else {
            continue;
        };
        for (other, ty) in establishes {
            let other_path = format!("{const_name}.{other}");
            let own = &mut resolved.entries[i].const_establishments;
            if !has(own, &other_path) {
                own.push((other_path, ty));
            }
        }
    }
}

fn close_const_establishments(resolved: &mut Resolved) {
    loop {
        let mut changed = false;
        for i in 0..resolved.entries.len() {
            for dep in resolved.entries[i].unconditional_call_deps.clone() {
                let Some(callee) = resolved.get(&dep) else {
                    continue;
                };
                for (path, ty) in callee.const_establishments.clone() {
                    let own = &mut resolved.entries[i].const_establishments;
                    if !has(own, &path) {
                        own.push((path, ty));
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
}

fn lift_when_true_consts(resolved: &mut Resolved) {
    for i in 0..resolved.entries.len() {
        for dep in resolved.entries[i].when_true_call_deps.clone() {
            let Some(callee) = resolved.get(&dep) else {
                continue;
            };
            for (path, ty) in callee.const_establishments.clone() {
                let own = &mut resolved.entries[i].when_true_consts;
                if !has(own, &path) {
                    own.push((path, ty));
                }
            }
        }
    }
}

fn close_param_halts(resolved: &mut Resolved) {
    loop {
        let mut changed = false;
        for i in 0..resolved.entries.len() {
            if resolved.entries[i].halts_via_param.is_some() {
                continue;
            }
            if let Some(ivar) = resolved.param_halt_ivar(&resolved.entries[i]) {
                resolved.entries[i].halts_via_param = Some(ivar);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

fn close_block_truthy(resolved: &mut Resolved) {
    loop {
        let mut changed = false;
        for i in 0..resolved.entries.len() {
            let entry = &resolved.entries[i];
            if entry.when_true_block_truthy {
                continue;
            }
            if !entry
                .block_forward_deps
                .iter()
                .any(|dep| resolved.get(dep).is_some_and(|e| e.when_true_block_truthy))
            {
                continue;
            }
            resolved.entries[i].when_true_block_truthy = true;
            changed = true;
        }
        if !changed {
            break;
        }
    }
}

fn apply_disjunction_block_truthy(resolved: &mut Resolved) {
    for i in 0..resolved.entries.len() {
        let entry = &resolved.entries[i];
        if entry.when_true_block_truthy || entry.conditional_block_truthy.is_some() {
            continue;
        }
        let Some((last, earlier)) = entry.block_disjunction.split_last() else {
            continue;
        };
        if earlier.is_empty() {
            continue;
        }
        let Some(gate) = resolved.halting_ivar(last) else {
            continue;
        };
        if !earlier.iter().all(|keys| {
            keys.iter()
                .any(|k| resolved.get(k).is_some_and(|e| e.when_true_block_truthy))
        }) {
            continue;
        }
        resolved.entries[i].conditional_block_truthy = Some(gate);
    }
}

fn apply_block_call_establishments(resolved: &mut Resolved) {
    for i in 0..resolved.entries.len() {
        for site in resolved.entries[i].block_call_establishments.clone() {
            let callees: Vec<&Entry> = site.keys.iter().filter_map(|k| resolved.get(k)).collect();
            if callees.is_empty() {
                continue;
            }
            let site_gate = if site.halt_keys.is_empty() {
                None
            } else {
                match resolved.halting_ivar(&site.halt_keys) {
                    Some(gate) => Some(gate),
                    None => continue,
                }
            };
            let gate = if callees.iter().all(|c| c.when_true_block_truthy) {
                site_gate
            } else {
                let Some(gate) = common_block_truthy_gate(&callees) else {
                    continue;
                };
                if site_gate.as_ref().is_some_and(|s| *s != gate) {
                    continue;
                }
                Some(gate)
            };
            let entry = &mut resolved.entries[i];
            for (path, ty) in &site.consts {
                match &gate {
                    Some(gate) => {
                        if !has(&entry.conditional_const_returns, path) {
                            let spec = Spec {
                                gate: Gate::Ivar(gate.clone()),
                                ty: ty.clone(),
                            };
                            entry.conditional_const_returns.push((path.clone(), spec));
                        }
                    }
                    None => {
                        if !has(&entry.when_true_consts, path) {
                            entry.when_true_consts.push((path.clone(), ty.clone()));
                        }
                    }
                }
            }
        }
    }
}

fn common_block_truthy_gate(callees: &[&Entry]) -> Option<String> {
    let mut symbols: Vec<&String> = Vec::new();
    for callee in callees {
        match &callee.conditional_block_truthy {
            Some(gate) => {
                if !symbols.contains(&gate) {
                    symbols.push(gate);
                }
            }
            None if callee.when_true_block_truthy => {}
            None => return None,
        }
    }
    (symbols.len() == 1).then(|| symbols[0].clone())
}

fn apply_disjunction_facts(resolved: &mut Resolved) {
    for i in 0..resolved.entries.len() {
        for operands in resolved.entries[i].disjunction_chains.clone() {
            let Some((last, earlier)) = operands.split_last() else {
                continue;
            };
            let Some(gate) = resolved.halting_ivar(last) else {
                continue;
            };
            let per_operand: Vec<Vec<(String, String)>> = earlier
                .iter()
                .map(|keys| resolved.unhalted_truthy_facts(keys, &gate))
                .collect();
            if per_operand.is_empty() || per_operand.iter().any(Vec::is_empty) {
                continue;
            }
            let mut common = per_operand[0].clone();
            for facts in &per_operand[1..] {
                common.retain(|(path, ty)| get(facts, path.as_str()) == Some(ty));
            }
            let returns = &mut resolved.entries[i].conditional_const_returns;
            for (path, ty) in common {
                if !has(returns, &path) {
                    let spec = Spec {
                        gate: Gate::Ivar(gate.clone()),
                        ty,
                    };
                    returns.push((path, spec));
                }
            }
        }
    }
}

fn gate_establishes_consts_on_delegation(resolved: &mut Resolved) {
    for i in 0..resolved.entries.len() {
        let entry = &resolved.entries[i];
        if entry.singleton
            || entry.establishes_consts.is_empty()
            || !entry.method_name.ends_with('=')
        {
            continue;
        }
        let singleton = format!("{}.{}", entry.class_name, entry.method_name);
        if resolved
            .get(&singleton)
            .is_some_and(|s| s.delegates_to_instance)
        {
            continue;
        }
        resolved.entries[i].establishes_consts.clear();
    }
}

fn str_map<'a>(pairs: impl Iterator<Item = (&'a String, &'a String)>) -> Value {
    Value::Map(
        pairs
            .map(|(k, v)| (Value::from(k.as_str()), Value::from(v.as_str())))
            .collect(),
    )
}

fn sorted(pairs: &[(String, String)]) -> Vec<(&String, &String)> {
    let mut pairs: Vec<(&String, &String)> = pairs.iter().map(|(k, v)| (k, v)).collect();
    pairs.sort_by(|a, b| a.0.cmp(b.0));
    pairs
}

fn branch(
    ivars: &[(String, String)],
    self_type: Option<&String>,
    consts: &[(String, String)],
    methods: &[(String, String)],
) -> Vec<(Value, Value)> {
    let mut branch = Vec::new();
    if !ivars.is_empty() {
        branch.push(("ivars".into(), str_map(sorted(ivars).into_iter())));
    }
    if !consts.is_empty() {
        branch.push(("consts".into(), str_map(sorted(consts).into_iter())));
    }
    if !methods.is_empty() {
        branch.push(("methods".into(), str_map(sorted(methods).into_iter())));
    }
    if let Some(self_type) = self_type.filter(|s| !s.is_empty()) {
        branch.push(("self".into(), Value::from(self_type.as_str())));
    }
    branch
}

fn gated(specs: &[(String, Spec)]) -> Value {
    let mut specs: Vec<&(String, Spec)> = specs.iter().collect();
    specs.sort_by(|a, b| a.0.cmp(&b.0));
    Value::Map(
        specs
            .into_iter()
            .map(|(path, spec)| {
                let Gate::Ivar(gate) = &spec.gate else {
                    unreachable!("an unresolved gate")
                };
                let spec = Value::Map(vec![
                    ("gate_ivar".into(), Value::from(gate.as_str())),
                    ("type".into(), Value::from(spec.ty.as_str())),
                ]);
                (Value::from(path.as_str()), spec)
            })
            .collect(),
    )
}

fn serialize_entry(entry: &Entry) -> Value {
    let mut row: Vec<(Value, Value)> = vec![
        ("class".into(), Value::from(entry.class_name.as_str())),
        ("method".into(), Value::from(entry.method_name.as_str())),
    ];
    let mut unconditional: Vec<(Value, Value)> = Vec::new();
    if !entry.ivars.is_empty() {
        let ivars: Vec<(String, String)> = entry
            .ivars
            .iter()
            .map(|(k, t)| (k.clone(), t.text.clone()))
            .collect();
        unconditional.extend(branch(&ivars, entry.self_type_string.as_ref(), &[], &[]));
    }
    if !entry.returns_establishes.is_empty() {
        let mut names = entry.returns_establishes.clone();
        names.sort();
        let names = Value::Seq(names.into_iter().map(Value::from).collect());
        unconditional.push((
            "returns".into(),
            Value::Map(vec![("establishes".into(), names)]),
        ));
    }
    if !entry.param_establishments.is_empty() {
        let mut params: Vec<&(usize, Vec<(String, String)>)> =
            entry.param_establishments.iter().collect();
        params.sort_by_key(|(i, _)| *i);
        let params = params
            .into_iter()
            .map(|(i, attrs)| (Value::Int(*i as i64), str_map(sorted(attrs).into_iter())))
            .collect();
        unconditional.push(("params".into(), Value::Map(params)));
    }
    if !entry.establishes_consts.is_empty() {
        unconditional.push((
            "establishes_consts".into(),
            str_map(sorted(&entry.establishes_consts).into_iter()),
        ));
    }
    if !entry.const_establishments.is_empty() {
        unconditional.push((
            "consts".into(),
            str_map(sorted(&entry.const_establishments).into_iter()),
        ));
    }
    if !unconditional.is_empty() {
        row.push(("unconditional".into(), Value::Map(unconditional)));
    }
    let mut effects: Vec<(Value, Value)> = Vec::new();
    if !entry.may_write_ivars.is_empty() {
        let mut names = entry.may_write_ivars.clone();
        names.sort();
        effects.push((
            "may_write".into(),
            Value::Seq(names.into_iter().map(Value::from).collect()),
        ));
    }
    if let Some(ivar) = &entry.returns_ivar {
        effects.push(("returns_ivar".into(), Value::from(ivar.as_str())));
    }
    if entry.runs_block {
        effects.push(("runs_block".into(), "once".into()));
    }
    if !effects.is_empty() {
        row.push(("effects".into(), Value::Map(effects)));
    }
    if !entry.conditional_returns.is_empty() {
        row.push((
            "conditional_returns".into(),
            gated(&entry.conditional_returns),
        ));
    }
    if !entry.conditional_const_returns.is_empty() {
        row.push((
            "conditional_const_returns".into(),
            gated(&entry.conditional_const_returns),
        ));
    }
    if let Some(gate) = &entry.conditional_block_truthy {
        row.push((
            "conditional_block_truthy".into(),
            Value::Map(vec![("gate_ivar".into(), Value::from(gate.as_str()))]),
        ));
    }
    if !(entry.when_true_ivars.is_empty()
        && entry.when_true_methods.is_empty()
        && entry.when_true_consts.is_empty()
        && !entry.when_true_block_truthy)
    {
        let mut when_true = branch(
            &entry.when_true_ivars,
            entry.when_true_self_type_string.as_ref(),
            &entry.when_true_consts,
            &entry.when_true_methods,
        );
        if entry.when_true_block_truthy {
            when_true.push(("block_truthy".into(), Value::Bool(true)));
        }
        row.push(("when_true".into(), Value::Map(when_true)));
    }
    Value::Map(row)
}

fn facts_row(row: &mut Vec<(Value, Value)>, name: &str, facts: &BTreeMap<String, String>) {
    if !facts.is_empty() {
        row.push((name.into(), str_map(facts.iter())));
    }
}

impl Output {
    fn is_empty(&self) -> bool {
        self.entries.is_empty()
            && self.method_entry_facts.is_empty()
            && self.argument_entry_facts.is_empty()
            && self.unreached_definitions.is_empty()
            && self.conditional_definitions.is_empty()
    }

    /// `Writer#dump`, or `None` where `Runner#write` deletes the sidecar.
    pub fn dump(&self) -> Option<String> {
        if self.is_empty() {
            return None;
        }
        let mut entries: Vec<&Entry> = self.entries.iter().collect();
        entries.sort_by(|a, b| {
            (&a.class_name, a.singleton, &a.method_name).cmp(&(
                &b.class_name,
                b.singleton,
                &b.method_name,
            ))
        });
        let mut document: Vec<(Value, Value)> = vec![
            ("version".into(), Value::Int(1)),
            (
                "postconditions".into(),
                Value::Seq(entries.into_iter().map(serialize_entry).collect()),
            ),
        ];
        if !self.method_entry_facts.is_empty() {
            let rows = self
                .method_entry_facts
                .iter()
                .map(|(key, facts)| {
                    let (class_name, method_name) = key.split_once('#').unwrap_or((key, ""));
                    let mut row = vec![
                        ("class".into(), Value::from(class_name)),
                        ("method".into(), Value::from(method_name)),
                    ];
                    facts_row(&mut row, "self_methods", &facts.self_methods);
                    facts_row(&mut row, "consts", &facts.consts);
                    facts_row(&mut row, "ivars", &facts.ivars);
                    Value::Map(row)
                })
                .collect();
            document.push(("method_entry_facts".into(), Value::Seq(rows)));
        }
        if !self.argument_entry_facts.is_empty() {
            let mut rows = Vec::new();
            for (key, partitions) in &self.argument_entry_facts {
                let (class_name, method_name) = key.split_once('#').unwrap_or((key, ""));
                let mut partitions: Vec<&Partition> = partitions.iter().collect();
                partitions.sort_by(|a, b| (&a.param, &a.pattern).cmp(&(&b.param, &b.pattern)));
                for partition in partitions {
                    let mut row = vec![
                        ("class".into(), Value::from(class_name)),
                        ("method".into(), Value::from(method_name)),
                        ("param".into(), Value::from(partition.param.as_str())),
                        ("pattern".into(), Value::from(partition.pattern.as_str())),
                    ];
                    facts_row(&mut row, "consts", &partition.consts);
                    facts_row(&mut row, "ivars", &partition.ivars);
                    rows.push(Value::Map(row));
                }
            }
            document.push(("argument_entry_facts".into(), Value::Seq(rows)));
        }
        let names =
            |names: &[String]| Value::Seq(names.iter().map(|n| Value::from(n.as_str())).collect());
        if !self.unreached_definitions.is_empty() {
            document.push((
                "unreached_definitions".into(),
                names(&self.unreached_definitions),
            ));
        }
        if !self.conditional_definitions.is_empty() {
            document.push((
                "conditional_definitions".into(),
                names(&self.conditional_definitions),
            ));
        }
        Some(yaml_emit::dump(&Value::Map(document)))
    }
}

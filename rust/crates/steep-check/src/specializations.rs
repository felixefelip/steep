//! `Steep::Specializations::Store`: the per-argument-tuple facts the
//! `sig/generated/.steep_specializations.yml` sidecar records (returns,
//! declarations, `self`s, receiver types, exits, the class states the load
//! leaves and each file starts with) and the bodies harvested blocks define,
//! as `Specializations.load` reads them. Types are kept as written; `parse`
//! reads one the way `Store#parse` does, where it is asked for.

use steep_types::collections::HashMap;

use steep_rbs::definition::Res;
use steep_types::TypeId;

use crate::construction::UNSUPPORTED;
use crate::factory::Factory;
use crate::postconditions::Raw;

mod kept;
mod reads;

pub use kept::{Keeper, Kept, KeptKey};
pub use reads::{Answer, Question, Reads};

/// `DEFAULT_SIDECAR_PATH`.
pub const SIDECAR_PATH: &str = "sig/generated/.steep_specializations.yml";

/// `HarvestedMethods::DEFAULT_OUTPUT_PATH`.
pub const HARVESTED_PATH: &str = "sig/generated/.steep_defined_methods.yml";

pub(crate) const SCHEMA_VERSION: i64 = 1;

const NAME_ERROR_OUTCOMES: &[&str] = &["resolves", "raises"];

/// Entries in the order the sidecar writes them, with an index by key.
#[derive(Clone, Debug)]
pub struct Ordered<V> {
    pub entries: Vec<(String, V)>,
    index: HashMap<String, usize>,
}

impl<V> Default for Ordered<V> {
    fn default() -> Self {
        Ordered {
            entries: Vec::new(),
            index: HashMap::default(),
        }
    }
}

impl<V> Ordered<V> {
    fn push(&mut self, key: String, value: V) {
        match self.index.get(&key) {
            Some(&at) => self.entries[at].1 = value,
            None => {
                self.index.insert(key.clone(), self.entries.len());
                self.entries.push((key, value));
            }
        }
    }

    pub fn get(&self, key: &str) -> Option<&V> {
        self.index.get(key).map(|&at| &self.entries[at].1)
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

/// `Specializations::Store`, as a sidecar holds it.
#[derive(Clone, Debug, Default)]
pub struct Store {
    pub methods: Ordered<Ordered<Raw>>,
    pub declarations: Ordered<String>,
    pub selves: Ordered<Vec<String>>,
    /// By site, made absolute against the project dir.
    pub receivers: Ordered<Vec<String>>,
    pub exits: Ordered<Ordered<Raw>>,
    /// `persisted["loaded"]` and `persisted["entering"]`, as written.
    pub loaded: Option<Raw>,
    pub entering: Option<Raw>,
    /// `HarvestedMethods.bodies`: the methods each block defines, by site.
    pub bodies: Ordered<Vec<String>>,
}

/// Each class's ivars, as a sidecar records class states.
pub type ClassStates = Vec<(String, Vec<(String, Value)>)>;

/// `ObjectStates::Exit`, as `parse_exit` reads one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Exit {
    pub ivars: Vec<(String, Value)>,
    /// The type of each ivar the body was entered knowing and leaves with a
    /// value that is not known, where it says more than the declaration.
    pub typed: Vec<(String, Value)>,
    pub classes: ClassStates,
    pub params: Vec<(String, Value)>,
    pub keeps_self: bool,
    pub name_error: Option<String>,
    /// What the body stores in each ivar of `self` it assigns, `None` where
    /// that is not known. Only the run that found it reads it.
    pub writes: Option<Vec<(String, Value)>>,
}

/// A type a sidecar holds: one the port has, or one it has no form for
/// (a `ClosedProc`, a class as a record key).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Value {
    Type(TypeId),
    Unrepresentable,
}

/// `exit` spelled so that two exits Steep's `==` holds equal are written alike.
pub(crate) fn exit_equality(steep: &mut crate::types::Steep, exit: &Exit) -> Exit {
    let mut values = |values: &[(String, Value)]| -> Vec<(String, Value)> {
        let mut values: Vec<(String, Value)> = values
            .iter()
            .map(|(name, value)| {
                let value = match value {
                    Value::Type(ty) => Value::Type(steep.equality_key(*ty)),
                    Value::Unrepresentable => Value::Unrepresentable,
                };
                (name.clone(), value)
            })
            .collect();
        values.sort_by(|a, b| a.0.cmp(&b.0));
        values
    };
    Exit {
        ivars: values(&exit.ivars),
        typed: values(&exit.typed),
        classes: exit
            .classes
            .iter()
            .map(|(name, ivars)| (name.clone(), values(ivars)))
            .collect(),
        params: values(&exit.params),
        writes: exit.writes.as_deref().map(&mut values),
        ..exit.clone()
    }
}

fn expand_path(site: &str, base_dir: &str) -> String {
    if site.starts_with('/') {
        site.to_string()
    } else {
        format!("{}/{site}", base_dir.trim_end_matches('/'))
    }
}

fn strings(raw: &Raw) -> Option<Vec<String>> {
    match raw {
        Raw::Array(items) => items
            .iter()
            .map(|item| item.str().map(str::to_string))
            .collect(),
        _ => None,
    }
}

impl Store {
    /// `Store.from_hash` of the sidecar, with `HarvestedMethods.bodies` of
    /// the harvested methods file.
    pub fn from_raw(sidecar: Option<&Raw>, harvested: Option<&Raw>, base_dir: &str) -> Store {
        let mut store = Store {
            bodies: bodies(harvested, base_dir),
            ..Store::default()
        };
        let Some(raw) = sidecar else { return store };
        if let Raw::Int(version) = raw.get("version") {
            if *version != SCHEMA_VERSION {
                return Store::default();
            }
        }
        for (key, entries) in raw.get("methods").pairs() {
            let (Some(key), Raw::Hash(entries)) = (key.str(), entries) else {
                continue;
            };
            let mut kept = Ordered::default();
            for (argument_key, ty) in entries {
                if let (Some(argument_key), Raw::Str(_) | Raw::Hash(_) | Raw::Array(_)) =
                    (argument_key.str(), ty)
                {
                    kept.push(argument_key.to_string(), ty.clone());
                }
            }
            store.methods.push(key.to_string(), kept);
        }
        for (key, ty) in raw.get("declarations").pairs() {
            if let (Some(key), Some(ty)) = (key.str(), ty.str()) {
                store.declarations.push(key.to_string(), ty.to_string());
            }
        }
        for (key, types) in raw.get("selves").pairs() {
            if let (Some(key), Some(types)) = (key.str(), strings(types)) {
                store.selves.push(key.to_string(), types);
            }
        }
        for (site, types) in raw.get("receivers").pairs() {
            if let (Some(site), Some(types)) = (site.str(), strings(types)) {
                store.receivers.push(expand_path(site, base_dir), types);
            }
        }
        for (key, entries) in raw.get("exits").pairs() {
            let (Some(key), Raw::Hash(entries)) = (key.str(), entries) else {
                continue;
            };
            let mut kept = Ordered::default();
            for (argument_key, exit) in entries {
                if let Some(argument_key) = argument_key.str() {
                    kept.push(argument_key.to_string(), exit.clone());
                }
            }
            store.exits.push(key.to_string(), kept);
        }
        store.loaded = Some(raw.get("loaded").clone()).filter(|r| matches!(r, Raw::Hash(_)));
        store.entering = Some(raw.get("entering").clone()).filter(|r| matches!(r, Raw::Hash(_)));
        store
    }

    /// `Store#empty?`.
    pub fn is_empty(&self) -> bool {
        self.methods.is_empty()
            && self.exits.is_empty()
            && self.declarations.is_empty()
            && self.selves.is_empty()
    }
}

/// `HarvestedMethods.bodies`: each method a harvested block defines, by
/// the block's site, sorted.
fn bodies(harvested: Option<&Raw>, base_dir: &str) -> Ordered<Vec<String>> {
    let mut bodies: Ordered<Vec<String>> = Ordered::default();
    let Some(harvested) = harvested else {
        return bodies;
    };
    for (key, signature) in harvested.get("methods").pairs() {
        let (Some(key), Some(block)) = (key.str(), signature.get("block").str()) else {
            continue;
        };
        let site = expand_path(block, base_dir);
        let mut keys = bodies.get(&site).cloned().unwrap_or_default();
        keys.push(key.to_string());
        bodies.push(site, keys);
    }
    for (_, keys) in bodies.entries.iter_mut() {
        keys.sort();
    }
    bodies
}

/// `Specializations.method_key_parts`: the owner, and whether the method
/// is a singleton one.
fn method_key_parts(key: &str) -> (&str, bool) {
    match key.rfind(['.', '#']) {
        Some(at) => (&key[..at], &key[at..at + 1] == "."),
        None => ("", false),
    }
}

/// `Store#parse` and what it reads through, on a factory.
pub struct Parser<'f, 'a> {
    pub factory: &'f mut Factory<'a>,
}

impl Parser<'_, '_> {
    /// `owner_type_params`: the type parameters of the class an instance
    /// method `key` is defined in.
    pub fn owner_type_params(&mut self, key: &str) -> Vec<String> {
        let (owner, singleton) = method_key_parts(key);
        if singleton {
            return Vec::new();
        }
        let name = format!("::{owner}");
        let symbols = self.factory.builder.env().class_type_param_names(&name);
        let types = self.factory.builder.types_mut();
        symbols
            .into_iter()
            .map(|symbol| types.text(symbol).to_string())
            .collect()
    }

    /// `Store#parse`: `None` where the entry does not parse.
    pub fn parse(&mut self, key: &str, raw: &Raw) -> Res<Option<Value>> {
        match raw {
            Raw::Hash(_) => self.parse_state(key, raw),
            Raw::Array(items) => {
                let mut types = Vec::new();
                let mut unrepresentable = false;
                for item in items {
                    match self.parse(key, item)? {
                        Some(Value::Type(ty)) => types.push(ty),
                        Some(Value::Unrepresentable) => unrepresentable = true,
                        None => return Ok(None),
                    }
                }
                if unrepresentable {
                    return Ok(Some(Value::Unrepresentable));
                }
                let k = self.factory.steep.k.tuple;
                Ok(Some(Value::Type(self.factory.steep.intern(k, "", &types))))
            }
            Raw::Str(text) => Ok(self.parse_text(key, text).map(Value::Type)),
            _ => Ok(None),
        }
    }

    fn parse_text(&mut self, key: &str, text: &str) -> Option<TypeId> {
        let variables = self.owner_type_params(key);
        let types = self.factory.builder.types_mut();
        let parsed =
            steep_rbs::fragment::parse_type_with_variables(text, &variables, types).ok()??;
        let ty = self.factory.ty(parsed.ty);
        Some(absolute_names(&mut self.factory.steep, ty))
    }

    fn parse_state(&mut self, key: &str, raw: &Raw) -> Res<Option<Value>> {
        let has = |name: &str| raw.pairs().iter().any(|(k, _)| k.str() == Some(name));
        if has("proc") {
            return self.parse_closed_proc(key, raw);
        }
        if has("record") {
            return self.parse_record(key, raw.get("record"));
        }
        if let Some(name) = raw.get("anonymous_class").str() {
            let name = if name.starts_with("::") {
                name.to_string()
            } else {
                format!("::{name}")
            };
            let k = self.factory.steep.k.anonymous_class;
            return Ok(Some(Value::Type(self.factory.steep.intern(k, &name, &[]))));
        }
        let back = self.parse(key, raw.get("class"))?;
        let mut ivars = Vec::new();
        let mut missing = false;
        let mut unrepresentable = false;
        for (name, value) in raw.get("ivars").pairs() {
            let Some(name) = name.str() else { continue };
            match self.parse(key, value)? {
                Some(Value::Type(ty)) => ivars.push((name.to_string(), ty)),
                Some(Value::Unrepresentable) => unrepresentable = true,
                None => missing = true,
            }
        }
        let back = match back {
            Some(Value::Type(back))
                if self.factory.steep.kind(back) == self.factory.steep.k.name_instance =>
            {
                back
            }
            Some(Value::Unrepresentable) => return Ok(Some(Value::Unrepresentable)),
            _ => return Ok(None),
        };
        if missing {
            return Ok(None);
        }
        let contents = match raw.get("contents") {
            Raw::Nil => None,
            contents => match self.parse(key, contents)? {
                Some(Value::Type(ty))
                    if self.factory.steep.kind(ty) == self.factory.steep.k.record =>
                {
                    Some(ty)
                }
                Some(Value::Unrepresentable) => {
                    unrepresentable = true;
                    None
                }
                _ => None,
            },
        };
        if unrepresentable {
            return Ok(Some(Value::Unrepresentable));
        }
        Ok(Some(Value::Type(object_state(
            &mut self.factory.steep,
            back,
            contents,
            ivars,
        ))))
    }

    /// `parse_closed_proc`: a proc, the closed block it was made from and
    /// what each outer local the block reads held. Whether the block reads
    /// back as a closed one (`Yields.parsed_block`) is not checked: the
    /// sidecar only ever writes one that did.
    fn parse_closed_proc(&mut self, key: &str, raw: &Raw) -> Res<Option<Value>> {
        let proc = match self.parse(key, raw.get("proc"))? {
            Some(Value::Type(proc))
                if self.factory.steep.kind(proc) == self.factory.steep.k.proc =>
            {
                proc
            }
            Some(Value::Unrepresentable) => return Ok(Some(Value::Unrepresentable)),
            _ => return Ok(None),
        };
        let Some(captures) = self.values(key, raw.get("captures"))? else {
            return Ok(None);
        };
        let mut types = Vec::new();
        for (name, value) in captures {
            match value {
                Value::Type(ty) => types.push((name.trim_start_matches(':').to_string(), ty)),
                Value::Unrepresentable => return Ok(Some(Value::Unrepresentable)),
            }
        }
        let Some(source) = raw.get("block").str() else {
            return Ok(None);
        };
        let source = source.to_string();
        Ok(Some(Value::Type(
            self.factory.steep.closed_proc(proc, &source, types),
        )))
    }

    fn parse_record(&mut self, key: &str, raw: &Raw) -> Res<Option<Value>> {
        let Raw::Hash(pairs) = raw else {
            return Ok(None);
        };
        let mut fields = Vec::new();
        let mut unrepresentable = false;
        for (written, value) in pairs {
            let Some(written) = written.str() else {
                return Ok(None);
            };
            let types = self.factory.builder.types_mut();
            let Ok(Some(parsed)) =
                steep_rbs::fragment::parse_type(written.trim_start_matches('?'), false, types)
            else {
                return Ok(None);
            };
            let literal = self.factory.ty(parsed.ty);
            let steep = &self.factory.steep;
            let atom = if steep.kind(literal) == steep.k.literal {
                Some(steep.types.text(steep.atom(literal)).to_string())
            } else if steep.kind(literal) == steep.k.singleton {
                let name = steep.types.text(steep.atom(literal));
                Some(format!("c:::{}", name.trim_start_matches("::")))
            } else {
                return Ok(None);
            };
            match self.parse(key, value)? {
                Some(Value::Type(ty)) => {
                    if let Some(atom) = atom {
                        let kind = if written.starts_with('?') {
                            self.factory.steep.k.optional_field
                        } else {
                            self.factory.steep.k.field
                        };
                        fields.push(self.factory.steep.intern(kind, &atom, &[ty]));
                    }
                }
                Some(Value::Unrepresentable) => unrepresentable = true,
                None => return Ok(None),
            }
        }
        if unrepresentable {
            return Ok(Some(Value::Unrepresentable));
        }
        let k = self.factory.steep.k.record;
        Ok(Some(Value::Type(self.factory.steep.intern(k, "", &fields))))
    }

    /// `Store#parse_exit`.
    pub fn parse_exit(&mut self, key: &str, raw: &Raw) -> Res<Option<Exit>> {
        let Some(ivars) = self.values(key, raw.get("ivars"))? else {
            return Ok(None);
        };
        let mut classes = Vec::new();
        for (name, written) in raw.get("classes").pairs() {
            let Some(name) = name.to_s() else {
                return Ok(None);
            };
            let Some(values) = self.values(key, written)? else {
                return Ok(None);
            };
            classes.push((name, values));
        }
        let Some(params) = self.values(key, raw.get("params"))? else {
            return Ok(None);
        };
        let Some(typed) = self.values(key, raw.get("typed"))? else {
            return Ok(None);
        };
        let name_error = raw
            .get("name_error")
            .str()
            .filter(|outcome| NAME_ERROR_OUTCOMES.contains(outcome))
            .map(str::to_string);
        Ok(Some(Exit {
            ivars,
            typed,
            classes,
            params,
            keeps_self: matches!(raw.get("keeps_self"), Raw::Bool(true)),
            name_error,
            writes: None,
        }))
    }

    fn values(&mut self, key: &str, written: &Raw) -> Res<Option<Vec<(String, Value)>>> {
        let mut values = Vec::new();
        for (name, value) in written.pairs() {
            let Some(name) = name.to_s() else {
                return Ok(None);
            };
            match self.parse(key, value)? {
                Some(value) => values.push((name, value)),
                None => return Ok(None),
            }
        }
        Ok(Some(values))
    }

    /// `persisted_classes`: each class's ivars, a class whose ivars do not
    /// all parse left out.
    pub fn persisted_classes(&mut self, raw: Option<&Raw>) -> Res<ClassStates> {
        let mut classes = Vec::new();
        for (name, ivars) in raw.map_or(&[][..], Raw::pairs) {
            let (Some(name), Raw::Hash(_)) = (name.to_s(), ivars) else {
                continue;
            };
            let relative = name.trim_start_matches("::");
            let key = format!("{relative}.__state__");
            if let Some(values) = self.values(&key, ivars)? {
                let name = if name.starts_with("::") {
                    name
                } else {
                    format!("::{name}")
                };
                classes.push((name, values));
            }
        }
        Ok(classes)
    }

    /// `Store#receiver_type`: the union of what each call naming the reader
    /// at `site` was given.
    pub fn receiver_type(&mut self, site: &str, raws: &[String]) -> Res<Option<Value>> {
        let mut types = Vec::new();
        let mut unrepresentable = false;
        for raw in raws {
            match self.parse(site, &Raw::Str(raw.clone()))? {
                Some(Value::Type(ty)) => types.push(ty),
                Some(Value::Unrepresentable) => unrepresentable = true,
                None => return Ok(None),
            }
        }
        if unrepresentable {
            return Ok(Some(Value::Unrepresentable));
        }
        Ok(Some(Value::Type(self.factory.steep.union(&types))))
    }
}

/// `ObjectState.new(back_type:, ivars:, contents:)`, a state even with
/// nothing in it.
fn object_state(
    steep: &mut crate::types::Steep,
    back: TypeId,
    contents: Option<TypeId>,
    mut ivars: Vec<(String, TypeId)>,
) -> TypeId {
    ivars.sort_by(|a, b| a.0.cmp(&b.0));
    let names: Vec<&str> = ivars.iter().map(|(name, _)| name.as_str()).collect();
    let mut kids = vec![back];
    kids.extend(contents);
    kids.extend(ivars.iter().map(|(_, value)| *value));
    let flag = u8::from(contents.is_some());
    let k = steep.k.object_state;
    steep.intern(k, &format!("{flag}|{}", names.join(",")), &kids)
}

/// `map_type_name { |name| name.absolute! }`.
fn absolute_names(steep: &mut crate::types::Steep, ty: TypeId) -> TypeId {
    let kind = steep.kind(ty);
    let kids: Vec<TypeId> = steep.kids(ty).to_vec();
    let moved: Vec<TypeId> = kids.iter().map(|&kid| absolute_names(steep, kid)).collect();
    let k = steep.k;
    let named = [k.name_instance, k.singleton, k.interface, k.alias].contains(&kind);
    let atom = steep.types.text(steep.atom(ty)).to_string();
    if named && !atom.starts_with("::") {
        return steep.intern(kind, &format!("::{atom}"), &moved);
    }
    if moved == kids {
        return ty;
    }
    steep.intern(kind, &atom, &moved)
}

/// The error a reader raises for a type the port has no form for.
pub fn unrepresentable() -> String {
    format!("{UNSUPPORTED} a specialization type the port has no form for")
}

/// The body a check substitutes, as `Store#active` keys it: the `def`'s
/// file and offset, and the method a harvested block is checked as.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct NodeKey {
    pub path: String,
    pub offset: u32,
    pub harvested: Option<String>,
    /// The method the Runner checks the body as, which the store does not
    /// match on.
    pub key: String,
}

/// What each class body left its hash memos holding, by class: an ivar
/// the env does not know is `None`, as Ruby's `env[ivar]` is `nil`.
pub type ClassExits = indexmap::IndexMap<String, Vec<(String, Option<TypeId>)>>;

/// What `Specializations::Runner` has found so far, typed, which its store
/// reads ahead of a sidecar's text.
#[derive(Default)]
pub struct RunState {
    /// `typed`: each return found, by method and argument key.
    pub typed: HashMap<String, Vec<(String, TypeId)>>,
    /// `@exits`.
    pub exits: HashMap<String, Vec<(String, Exit)>>,
    /// `@class_exits`: what a class body left each class's ivars holding.
    pub class_exits: ClassExits,
    /// `@demanded`: the exit and the return each demanded check answered.
    pub demanded: HashMap<(String, String), (Option<Exit>, Option<TypeId>)>,
    /// The store's `loaded` and `entering`: what `@file_states` held when
    /// the Runner last built one.
    pub loaded: Vec<(String, crate::type_env::ClassState)>,
    pub entering: HashMap<String, Vec<(String, crate::type_env::ClassState)>>,
    /// `@receivers`: the types each call naming a reader was given, by site.
    pub receivers: HashMap<String, Vec<String>>,
    /// `HarvestedMethods#bodies`: the methods each adopted block is the
    /// body of, by the block's site.
    pub bodies: Vec<(String, Vec<String>)>,
    /// What the assignments of a local a harvested method's block captures
    /// give it, by method and local, or `None` where one is not known. A
    /// local that is not here has not been read as assigned yet.
    pub written_locals: std::collections::BTreeMap<(String, String), Option<Vec<TypeId>>>,
    /// `@kept`, cleared whenever the receivers move.
    pub kept: HashMap<KeptKey, Kept>,
    /// `@keepers`, kept for the whole run.
    pub keepers: HashMap<KeptKey, Keeper>,
}

impl RunState {
    pub fn exit(&self, key: &str, argument_key: &str) -> Option<&Exit> {
        self.exits
            .get(key)?
            .iter()
            .find(|(known, _)| known == argument_key)
            .map(|(_, exit)| exit)
    }

    pub fn store_exit(&mut self, key: &str, argument_key: &str, exit: Option<Exit>) {
        let entries = self.exits.entry(key.to_string()).or_default();
        let at = entries.iter().position(|(known, _)| known == argument_key);
        match (exit, at) {
            (Some(exit), Some(at)) => entries[at].1 = exit,
            (Some(exit), None) => entries.push((argument_key.to_string(), exit)),
            (None, Some(at)) => {
                entries.remove(at);
            }
            (None, None) => {}
        }
        if entries.is_empty() {
            self.exits.remove(key);
        }
    }
}

/// `Runner#demand_exit`: the exit a call needs before any generation has
/// checked its tuple, from a check made then and there.
pub trait Demand {
    fn demand(
        &self,
        builder: &mut crate::builder::Builder<'_>,
        key: &str,
        arguments: &crate::arguments::Arguments,
        in_checked_body: bool,
    ) -> Res<Option<Exit>>;

    /// `@keepers[key].call`: `key` computed again in the check that first
    /// kept it.
    fn keep_again(&self, builder: &mut crate::builder::Builder<'_>, key: &KeptKey) -> Res<Kept>;
}

/// `Source::OnlyDefs`: the `def`s a check keeps of the tree it checks, by
/// offset; every other `def` of that tree is left out. A source the check
/// parses for itself, such as a `class_eval` string, is not that tree.
#[derive(Clone)]
pub struct KeptDefs {
    pub tree: *const steep_syntax::Tree,
    pub offsets: steep_types::collections::HashSet<u32>,
}

/// What a check made by the Runner reads beyond a sidecar.
pub struct Live<'s> {
    pub state: &'s std::cell::RefCell<RunState>,
    /// `active`: the bodies this check substitutes, under the arguments
    /// each is checked for.
    pub active: Vec<(NodeKey, crate::arguments::Arguments)>,
    /// `None` checks the whole file.
    pub kept_defs: Option<KeptDefs>,
    pub demand: Option<&'s dyn Demand>,
    /// Where the check records each question it asks (`Store#reads`).
    pub reads: Option<&'s std::cell::RefCell<Reads>>,
    /// The file the check is of, where it checks one.
    pub file: Option<usize>,
}

/// A store as one check reads it: what it parses, kept for the check.
pub struct Reader<'s> {
    pub store: &'s Store,
    pub live: Option<Live<'s>>,
    loaded: std::cell::RefCell<Option<Vec<(String, crate::type_env::ClassState)>>>,
    receivers: std::cell::RefCell<HashMap<String, Option<TypeId>>>,
    returns: std::cell::RefCell<HashMap<(String, String), Option<TypeId>>>,
    declarations: std::cell::RefCell<HashMap<String, Option<TypeId>>>,
    selves: std::cell::RefCell<HashMap<String, Option<Vec<TypeId>>>>,
    /// `BlockRun.runs_in_place?` of each call site and method asked.
    pub in_place: std::cell::RefCell<HashMap<(String, String), bool>>,
    /// `Store#memoize` of `ClassMemos.value_memos`, by singleton.
    pub(crate) value_memos: std::cell::RefCell<HashMap<String, Vec<crate::class_memos::ValueMemo>>>,
    /// How deep the check is in computing a key another check first kept,
    /// whose reads Ruby records in that check's store instead.
    muted: std::cell::Cell<u32>,
}

impl<'s> Reader<'s> {
    pub fn new(store: &'s Store) -> Reader<'s> {
        Reader {
            store,
            live: None,
            loaded: std::cell::RefCell::new(None),
            receivers: std::cell::RefCell::new(HashMap::default()),
            returns: std::cell::RefCell::new(HashMap::default()),
            declarations: std::cell::RefCell::new(HashMap::default()),
            selves: std::cell::RefCell::new(HashMap::default()),
            in_place: std::cell::RefCell::new(HashMap::default()),
            value_memos: std::cell::RefCell::new(HashMap::default()),
            muted: std::cell::Cell::new(0),
        }
    }

    pub fn with_live(store: &'s Store, live: Live<'s>) -> Reader<'s> {
        Reader {
            live: Some(live),
            ..Reader::new(store)
        }
    }

    /// `Store#empty?`.
    pub fn is_empty(&self) -> bool {
        let empty = self.empty();
        self.record(Question::Empty, Answer::Bool(empty));
        empty
    }

    fn empty(&self) -> bool {
        self.store.is_empty()
            && self.live.as_ref().is_none_or(|live| {
                let state = live.state.borrow();
                live.active.is_empty() && state.typed.is_empty() && state.exits.is_empty()
            })
    }

    /// Whether a check under this store reads what `add_call` records of
    /// each call: one by the Runner always does, a sidecar's when it holds
    /// anything.
    pub fn reads_call_facts(&self) -> bool {
        self.live.is_some() || !self.empty()
    }

    /// Whether any exit is recorded, or one may be demanded.
    pub fn has_exits(&self) -> bool {
        !self.store.exits.is_empty()
            || self
                .live
                .as_ref()
                .is_some_and(|live| live.demand.is_some() || !live.state.borrow().exits.is_empty())
    }

    /// `Store#active_arguments`: the arguments the body at `offset` of
    /// `path` is checked under, a harvested block's included.
    pub fn active_arguments(
        &self,
        path: &str,
        offset: u32,
    ) -> Option<&crate::arguments::Arguments> {
        let live = self.live.as_ref()?;
        live.active
            .iter()
            .find(|(key, _)| key.path == path && key.offset == offset && key.harvested.is_none())
            .or_else(|| {
                live.active
                    .iter()
                    .find(|(key, _)| key.path == path && key.offset == offset)
            })
            .map(|(_, arguments)| arguments)
    }

    /// `Store#defined_method`: the method a block substituted at `offset`
    /// is checked as.
    pub fn defined_method(&self, path: &str, offset: u32) -> Option<&str> {
        let live = self.live.as_ref()?;
        live.active
            .iter()
            .find(|(key, _)| key.path == path && key.offset == offset && key.harvested.is_some())
            .and_then(|(key, _)| key.harvested.as_deref())
    }

    /// Whether `Source::OnlyDefs` leaves the `def` at `offset` of `tree` out.
    pub fn removed_def(&self, tree: &steep_syntax::Tree, offset: u32) -> bool {
        self.live
            .as_ref()
            .and_then(|live| live.kept_defs.as_ref())
            .is_some_and(|kept| std::ptr::eq(kept.tree, tree) && !kept.offsets.contains(&offset))
    }

    fn reads(&self) -> Option<&std::cell::RefCell<Reads>> {
        self.live.as_ref().and_then(|live| live.reads)
    }

    fn record(&self, question: Question, answer: Answer) {
        if self.muted.get() > 0 {
            return;
        }
        if let Some(reads) = self.reads() {
            reads.borrow_mut().record(question, answer);
        }
    }

    /// `Store#entered_classes` and `#loaded_classes`, asked of a check once
    /// it is done: what it started with of the classes it observed.
    pub fn record_classes(
        &self,
        path: &str,
        observed: &std::collections::BTreeSet<String>,
        started_loaded: bool,
        factory: &mut Factory,
    ) -> Res<()> {
        if self.reads().is_none() {
            return Ok(());
        }
        let entered = reads::among(&self.entering(path, factory)?, observed);
        self.record(
            Question::EnteredClasses(path.to_string(), observed.clone()),
            Answer::States(entered),
        );
        if started_loaded {
            let loaded = reads::among(&self.loaded(factory)?, observed);
            self.record(
                Question::LoadedClasses(observed.clone()),
                Answer::States(loaded),
            );
        }
        Ok(())
    }

    /// `Store#answer`: `question` asked again.
    pub fn answer(
        &self,
        question: &Question,
        handed: &HashMap<String, crate::arguments::Arguments>,
        builder: &mut crate::builder::Builder<'_>,
    ) -> Res<Answer> {
        let factory = &mut builder.factory;
        Ok(match question {
            Question::Empty => Answer::Bool(self.empty()),
            Question::KeepsSelf(key, argument_key) => {
                Answer::Bool(self.kept_self(key, argument_key))
            }
            Question::ReturnType(key, argument_key) => {
                Answer::Type(self.returned(key, argument_key, factory)?)
            }
            Question::DeclarationType(key) => Answer::Type(self.declared(key, factory)?),
            Question::Selves(key) => Answer::Types(self.selves_of(key, factory)?),
            Question::ClassExit(name, ivar) => Answer::Type(self.class_left(name, ivar)),
            Question::ExitIvars(key, argument_key, in_checked_body) => {
                let arguments = handed.get(argument_key).ok_or("the arguments of a read")?;
                Answer::Exit(
                    self.exit_or_demanded(builder, key, arguments, *in_checked_body)?
                        .map(Box::new),
                )
            }
            Question::ReceiverType(site) => Answer::Type(self.received(site, factory)?),
            Question::EnteredClasses(path, names) => {
                Answer::States(reads::among(&self.entering(path, factory)?, names))
            }
            Question::LoadedClasses(names) => {
                Answer::States(reads::among(&self.loaded(factory)?, names))
            }
            Question::Harvested(key) => Answer::Bool(self.is_harvested(key)),
            Question::BodyMethods(site) => Answer::Keys(self.bodies_at(site)),
            Question::WrittenLocal(key, local) => Answer::Types(self.local_written(key, local)),
            Question::Kept(key) => Answer::Kept(self.kept_again(builder, key)?),
        })
    }

    /// `kept_value(key)` asked again: the kept value, or `key` computed
    /// anew by its keeper.
    fn kept_again(&self, builder: &mut crate::builder::Builder<'_>, key: &KeptKey) -> Res<Kept> {
        if let Some(kept) = self.kept_value(key) {
            return Ok(kept);
        }
        let live = self.live.as_ref().ok_or("a kept value outside a run")?;
        let demand = live.demand.ok_or("a kept value with no keeper")?;
        let kept = demand.keep_again(builder, key)?;
        live.state
            .borrow_mut()
            .kept
            .insert(key.clone(), kept.clone());
        Ok(kept)
    }

    /// `@kept[key]`.
    pub(crate) fn kept_value(&self, key: &KeptKey) -> Option<Kept> {
        self.live.as_ref()?.state.borrow().kept.get(key).cloned()
    }

    /// The context of the check that first kept `key`, registering this
    /// one as its keeper where none did.
    pub(crate) fn keeper_context(
        &self,
        key: &KeptKey,
        ctx: &crate::construction::Context,
    ) -> Option<crate::construction::Context> {
        let live = self.live.as_ref()?;
        let mut state = live.state.borrow_mut();
        if let Some(keeper) = state.keepers.get(key) {
            return Some(keeper.ctx.clone());
        }
        state.keepers.insert(
            key.clone(),
            Keeper {
                file: live.file?,
                ctx: ctx.clone(),
                active: live.active.clone(),
                demands: live.demand.is_some(),
            },
        );
        None
    }

    /// `@kept[key] = value`, and `read(:kept, key)`.
    pub(crate) fn keep_value(&self, key: KeptKey, value: &Kept) {
        if let Some(live) = self.live.as_ref() {
            live.state
                .borrow_mut()
                .kept
                .insert(key.clone(), value.clone());
        }
        self.record(Question::Kept(key), Answer::Kept(value.clone()));
    }

    /// `run` with the questions it asks recorded nowhere.
    pub(crate) fn muted<R>(&self, run: impl FnOnce() -> R) -> R {
        self.muted.set(self.muted.get() + 1);
        let result = run();
        self.muted.set(self.muted.get() - 1);
        result
    }

    /// `Store#body_methods`: the methods the block at `site` is the body
    /// of, sorted.
    pub fn body_methods(&self, site: &str) -> Option<Vec<String>> {
        let keys = self.bodies_at(site);
        self.record(
            Question::BodyMethods(site.to_string()),
            Answer::Keys(keys.clone()),
        );
        keys
    }

    fn bodies_at(&self, site: &str) -> Option<Vec<String>> {
        match &self.live {
            Some(live) => live
                .state
                .borrow()
                .bodies
                .iter()
                .find(|(known, _)| known == site)
                .map(|(_, keys)| keys.clone()),
            None => self.store.bodies.get(site).cloned(),
        }
    }

    /// What the assignments of `local` give it in the frame that wrote the
    /// block that is the body of `key`, `None` where one is not known.
    pub fn written_local(&self, key: &str, local: &str) -> Option<Vec<TypeId>> {
        let written = self.local_written(key, local);
        self.record(
            Question::WrittenLocal(key.to_string(), local.to_string()),
            Answer::Types(written.clone()),
        );
        written
    }

    fn local_written(&self, key: &str, local: &str) -> Option<Vec<TypeId>> {
        let state = self.live.as_ref()?.state.borrow();
        state
            .written_locals
            .get(&(key.to_string(), local.to_string()))
            .cloned()
            .unwrap_or_else(|| Some(Vec::new()))
    }

    /// `Store#harvested?`: whether a block is the body of `key`.
    pub fn harvested(&self, key: &str) -> bool {
        let harvested = self.is_harvested(key);
        self.record(
            Question::Harvested(key.to_string()),
            Answer::Bool(harvested),
        );
        harvested
    }

    fn is_harvested(&self, key: &str) -> bool {
        match &self.live {
            Some(live) => live
                .state
                .borrow()
                .bodies
                .iter()
                .any(|(_, keys)| keys.iter().any(|known| known == key)),
            None => self
                .store
                .bodies
                .entries
                .iter()
                .any(|(_, keys)| keys.iter().any(|known| known == key)),
        }
    }

    /// `Store#keeps_self?`: the body `key` checked under `argument_key` kept
    /// `self`.
    pub fn keeps_self(&self, key: &str, argument_key: &str) -> bool {
        let kept = self.kept_self(key, argument_key);
        self.record(
            Question::KeepsSelf(key.to_string(), argument_key.to_string()),
            Answer::Bool(kept),
        );
        kept
    }

    fn kept_self(&self, key: &str, argument_key: &str) -> bool {
        if let Some(live) = &self.live {
            if let Some(exit) = live.state.borrow().exit(key, argument_key) {
                return exit.keeps_self;
            }
        }
        let Some(raw) = self
            .store
            .exits
            .get(key)
            .and_then(|entries| entries.get(argument_key))
        else {
            return false;
        };
        matches!(raw.get("keeps_self"), Raw::Bool(true))
    }

    /// `Store#return_type`: the return recorded for `key` called with
    /// `argument_key`, `None` where none is or it does not parse.
    pub fn return_type(
        &self,
        key: &str,
        argument_key: &str,
        factory: &mut Factory,
    ) -> Res<Option<TypeId>> {
        let returned = self.returned(key, argument_key, factory)?;
        self.record(
            Question::ReturnType(key.to_string(), argument_key.to_string()),
            Answer::Type(returned),
        );
        Ok(returned)
    }

    fn returned(
        &self,
        key: &str,
        argument_key: &str,
        factory: &mut Factory,
    ) -> Res<Option<TypeId>> {
        if let Some(live) = &self.live {
            let state = live.state.borrow();
            let typed = state
                .typed
                .get(key)
                .and_then(|entries| entries.iter().find(|(known, _)| known == argument_key))
                .map(|(_, ty)| *ty);
            if typed.is_some() {
                return Ok(typed);
            }
            return Ok(state
                .demanded
                .get(&(key.to_string(), argument_key.to_string()))
                .and_then(|(_, returned)| *returned));
        }
        let cache_key = (key.to_string(), argument_key.to_string());
        if let Some(known) = self.returns.borrow().get(&cache_key) {
            return Ok(*known);
        }
        let answer = match self
            .store
            .methods
            .get(key)
            .and_then(|entries| entries.get(argument_key))
        {
            None => None,
            Some(raw) => match (Parser { factory }).parse(key, raw)? {
                Some(Value::Type(ty)) => Some(ty),
                Some(Value::Unrepresentable) => {
                    return Err(format!("{UNSUPPORTED} an unrepresentable return of {key}"))
                }
                None => None,
            },
        };
        self.returns.borrow_mut().insert(cache_key, answer);
        Ok(answer)
    }

    /// `Store#declaration_type`: what the method `key` answers across all
    /// its calls.
    pub fn declaration_type(&self, key: &str, factory: &mut Factory) -> Res<Option<TypeId>> {
        let declared = self.declared(key, factory)?;
        self.record(
            Question::DeclarationType(key.to_string()),
            Answer::Type(declared),
        );
        Ok(declared)
    }

    fn declared(&self, key: &str, factory: &mut Factory) -> Res<Option<TypeId>> {
        if let Some(known) = self.declarations.borrow().get(key) {
            return Ok(*known);
        }
        let answer = match self.store.declarations.get(key) {
            None => None,
            Some(raw) => match (Parser { factory }).parse(key, &Raw::Str(raw.clone()))? {
                Some(Value::Type(ty)) => Some(ty),
                Some(Value::Unrepresentable) => {
                    return Err(format!(
                        "{UNSUPPORTED} an unrepresentable declaration of {key}"
                    ))
                }
                None => None,
            },
        };
        self.declarations
            .borrow_mut()
            .insert(key.to_string(), answer);
        Ok(answer)
    }

    /// `Store#selves`: the `self`s each call of `key` runs it on, `None`
    /// where none is recorded or one does not parse.
    pub fn selves(&self, key: &str, factory: &mut Factory) -> Res<Option<Vec<TypeId>>> {
        let selves = self.selves_of(key, factory)?;
        self.record(
            Question::Selves(key.to_string()),
            Answer::Types(selves.clone()),
        );
        Ok(selves)
    }

    fn selves_of(&self, key: &str, factory: &mut Factory) -> Res<Option<Vec<TypeId>>> {
        if let Some(known) = self.selves.borrow().get(key) {
            return Ok(known.clone());
        }
        let mut types = Vec::new();
        let mut answer = None;
        if let Some(raws) = self.store.selves.get(key) {
            let mut parsed = true;
            for raw in raws {
                match (Parser {
                    factory: &mut *factory,
                })
                .parse(key, &Raw::Str(raw.clone()))?
                {
                    Some(Value::Type(ty)) => types.push(ty),
                    Some(Value::Unrepresentable) => {
                        return Err(format!("{UNSUPPORTED} an unrepresentable self of {key}"))
                    }
                    None => parsed = false,
                }
            }
            if parsed && !types.is_empty() {
                answer = Some(types);
            }
        }
        self.selves
            .borrow_mut()
            .insert(key.to_string(), answer.clone());
        Ok(answer)
    }

    /// `Store#class_exit`: what the body of the class `name` left its
    /// hash memo `ivar` holding, `None` where it is not known.
    pub fn class_exit(&self, name: &str, ivar: &str) -> Option<TypeId> {
        let left = self.class_left(name, ivar);
        self.record(
            Question::ClassExit(name.to_string(), ivar.to_string()),
            Answer::Type(left),
        );
        left
    }

    fn class_left(&self, name: &str, ivar: &str) -> Option<TypeId> {
        let live = self.live.as_ref()?;
        let state = live.state.borrow();
        let ivars = state.class_exits.get(name)?;
        ivars
            .iter()
            .find(|(known, _)| known == ivar)
            .and_then(|(_, ty)| *ty)
    }

    /// `Store#exit_ivars`: the exit recorded under the arguments, or under
    /// any block's, or one demanded where none is.
    pub fn exit_ivars(
        &self,
        builder: &mut crate::builder::Builder<'_>,
        key: &str,
        arguments: &crate::arguments::Arguments,
        in_checked_body: bool,
    ) -> Res<Option<Exit>> {
        let exit = self.exit_or_demanded(builder, key, arguments, in_checked_body)?;
        if let Some(reads) = self.reads() {
            let argument_key = arguments.key(&builder.factory.steep);
            let mut reads = reads.borrow_mut();
            reads.hand(&argument_key, arguments);
            reads.record(
                Question::ExitIvars(key.to_string(), argument_key, in_checked_body),
                Answer::Exit(exit.clone().map(Box::new)),
            );
        }
        Ok(exit)
    }

    fn exit_or_demanded(
        &self,
        builder: &mut crate::builder::Builder<'_>,
        key: &str,
        arguments: &crate::arguments::Arguments,
        in_checked_body: bool,
    ) -> Res<Option<Exit>> {
        let steep = &mut builder.factory.steep;
        let mut keys = vec![arguments.key(steep)];
        if let Some(any) = arguments.any_block(steep) {
            keys.push(any.key(steep));
        }
        for argument_key in keys {
            if let Some(exit) = self.exit(key, &argument_key, &mut builder.factory)? {
                return Ok(Some(exit));
            }
        }
        match self.live.as_ref().and_then(|live| live.demand) {
            Some(demand) => demand.demand(builder, key, arguments, in_checked_body),
            None => Ok(None),
        }
    }

    /// The exit recorded for the body `key` checked under `argument_key`.
    fn exit(&self, key: &str, argument_key: &str, factory: &mut Factory) -> Res<Option<Exit>> {
        if let Some(live) = &self.live {
            return Ok(live.state.borrow().exit(key, argument_key).cloned());
        }
        let Some(raw) = self
            .store
            .exits
            .get(key)
            .and_then(|entries| entries.get(argument_key))
        else {
            return Ok(None);
        };
        if !matches!(raw, Raw::Hash(_)) {
            return Ok(None);
        }
        Parser { factory }.parse_exit(key, raw)
    }

    /// `Store#receiver_type`: what the receivers of the call at `site` were
    /// given, `None` where nothing is recorded or a type does not parse.
    pub fn receiver_type(&self, site: &str, factory: &mut Factory) -> Res<Option<TypeId>> {
        let received = self.received(site, factory)?;
        self.record(
            Question::ReceiverType(site.to_string()),
            Answer::Type(received),
        );
        Ok(received)
    }

    fn received(&self, site: &str, factory: &mut Factory) -> Res<Option<TypeId>> {
        if let Some(known) = self.receivers.borrow().get(site) {
            return Ok(*known);
        }
        let live = self
            .live
            .as_ref()
            .map(|live| live.state.borrow().receivers.get(site).cloned());
        let raws = match live {
            Some(raws) => raws,
            None => self.store.receivers.get(site).cloned(),
        };
        let answer = match raws {
            None => None,
            Some(raws) => match (Parser { factory }).receiver_type(site, &raws)? {
                Some(Value::Type(ty)) => Some(ty),
                Some(Value::Unrepresentable) => {
                    return Err(format!(
                        "{UNSUPPORTED} an unrepresentable receiver type at {site}"
                    ))
                }
                None => None,
            },
        };
        self.receivers.borrow_mut().insert(site.to_string(), answer);
        Ok(answer)
    }

    /// `Store#entering_class_states(path)`: the class states the sidecar
    /// recorded for the top level of the file at `path`, spelled as the
    /// sidecar spells it.
    pub fn entering(
        &self,
        path: &str,
        factory: &mut Factory,
    ) -> Res<Vec<(String, crate::type_env::ClassState)>> {
        if let Some(live) = &self.live {
            let state = live.state.borrow();
            return Ok(state.entering.get(path).cloned().unwrap_or_default());
        }
        let raw = self
            .store
            .entering
            .as_ref()
            .and_then(|entering| {
                entering
                    .pairs()
                    .iter()
                    .find(|(key, _)| key.str() == Some(path))
            })
            .map(|(_, classes)| classes.clone());
        let classes = Parser { factory }.persisted_classes(raw.as_ref())?;
        let mut entering = Vec::new();
        for (name, ivars) in classes {
            let mut state = Vec::new();
            for (ivar, value) in ivars {
                match value {
                    Value::Type(ty) => state.push((ivar, ty)),
                    Value::Unrepresentable => {
                        return Err(format!(
                            "{UNSUPPORTED} a closed block in the entering state of {name}"
                        ))
                    }
                }
            }
            entering.push((name, state));
        }
        Ok(entering)
    }

    /// `Store#loaded`, once `resolve_persisted` read it: the class states the
    /// program's load leaves, each class's ivars sorted by name.
    pub fn loaded(&self, factory: &mut Factory) -> Res<Vec<(String, crate::type_env::ClassState)>> {
        if let Some(live) = &self.live {
            return Ok(live.state.borrow().loaded.clone());
        }
        if let Some(loaded) = self.loaded.borrow().as_ref() {
            return Ok(loaded.clone());
        }
        let classes = Parser { factory }.persisted_classes(self.store.loaded.as_ref())?;
        let mut loaded = Vec::new();
        for (name, ivars) in classes {
            let mut state = Vec::new();
            for (ivar, value) in ivars {
                match value {
                    Value::Type(ty) => state.push((ivar, ty)),
                    Value::Unrepresentable => {
                        return Err(format!(
                            "{UNSUPPORTED} a closed block in the loaded state of {name}"
                        ))
                    }
                }
            }
            state.sort_by(|a, b| a.0.cmp(&b.0));
            loaded.push((name, state));
        }
        *self.loaded.borrow_mut() = Some(loaded.clone());
        Ok(loaded)
    }
}

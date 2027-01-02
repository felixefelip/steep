//! `Specializations::Arguments`: the argument types of one call, and the key
//! the specializations store files what they returned and left under.

use steep_syntax::Tree;
use steep_types::TypeId;

use crate::iface::{Keywords, MethodType, Params, Pos};

use crate::type_text::to_s;
use crate::types::Steep;

/// `STATE_MARKER`: where a key goes on to name the receiver's contents.
pub const STATE_MARKER: &str = " with {";
pub const SELF_MARKER: &str = " on ";
pub const BLOCK_MARKER: &str = " &";
pub const BLOCK_RETURN_MARKER: &str = " &-> ";

pub type Ivars = Vec<(String, TypeId)>;

/// `Collector::ParameterRead`, or the type a default is written as: what
/// a parameter a call leaves out holds in the body.
#[derive(Clone, Debug, PartialEq)]
pub enum ParamDefault {
    Type(TypeId),
    Read {
        index: Option<usize>,
        keyword: Option<String>,
    },
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Arguments {
    pub positionals: Vec<TypeId>,
    /// The keywords the call wrote, by name, in its order.
    pub keywords: Ivars,
    /// What a keyword rest parameter collects: a record.
    pub keyword_rest: Option<TypeId>,
    pub self_type: Option<TypeId>,
    /// The block written at the call, by `block_key`.
    pub block: Option<String>,
    pub block_return: Option<TypeId>,
    pub self_ivars: Ivars,
    pub self_contents: Option<TypeId>,
    /// The class states the body may read, each class by name.
    pub class_states: Vec<(String, Ivars)>,
    /// `narrows_classes?`: an argument is of a class narrower than its
    /// parameter's.
    pub narrows_classes: bool,
    /// `closed_block?`.
    pub closed_block: bool,
    /// The block node itself, for a body checked under this call.
    pub block_node: Option<*const Tree>,
    /// A closed block's source, which names it wherever it runs.
    pub block_source: Option<String>,
    /// What each outer local the block reads held at the call.
    pub captures: Ivars,
    /// What the definition gives the parameters a call leaves out, by
    /// position and by name. Out of `key` and `==`.
    pub positional_defaults: Vec<(usize, ParamDefault)>,
    pub keyword_defaults: Vec<(String, ParamDefault)>,
}

impl Arguments {
    /// `Arguments#==`: each type by Steep's `==`, the block by its
    /// identity, the definition's defaults and how the classes narrow left
    /// out.
    pub fn same(&self, other: &Arguments, steep: &mut Steep) -> bool {
        self.positionals.len() == other.positionals.len()
            && self
                .positionals
                .iter()
                .zip(&other.positionals)
                .all(|(&a, &b)| steep.same(a, b))
            && same_ivars(&self.keywords, &other.keywords, steep)
            && same_option(self.keyword_rest, other.keyword_rest, steep)
            && same_option(self.self_type, other.self_type, steep)
            && same_ivars(&self.self_ivars, &other.self_ivars, steep)
            && same_option(self.self_contents, other.self_contents, steep)
            && self.class_states.len() == other.class_states.len()
            && self.class_states.iter().all(|(name, ivars)| {
                other
                    .class_states
                    .iter()
                    .any(|(other, others)| other == name && same_ivars(ivars, others, steep))
            })
            && self.block == other.block
            && same_option(self.block_return, other.block_return, steep)
    }

    /// This tuple with each type replaced by the one every type `same` as
    /// it shares, for a key that spells Steep's `==`.
    pub fn equality(&self, steep: &mut Steep) -> Arguments {
        Arguments {
            positionals: self
                .positionals
                .iter()
                .map(|&ty| steep.equality_key(ty))
                .collect(),
            keywords: equality_ivars(&self.keywords, steep),
            keyword_rest: self.keyword_rest.map(|ty| steep.equality_key(ty)),
            self_type: self.self_type.map(|ty| steep.equality_key(ty)),
            block_return: self.block_return.map(|ty| steep.equality_key(ty)),
            self_ivars: equality_ivars(&self.self_ivars, steep),
            self_contents: self.self_contents.map(|ty| steep.equality_key(ty)),
            class_states: self
                .class_states
                .iter()
                .map(|(name, state)| (name.clone(), equality_ivars(state, steep)))
                .collect(),
            ..self.clone()
        }
    }

    /// Where `list` holds a tuple `same` as this one.
    pub fn position_in(&self, list: &[Arguments], steep: &mut Steep) -> Option<usize> {
        list.iter().position(|known| known.same(self, steep))
    }
}

fn equality_ivars(ivars: &Ivars, steep: &mut Steep) -> Ivars {
    ivars
        .iter()
        .map(|(name, ty)| (name.clone(), steep.equality_key(*ty)))
        .collect()
}

fn same_option(a: Option<TypeId>, b: Option<TypeId>, steep: &mut Steep) -> bool {
    match (a, b) {
        (Some(a), Some(b)) => steep.same(a, b),
        (a, b) => a == b,
    }
}

/// `Hash#==` of two hashes kept as entry lists: the same keys, each with
/// an equal value, in any order.
pub(crate) fn same_ivars(a: &Ivars, b: &Ivars, steep: &mut Steep) -> bool {
    a.len() == b.len()
        && a.iter().all(|(key, value)| {
            b.iter()
                .any(|(other, other_value)| other == key && steep.same(*value, *other_value))
        })
}

impl Arguments {
    pub fn key(&self, steep: &Steep) -> String {
        let mut key = self.arguments_key(steep);
        if let Some(self_type) = self.self_type {
            key.push_str(SELF_MARKER);
            key.push_str(&to_s(steep, self_type));
        }
        if let Some(block) = &self.block {
            key.push_str(BLOCK_MARKER);
            key.push_str(block);
        } else if let Some(block_return) = self.block_return {
            key.push_str(BLOCK_RETURN_MARKER);
            key.push_str(&to_s(steep, block_return));
        }
        if !self.stateful() {
            return key;
        }
        let mut parts = ivars_key(steep, &self.self_ivars);
        let mut classes: Vec<&(String, Ivars)> = self.class_states.iter().collect();
        classes.sort_by(|a, b| a.0.cmp(&b.0));
        parts.extend(
            classes
                .iter()
                .map(|(name, ivars)| format!("{name}{{{}}}", ivars_key(steep, ivars).join(", "))),
        );
        if let Some(contents) = self.self_contents {
            parts.push(format!("[]: {}", to_s(steep, contents)));
        }
        format!("{key}{STATE_MARKER}{}}}", parts.join(", "))
    }

    pub fn arguments_key(&self, steep: &Steep) -> String {
        let mut parts: Vec<String> = self.positionals.iter().map(|&ty| to_s(steep, ty)).collect();
        let mut keywords: Vec<&(String, TypeId)> = self.keywords.iter().collect();
        keywords.sort_by(|a, b| a.0.cmp(&b.0));
        parts.extend(
            keywords
                .iter()
                .map(|(name, ty)| format!("{name}: {}", to_s(steep, *ty))),
        );
        if let Some(rest) = self.keyword_rest {
            parts.push(format!("**{}", to_s(steep, rest)));
        }
        format!("({})", parts.join(", "))
    }

    /// `without_self`.
    pub fn without_self(&self) -> Arguments {
        Arguments {
            self_type: None,
            ..self.clone()
        }
    }

    /// `yielded`: a call writing a block, keyed by what the block returns.
    pub fn yielded(&self) -> Option<Arguments> {
        (self.block.is_some() && self.block_return.is_some()).then(|| Arguments {
            block: None,
            closed_block: false,
            ..self.clone()
        })
    }

    /// `alternatives`: one `Arguments` per choice a union of literals
    /// or classes passed leaves open.
    pub fn alternatives(&self, steep: &Steep) -> Vec<Arguments> {
        let values: Vec<TypeId> = self
            .positionals
            .iter()
            .copied()
            .chain(self.keywords.iter().map(|(_, ty)| *ty))
            .collect();
        let choices: Vec<Vec<TypeId>> = values
            .iter()
            .map(|&ty| {
                let union = steep.kind(ty) == steep.k.union
                    && steep
                        .kids(ty)
                        .iter()
                        .all(|&t| [steep.k.literal, steep.k.singleton].contains(&steep.kind(t)));
                if union {
                    steep.kids(ty).to_vec()
                } else {
                    vec![ty]
                }
            })
            .collect();
        if choices.is_empty() {
            return vec![self.clone()];
        }
        let mut products: Vec<Vec<TypeId>> = vec![Vec::new()];
        for choice in &choices {
            products = products
                .into_iter()
                .flat_map(|prefix| {
                    choice.iter().map(move |&ty| {
                        let mut next = prefix.clone();
                        next.push(ty);
                        next
                    })
                })
                .collect();
        }
        let positionals = self.positionals.len();
        products
            .into_iter()
            .map(|values| Arguments {
                positionals: values[..positionals].to_vec(),
                keywords: self
                    .keywords
                    .iter()
                    .zip(&values[positionals..])
                    .map(|((name, _), &ty)| (name.clone(), ty))
                    .collect(),
                ..self.clone()
            })
            .collect()
    }

    /// `any_block`: the tuple a yielded call is recorded under for a body
    /// that cannot read what its block returns.
    pub fn any_block(&self, steep: &mut Steep) -> Option<Arguments> {
        let block_return = self.block_return?;
        if self.block.is_some() || steep.kind(block_return) == steep.k.any {
            return None;
        }
        let any = steep.base(steep.k.any);
        Some(Arguments {
            block_return: Some(any),
            ..self.clone()
        })
    }

    /// `hands_records?`: the call hands the body a record.
    pub fn hands_records(&self, steep: &Steep) -> bool {
        self.positionals
            .iter()
            .chain(self.keywords.iter().map(|(_, ty)| ty))
            .any(|&ty| steep.kind(ty) == steep.k.record)
    }

    /// `hands_self?`: a `self` is handed on as the body wrote it.
    pub fn hands_self(&self, steep: &Steep) -> bool {
        self.positionals
            .iter()
            .chain(self.keywords.iter().map(|(_, ty)| ty))
            .chain(self.keyword_rest.iter())
            .any(|&ty| steep.mentions_self(ty))
    }

    /// `tuples`: the call keyed by its receiver where it hands no `self`
    /// on, and without it, each also by what its block returns.
    pub fn tuples(&self, steep: &mut Steep) -> Vec<Arguments> {
        let keyed = self.self_type.is_some() && !self.hands_self(steep);
        let mut tuples = Vec::new();
        for arguments in [keyed.then(|| self.clone()), Some(self.without_self())]
            .into_iter()
            .flatten()
        {
            let yielded = if self.closed_block {
                None
            } else {
                arguments.yielded()
            };
            tuples.push(arguments);
            tuples.extend(yielded);
        }
        tuples.retain(|arguments| arguments.literal(steep));
        tuples
    }

    pub fn with_self(&self, self_type: Option<TypeId>) -> Arguments {
        Arguments {
            self_type,
            ..self.clone()
        }
    }

    pub fn with_self_ivars(&self, self_ivars: Ivars) -> Arguments {
        Arguments {
            self_ivars,
            ..self.clone()
        }
    }

    /// `literal?`.
    pub fn literal(&self, steep: &Steep) -> bool {
        self.stateful() || self.self_type.is_some() || self.fixes_a_value(steep)
    }

    /// `fixes_a_value?`.
    pub fn fixes_a_value(&self, steep: &Steep) -> bool {
        self.narrows_classes
            || self
                .self_type
                .is_some_and(|ty| steep.kind(ty) == steep.k.literal)
            || self
                .block_return
                .is_some_and(|ty| steep.kind(ty) != steep.k.any)
            || self.closed_block
            || self.keyword_rest.is_some()
            || self
                .positionals
                .iter()
                .chain(self.keywords.iter().map(|(_, ty)| ty))
                .any(|&ty| literal_type(steep, ty))
    }

    /// `empty?`.
    pub fn is_empty(&self) -> bool {
        self.positionals.is_empty() && self.keywords.is_empty()
    }

    /// `argument_types`.
    pub fn argument_types(&self, steep: &Steep) -> Vec<TypeId> {
        let mut types: Vec<TypeId> = self.positionals.clone();
        types.extend(self.keywords.iter().map(|(_, ty)| *ty));
        types.extend(self.keyword_rest);
        types.extend(
            self.self_type
                .filter(|&ty| steep.kind(ty) == steep.k.literal),
        );
        types
    }

    /// `passed_keywords`: every keyword the call passes, as the record they
    /// build.
    pub fn passed_keywords(&self, steep: &mut Steep) -> TypeId {
        let mut fields: Vec<(String, TypeId)> = self
            .keywords
            .iter()
            .map(|(name, ty)| {
                (
                    format!("y:{}", crate::literal::escape(name.as_bytes())),
                    *ty,
                )
            })
            .collect();
        if let Some(rest) = self.keyword_rest {
            for &field in steep.kids(rest).to_vec().iter() {
                let atom = steep.types.text(steep.atom(field)).to_string();
                let value = steep.kids(field)[0];
                match fields.iter_mut().find(|(known, _)| *known == atom) {
                    Some(known) => known.1 = value,
                    None => fields.push((atom, value)),
                }
            }
        }
        let kids: Vec<TypeId> = fields
            .iter()
            .map(|(atom, ty)| steep.intern(steep.k.field, atom, &[*ty]))
            .collect();
        steep.intern(steep.k.record, "", &kids)
    }

    /// What the `...` of `def_node` stands for in this call: what it passes
    /// after the parameters the method names.
    pub fn forwarded(self, steep: &mut Steep, def_node: &Tree) -> Option<Arguments> {
        let named = def_params(def_node)?
            .iter()
            .position(|param| param.kind == "forward_arg")?;
        let passed = self.passed_keywords(steep);
        let keywords = steep
            .kids(passed)
            .iter()
            .map(|&field| {
                let name = steep.types.text(steep.atom(field)).strip_prefix("y:")?;
                let name = String::from_utf8(crate::literal::unescape(name)).ok()?;
                Some((name, steep.kids(field)[0]))
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Arguments {
            positionals: self.positionals.iter().skip(named).copied().collect(),
            keywords,
            self_type: None,
            keyword_rest: None,
            self_ivars: Vec::new(),
            self_contents: None,
            class_states: Vec::new(),
            ..self
        })
    }

    /// The parameters that take these arguments and nothing else.
    pub fn as_params(&self, steep: &mut Steep) -> Params {
        Params {
            positionals: self
                .positionals
                .iter()
                .map(|&ty| (Pos::Required, ty))
                .collect(),
            keywords: Keywords {
                requireds: self
                    .keywords
                    .iter()
                    .map(|(name, ty)| (steep.types.symbol(name), *ty))
                    .collect(),
                ..Keywords::default()
            },
        }
    }

    pub fn passes_block(&self) -> bool {
        self.block.is_some() || self.block_return.is_some()
    }

    /// `resolve_self`: every `self` among the arguments read as
    /// `self_type`.
    pub fn resolve_self(&self, steep: &mut Steep, self_type: TypeId) -> Arguments {
        let substitution = crate::types::Substitution {
            self_type: Some(self_type),
            ..crate::types::Substitution::default()
        };
        Arguments {
            positionals: self
                .positionals
                .iter()
                .map(|&ty| steep.apply(ty, &substitution))
                .collect(),
            keywords: self
                .keywords
                .iter()
                .map(|(name, ty)| (name.clone(), steep.apply(*ty, &substitution)))
                .collect(),
            keyword_rest: self.keyword_rest.map(|ty| steep.apply(ty, &substitution)),
            ..self.clone()
        }
    }

    /// `substitute`: `method_type` with each parameter this call fixed
    /// replaced by the type it was passed.
    pub fn substitute(&self, steep: &mut Steep, method_type: &MethodType) -> MethodType {
        let mut method_type = method_type.clone();
        if let Some(params) = method_type.function.params.as_mut() {
            let mut index = 0;
            let mut past_rest = false;
            for (pos, ty) in params.positionals.iter_mut() {
                if past_rest {
                    continue;
                }
                match pos {
                    Pos::Required | Pos::Optional => {
                        if let Some(passed) = self
                            .positionals
                            .get(index)
                            .copied()
                            .or_else(|| self.positional_default(index))
                        {
                            *ty = passed;
                        }
                        index += 1;
                    }
                    Pos::Rest => {
                        let rest: Vec<TypeId> =
                            self.positionals.get(index..).unwrap_or(&[]).to_vec();
                        index = self.positionals.len();
                        past_rest = true;
                        if !rest.is_empty() {
                            *ty = if rest.len() == 1 {
                                rest[0]
                            } else {
                                steep.union(&rest)
                            };
                        }
                    }
                }
            }
            if !self.keywords.is_empty() || !self.keyword_defaults.is_empty() {
                for (name, ty) in params
                    .keywords
                    .requireds
                    .iter_mut()
                    .chain(params.keywords.optionals.iter_mut())
                {
                    let name = steep.types.text(*name).to_string();
                    if let Some(passed) =
                        self.keyword(&name).or_else(|| self.keyword_default(&name))
                    {
                        *ty = passed;
                    }
                }
            }
        }
        if let (Some(block), Some(block_return), None) =
            (method_type.block.as_mut(), self.block_return, &self.block)
        {
            block.function.return_type = block_return;
            block.optional = false;
        }
        method_type
    }

    fn keyword(&self, name: &str) -> Option<TypeId> {
        self.keywords
            .iter()
            .find(|(known, _)| known == name)
            .map(|(_, ty)| *ty)
    }

    fn positional_default(&self, index: usize) -> Option<TypeId> {
        let default = self
            .positional_defaults
            .iter()
            .find(|(at, _)| *at == index)
            .map(|(_, default)| default.clone())?;
        self.arrived_default(&default)
    }

    fn keyword_default(&self, name: &str) -> Option<TypeId> {
        let default = self
            .keyword_defaults
            .iter()
            .find(|(known, _)| known == name)
            .map(|(_, default)| default.clone())?;
        self.arrived_default(&default)
    }

    fn arrived_default(&self, default: &ParamDefault) -> Option<TypeId> {
        match default {
            ParamDefault::Type(ty) => Some(*ty),
            ParamDefault::Read {
                keyword: Some(keyword),
                ..
            } => self
                .keyword(keyword)
                .or_else(|| self.keyword_default(keyword)),
            ParamDefault::Read { index, .. } => {
                let index = (*index)?;
                self.positionals
                    .get(index)
                    .copied()
                    .or_else(|| self.positional_default(index))
            }
        }
    }

    /// `arrived`: what parameter `name` of `def_node` arrives holding at
    /// this call, where that is a tuple.
    pub fn arrived(&self, steep: &mut Steep, def_node: &Tree, name: &str) -> Option<TypeId> {
        let params = def_params(def_node)?;
        let index = params.iter().position(|param| {
            matches!(
                param.kind,
                "arg" | "optarg" | "restarg" | "kwarg" | "kwoptarg"
            ) && crate::construction::sym(param.children.first()).as_deref() == Some(name)
        })?;
        let ty = match params[index].kind {
            "restarg" => self.rest_tuple(steep, def_node),
            "kwarg" | "kwoptarg" => self.keyword(name).or_else(|| self.keyword_default(name)),
            "optarg" => self.optional_arrived(&params, index),
            _ => self.required_arrived(&params, index),
        }?;
        (steep.kind(ty) == steep.k.tuple).then_some(ty)
    }

    /// `rest_tuple`: the arguments that land in `def_node`'s positional
    /// rest parameter, as a tuple.
    pub fn rest_tuple(&self, steep: &mut Steep, def_node: &Tree) -> Option<TypeId> {
        let params = def_params(def_node)?;
        let rest_index = params.iter().position(|param| param.kind == "restarg")?;
        let leading = params[..rest_index]
            .iter()
            .filter(|p| p.kind == "arg" || p.kind == "mlhs")
            .count();
        let optional = params[..rest_index]
            .iter()
            .filter(|p| p.kind == "optarg")
            .count();
        let trailing = params[rest_index + 1..]
            .iter()
            .filter(|p| matches!(p.kind, "arg" | "optarg" | "mlhs"))
            .count();
        let free = self.positionals.len() as isize - leading as isize - trailing as isize;
        if free < 0 {
            return None;
        }
        let free = free as usize;
        let filled = optional.min(free);
        let start = leading + filled;
        let types: Vec<TypeId> = self
            .positionals
            .get(start..(start + free - filled).min(self.positionals.len()))
            .unwrap_or(&[])
            .to_vec();
        Some(steep.intern(steep.k.tuple, "", &types))
    }

    fn required_arrived(&self, params: &[&Tree], index: usize) -> Option<TypeId> {
        let required = |p: &&Tree| p.kind == "arg" || p.kind == "mlhs";
        if params[..index].iter().all(required) {
            self.positionals.get(index).copied()
        } else {
            let from_end = params[index + 1..].iter().filter(|p| required(p)).count();
            (self.positionals.len() > from_end)
                .then(|| self.positionals[self.positionals.len() - 1 - from_end])
        }
    }

    fn optional_arrived(&self, params: &[&Tree], index: usize) -> Option<TypeId> {
        if !params[..index]
            .iter()
            .all(|p| matches!(p.kind, "arg" | "optarg" | "mlhs"))
        {
            return None;
        }
        if params[index + 1..]
            .iter()
            .any(|p| p.kind == "arg" || p.kind == "mlhs")
        {
            return None;
        }
        self.positionals
            .get(index)
            .copied()
            .or_else(|| self.positional_default(index))
    }

    pub fn stateful(&self) -> bool {
        !self.self_ivars.is_empty() || !self.class_states.is_empty() || self.self_contents.is_some()
    }
}

fn ivars_key(steep: &Steep, ivars: &[(String, TypeId)]) -> Vec<String> {
    let mut sorted: Vec<&(String, TypeId)> = ivars.iter().collect();
    sorted.sort_by(|a, b| a.0.cmp(&b.0));
    sorted
        .iter()
        .map(|(name, ty)| format!("{name}: {}", to_s(steep, *ty)))
        .collect()
}

/// `literal_type?`: a value whose contents the call fixes.
fn literal_type(steep: &Steep, ty: TypeId) -> bool {
    let kind = steep.kind(ty);
    kind == steep.k.literal
        || kind == steep.k.tuple
        || kind == steep.k.record
        || kind == steep.k.object_state
        || kind == steep.k.closed_proc
        || kind == steep.k.singleton
}

/// A `def`'s parameter nodes.
pub(crate) fn def_params(def_node: &Tree) -> Option<Vec<&Tree>> {
    let args = if def_node.kind == "defs" {
        def_node.node(2)
    } else {
        def_node.node(1)
    }?;
    Some(crate::local_assignments::nodes(args).collect())
}

/// `Arguments::POSITIONED_BLOCK`: a key naming a block by where it is
/// written, which the next run may move.
pub fn persistable_key(key: &str) -> bool {
    !regex::Regex::new(r"&[^\s{]+:\d+(\s|$)")
        .expect("the positioned block pattern")
        .is_match(key)
}

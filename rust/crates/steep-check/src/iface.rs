//! `Interface::Function::Params`, `Function`, `Block`, `MethodType` and
//! `TypeParam` read out of their nodes and written back, with the parameter
//! algebra (`+`, `|`, `&`) and `MethodType#|` / `#&`.

use steep_types::{Symbol, TypeId};

use crate::types::{Steep, Substitution};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Pos {
    Required,
    Optional,
    Rest,
}

#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Keywords {
    pub requireds: Vec<(Symbol, TypeId)>,
    pub optionals: Vec<(Symbol, TypeId)>,
    pub rest: Option<TypeId>,
}

impl Keywords {
    fn required(&self, key: Symbol) -> Option<TypeId> {
        self.requireds
            .iter()
            .find(|(k, _)| *k == key)
            .map(|&(_, t)| t)
    }

    fn optional(&self, key: Symbol) -> Option<TypeId> {
        self.optionals
            .iter()
            .find(|(k, _)| *k == key)
            .map(|&(_, t)| t)
    }

    fn all_keys(&self, other: &Keywords) -> Vec<Symbol> {
        let mut keys: Vec<Symbol> = Vec::new();
        for (key, _) in self
            .requireds
            .iter()
            .chain(&self.optionals)
            .chain(&other.requireds)
            .chain(&other.optionals)
        {
            if !keys.contains(key) {
                keys.push(*key);
            }
        }
        keys
    }
}

/// `Interface::Function::Params`: positionals in order, then keywords.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Params {
    pub positionals: Vec<(Pos, TypeId)>,
    pub keywords: Keywords,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Function {
    pub params: Option<Params>,
    pub return_type: TypeId,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Block {
    pub function: Function,
    pub optional: bool,
    pub self_type: Option<TypeId>,
}

/// A `Proc` type's parts.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ProcType {
    pub function: Function,
    pub block: Option<Block>,
    pub self_type: Option<TypeId>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TypeParam {
    pub name: Symbol,
    pub variance: String,
    pub unchecked: bool,
    pub upper_bound: Option<TypeId>,
    pub default_type: Option<TypeId>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct MethodType {
    pub type_params: Vec<TypeParam>,
    pub function: Function,
    pub block: Option<Block>,
}

fn flag(on: bool) -> char {
    if on {
        '1'
    } else {
        '0'
    }
}

impl Steep {
    pub fn read_params(&self, id: TypeId) -> Params {
        let kinds: Vec<char> = self.types.text(self.atom(id)).chars().collect();
        let kids = self.kids(id);
        let positionals = kinds
            .iter()
            .zip(kids)
            .map(|(&kind, &ty)| {
                let pos = match kind {
                    'r' => Pos::Required,
                    'o' => Pos::Optional,
                    _ => Pos::Rest,
                };
                (pos, ty)
            })
            .collect();
        let keywords_node = *kids.last().expect("keywords");
        let mut keywords = Keywords::default();
        for &kid in self.kids(keywords_node) {
            let kind = self.kind(kid);
            if kind == self.k.key {
                keywords.requireds.push((self.atom(kid), self.kids(kid)[0]));
            } else if kind == self.k.optional_key {
                keywords.optionals.push((self.atom(kid), self.kids(kid)[0]));
            } else {
                keywords.rest = Some(kid);
            }
        }
        Params {
            positionals,
            keywords,
        }
    }

    pub fn write_params(&mut self, params: &Params) -> TypeId {
        let k = self.k;
        let mut keyword_kids = Vec::new();
        for &(key, ty) in &params.keywords.requireds {
            keyword_kids.push(self.types.intern(k.key, key, &[ty]));
        }
        for &(key, ty) in &params.keywords.optionals {
            keyword_kids.push(self.types.intern(k.optional_key, key, &[ty]));
        }
        keyword_kids.extend(params.keywords.rest);
        let keywords = self.intern(
            k.keywords,
            &flag(params.keywords.rest.is_some()).to_string(),
            &keyword_kids,
        );
        let atom: String = params
            .positionals
            .iter()
            .map(|(pos, _)| match pos {
                Pos::Required => 'r',
                Pos::Optional => 'o',
                Pos::Rest => '*',
            })
            .collect();
        let mut kids: Vec<TypeId> = params.positionals.iter().map(|&(_, ty)| ty).collect();
        kids.push(keywords);
        self.intern(k.params, &atom, &kids)
    }

    pub fn read_proc(&self, id: TypeId) -> ProcType {
        let text = self.types.text(self.atom(id));
        let atom = text
            .split_once('|')
            .map_or(text, |(flags, _)| flags)
            .to_string();
        let kids = self.kids(id).to_vec();
        let mut rest = kids[1..].iter();
        let block = atom
            .starts_with('1')
            .then(|| self.read_block(*rest.next().expect("proc block")));
        let self_type = atom
            .ends_with('1')
            .then(|| *rest.next().expect("proc self"));
        ProcType {
            function: self.read_function(kids[0]),
            block,
            self_type,
        }
    }

    pub fn write_proc(&mut self, proc_type: &ProcType) -> TypeId {
        let mut kids = vec![self.write_function(&proc_type.function)];
        if let Some(block) = &proc_type.block {
            kids.push(self.write_block(block));
        }
        if let Some(self_type) = proc_type.self_type {
            kids.push(self_type);
        }
        let atom = format!(
            "{}{}",
            flag(proc_type.block.is_some()),
            flag(proc_type.self_type.is_some())
        );
        let k = self.k;
        self.intern(k.proc, &atom, &kids)
    }

    pub fn read_function(&self, id: TypeId) -> Function {
        let kids = self.kids(id);
        if kids.len() == 1 {
            Function {
                params: None,
                return_type: kids[0],
            }
        } else {
            Function {
                params: Some(self.read_params(kids[0])),
                return_type: kids[1],
            }
        }
    }

    pub fn write_function(&mut self, function: &Function) -> TypeId {
        let k = self.k;
        match &function.params {
            None => self.intern(k.function, "-", &[function.return_type]),
            Some(params) => {
                let params = self.write_params(params);
                self.intern(k.function, "", &[params, function.return_type])
            }
        }
    }

    pub fn read_block(&self, id: TypeId) -> Block {
        let atom = self.types.text(self.atom(id));
        let kids = self.kids(id);
        Block {
            function: self.read_function(kids[0]),
            optional: atom.starts_with('1'),
            self_type: kids.get(1).copied(),
        }
    }

    pub fn write_block(&mut self, block: &Block) -> TypeId {
        let function = self.write_function(&block.function);
        let mut kids = vec![function];
        kids.extend(block.self_type);
        let atom = format!(
            "{}{}",
            flag(block.optional),
            flag(block.self_type.is_some())
        );
        let k = self.k;
        self.intern(k.block, &atom, &kids)
    }

    pub fn read_type_param(&self, id: TypeId) -> TypeParam {
        let atom = self.types.text(self.atom(id)).to_string();
        let parts: Vec<&str> = atom.split('|').collect();
        let bounds: Vec<bool> = parts[3].chars().map(|c| c == '1').collect();
        let mut kids = self.kids(id).iter().copied();
        let upper_bound = bounds[0].then(|| kids.next().expect("bound"));
        let default_type = bounds[1].then(|| kids.next().expect("default"));
        TypeParam {
            name: self.types.find_symbol(parts[0]).expect("param name"),
            variance: parts[1].to_string(),
            unchecked: parts[2] == "1",
            upper_bound,
            default_type,
        }
    }

    pub fn write_type_param(&mut self, param: &TypeParam) -> TypeId {
        let atom = format!(
            "{}|{}|{}|{}{}",
            self.types.text(param.name),
            param.variance,
            flag(param.unchecked),
            flag(param.upper_bound.is_some()),
            flag(param.default_type.is_some())
        );
        let mut kids: Vec<TypeId> = param.upper_bound.into_iter().collect();
        kids.extend(param.default_type);
        let k = self.k;
        self.intern(k.type_param, &atom, &kids)
    }

    pub fn read_method_type(&self, id: TypeId) -> MethodType {
        let mut type_params = Vec::new();
        let mut function = None;
        let mut block = None;
        for &kid in self.kids(id) {
            let kind = self.kind(kid);
            if kind == self.k.type_param {
                type_params.push(self.read_type_param(kid));
            } else if kind == self.k.function {
                function = Some(self.read_function(kid));
            } else {
                block = Some(self.read_block(kid));
            }
        }
        MethodType {
            type_params,
            function: function.expect("function"),
            block,
        }
    }

    pub fn write_method_type(&mut self, method_type: &MethodType) -> TypeId {
        let mut kids: Vec<TypeId> = method_type
            .type_params
            .iter()
            .map(|param| self.write_type_param(param))
            .collect();
        kids.push(self.write_function(&method_type.function));
        if let Some(block) = &method_type.block {
            kids.push(self.write_block(block));
        }
        let names: Vec<&str> = method_type
            .type_params
            .iter()
            .map(|param| self.types.text(param.name))
            .collect();
        let atom = format!("{}|{}", names.join(","), flag(method_type.block.is_some()));
        let k = self.k;
        self.intern(k.method_type, &atom, &kids)
    }

    fn union_of(&mut self, types: &[TypeId], null: bool) -> TypeId {
        let mut types = types.to_vec();
        if null {
            types.push(self.base(self.k.nil));
        }
        self.union(&types)
    }

    // ------------------------------------------------ overload unification ----

    /// `PositionalParams.merge_for_overload`.
    fn merge_for_overload(
        &mut self,
        xs: &[(Pos, TypeId)],
        ys: &[(Pos, TypeId)],
    ) -> Vec<(Pos, TypeId)> {
        use Pos::*;
        let (x, y) = (xs.first().copied(), ys.first().copied());
        let xt = xs.get(1..).unwrap_or(&[]).to_vec();
        let yt = ys.get(1..).unwrap_or(&[]).to_vec();
        let cons = |pos, ty, mut rest: Vec<(Pos, TypeId)>| {
            rest.insert(0, (pos, ty));
            rest
        };
        match (x, y) {
            (Some((Required, a)), Some((Required, b))) => {
                let ty = self.union_of(&[a, b], false);
                let rest = self.merge_for_overload(&xt, &yt);
                cons(Required, ty, rest)
            }
            (Some((Required, a)), Some((Optional, b)))
            | (Some((Optional, a)), Some((Required, b))) => {
                let ty = self.union_of(&[a, b], true);
                let rest = self.merge_for_overload(&xt, &yt);
                cons(Optional, ty, rest)
            }
            (Some((Required, a)), Some((Rest, b))) | (Some((Optional, a)), Some((Rest, b))) => {
                let ty = self.union_of(&[a, b], false);
                let rest = self.merge_for_overload(&xt, ys);
                cons(Optional, ty, rest)
            }
            (Some((Required, a)), None) => {
                let ty = self.union_of(&[a], true);
                let rest = self.merge_for_overload(&xt, &[]);
                cons(Optional, ty, rest)
            }
            (Some((Optional, a)), Some((Optional, b))) => {
                let ty = self.union_of(&[a, b], false);
                let rest = self.merge_for_overload(&xt, &yt);
                cons(Optional, ty, rest)
            }
            (Some((Optional, a)), None) => {
                let rest = self.merge_for_overload(&xt, &[]);
                cons(Optional, a, rest)
            }
            (Some((Rest, a)), Some((Required, b))) | (Some((Rest, a)), Some((Optional, b))) => {
                let ty = self.union_of(&[a, b], false);
                let rest = self.merge_for_overload(xs, &yt);
                cons(Optional, ty, rest)
            }
            (Some((Rest, a)), Some((Rest, b))) => {
                let ty = self.union_of(&[a, b], false);
                vec![(Rest, ty)]
            }
            (Some((Rest, _)), None) => xs.to_vec(),
            (None, Some((Required, b))) => {
                let ty = self.union_of(&[b], true);
                let rest = self.merge_for_overload(&[], &yt);
                cons(Optional, ty, rest)
            }
            (None, Some((Optional, b))) => {
                let rest = self.merge_for_overload(&[], &yt);
                cons(Optional, b, rest)
            }
            (None, Some((Rest, _))) => ys.to_vec(),
            (None, None) => Vec::new(),
        }
    }

    /// `KeywordParams#+`.
    fn keywords_plus(&mut self, a: &Keywords, b: &Keywords) -> Keywords {
        let mut out = Keywords::default();
        for key in a.all_keys(b) {
            if let Some(t) = a.required(key) {
                if let Some(s) = b.required(key) {
                    let ty = self.union_of(&[t, s], false);
                    out.requireds.push((key, ty));
                } else if let Some(s) = b.optional(key).or(b.rest) {
                    let ty = self.union_of(&[t, s], true);
                    out.optionals.push((key, ty));
                } else {
                    let ty = self.union_of(&[t], true);
                    out.optionals.push((key, ty));
                }
            } else if let Some(t) = a.optional(key) {
                if let Some(s) = b.required(key) {
                    let ty = self.union_of(&[t, s], true);
                    out.optionals.push((key, ty));
                } else if let Some(s) = b.optional(key).or(b.rest) {
                    let ty = self.union_of(&[t, s], false);
                    out.optionals.push((key, ty));
                } else {
                    out.optionals.push((key, t));
                }
            } else if let Some(t) = a.rest {
                if let Some(s) = b.required(key) {
                    let ty = self.union_of(&[t, s], true);
                    out.optionals.push((key, ty));
                } else if let Some(s) = b.optional(key) {
                    let ty = self.union_of(&[t, s], false);
                    out.optionals.push((key, ty));
                }
            } else if let Some(s) = b.required(key) {
                let ty = self.union_of(&[s], true);
                out.optionals.push((key, ty));
            } else if let Some(s) = b.optional(key) {
                out.optionals.push((key, s));
            }
        }
        out.rest = match (a.rest, b.rest) {
            (Some(x), Some(y)) => Some(self.union_of(&[x, y], false)),
            (x, y) => x.or(y),
        };
        out
    }

    /// `Params#+`.
    pub fn params_plus(&mut self, a: &Params, b: &Params) -> Params {
        let positionals = self.merge_for_overload(&a.positionals, &b.positionals);
        let keywords = self.keywords_plus(&a.keywords, &b.keywords);
        Params {
            positionals,
            keywords,
        }
    }

    /// `Block#+`.
    fn block_plus(&mut self, a: &Block, b: &Block) -> Block {
        let params = match (&a.function.params, &b.function.params) {
            (Some(x), Some(y)) => Some(self.params_plus(x, y)),
            _ => None,
        };
        let return_type = self.union_of(&[a.function.return_type, b.function.return_type], false);
        let selves: Vec<TypeId> = [a.self_type, b.self_type].into_iter().flatten().collect();
        Block {
            function: Function {
                params,
                return_type,
            },
            optional: a.optional || b.optional,
            self_type: (!selves.is_empty()).then(|| self.union_of(&selves, false)),
        }
    }

    /// `MethodType#+` (`unify_overload`): one method type that accepts what
    /// either does.
    pub fn unify_overload(&mut self, a: &MethodType, b: &MethodType) -> MethodType {
        let (params_a, sa) = self.rename(&a.type_params);
        let (params_b, sb) = self.rename(&b.type_params);
        let a = self.instantiate(a, &sa);
        let b = self.instantiate(b, &sb);
        let mut type_params = params_a;
        type_params.extend(params_b);
        let block = match (&a.block, &b.block) {
            (Some(x), Some(y)) => Some(self.block_plus(x, y)),
            (Some(x), None) => Some(Block {
                optional: true,
                ..x.clone()
            }),
            (None, Some(y)) => Some(Block {
                optional: true,
                ..y.clone()
            }),
            (None, None) => None,
        };
        let params = match (&a.function.params, &b.function.params) {
            (Some(x), Some(y)) => Some(self.params_plus(x, y)),
            _ => None,
        };
        let return_type = self.union_of(&[a.function.return_type, b.function.return_type], false);
        MethodType {
            type_params,
            function: Function {
                params,
                return_type,
            },
            block,
        }
    }

    // ------------------------------------------------- positional merges ----

    /// `PositionalParams.merge_for_union`.
    fn merge_for_union(
        &mut self,
        xs: &[(Pos, TypeId)],
        ys: &[(Pos, TypeId)],
    ) -> Vec<(Pos, TypeId)> {
        use Pos::*;
        let (x, y) = (xs.first().copied(), ys.first().copied());
        let tail = |s: &[(Pos, TypeId)]| s.get(1..).unwrap_or(&[]).to_vec();
        let (xt, yt) = (tail(xs), tail(ys));
        let cons = |steep: &mut Steep, pos, types: &[TypeId], rest: Vec<(Pos, TypeId)>| {
            let ty = steep.union_of(types, false);
            let mut out = vec![(pos, ty)];
            out.extend(rest);
            out
        };
        match (x, y) {
            (Some((Required, a)), Some((Required, b))) => {
                let rest = self.merge_for_union(&xt, &yt);
                cons(self, Required, &[a, b], rest)
            }
            (Some((Required, a)), None) => {
                let rest = self.merge_for_union(&xt, &[]);
                cons(self, Optional, &[a], rest)
            }
            (Some((Required, a)), Some((Optional, b))) => {
                let rest = self.merge_for_union(&xt, &yt);
                cons(self, Optional, &[a, b], rest)
            }
            (Some((Required, a)), Some((Rest, b))) => {
                let rest = self.merge_for_union(&xt, ys);
                cons(self, Optional, &[a, b], rest)
            }
            (None, Some((Required, b))) => {
                let rest = self.merge_for_union(&[], &yt);
                cons(self, Optional, &[b], rest)
            }
            (None, None) => Vec::new(),
            (None, Some((Optional, b))) => {
                let mut out = vec![(Optional, b)];
                out.extend(self.merge_for_union(&[], &yt));
                out
            }
            (None, Some((Rest, _))) => ys.to_vec(),
            (Some((Optional, a)), Some((Required, b))) => {
                let rest = self.merge_for_union(&xt, &yt);
                cons(self, Optional, &[a, b], rest)
            }
            (Some((Optional, a)), None) => {
                let mut out = vec![(Optional, a)];
                out.extend(self.merge_for_union(&xt, &[]));
                out
            }
            (Some((Optional, a)), Some((Optional, b))) => {
                let rest = self.merge_for_union(&xt, &yt);
                cons(self, Optional, &[a, b], rest)
            }
            (Some((Optional, a)), Some((Rest, b))) => {
                let rest = self.merge_for_union(&xt, &yt);
                cons(self, Optional, &[a, b], rest)
            }
            (Some((Rest, a)), Some((Required, b))) => {
                let rest = self.merge_for_union(xs, &yt);
                cons(self, Optional, &[a, b], rest)
            }
            (Some((Rest, _)), None) => xs.to_vec(),
            (Some((Rest, a)), Some((Optional, b))) => {
                let rest = self.merge_for_union(xs, &yt);
                cons(self, Optional, &[a, b], rest)
            }
            (Some((Rest, a)), Some((Rest, b))) => cons(self, Rest, &[a, b], Vec::new()),
        }
    }

    /// `PositionalParams.merge_for_intersection`: `None` where Ruby raises.
    fn merge_for_intersection(
        &mut self,
        xs: &[(Pos, TypeId)],
        ys: &[(Pos, TypeId)],
    ) -> Option<Vec<(Pos, TypeId)>> {
        use Pos::*;
        let (x, y) = (xs.first().copied(), ys.first().copied());
        let tail = |s: &[(Pos, TypeId)]| s.get(1..).unwrap_or(&[]).to_vec();
        let (xt, yt) = (tail(xs), tail(ys));
        let cons = |steep: &mut Steep, pos, a, b, rest: Vec<(Pos, TypeId)>| {
            let ty = steep.intersection(&[a, b]);
            let mut out = vec![(pos, ty)];
            out.extend(rest);
            out
        };
        Some(match (x, y) {
            (Some((Required, a)), Some((Required, b))) => {
                let rest = self.merge_for_intersection(&xt, &yt)?;
                cons(self, Required, a, b, rest)
            }
            (Some((Required, _)), None) | (None, Some((Required, _))) => return None,
            (Some((Required, a)), Some((Optional, b))) => {
                let rest = self.merge_for_intersection(&xt, &yt)?;
                cons(self, Required, a, b, rest)
            }
            (Some((Required, a)), Some((Rest, b))) => {
                let rest = self.merge_for_intersection(&xt, ys)?;
                cons(self, Required, a, b, rest)
            }
            (None, None) | (None, Some((Optional, _))) | (None, Some((Rest, _))) => Vec::new(),
            (Some((Optional, a)), Some((Required, b))) => {
                let rest = self.merge_for_intersection(&xt, &yt)?;
                cons(self, Required, a, b, rest)
            }
            (Some((Optional, _)), None) | (Some((Rest, _)), None) => Vec::new(),
            (Some((Optional, a)), Some((Optional, b))) => {
                let rest = self.merge_for_intersection(&xt, &yt)?;
                cons(self, Optional, a, b, rest)
            }
            (Some((Optional, a)), Some((Rest, b))) => {
                let rest = self.merge_for_intersection(&xt, ys)?;
                cons(self, Optional, a, b, rest)
            }
            (Some((Rest, a)), Some((Required, b))) => {
                let rest = self.merge_for_intersection(xs, &yt)?;
                cons(self, Required, a, b, rest)
            }
            (Some((Rest, a)), Some((Optional, b))) => {
                let rest = self.merge_for_intersection(xs, &yt)?;
                cons(self, Optional, a, b, rest)
            }
            (Some((Rest, a)), Some((Rest, b))) => cons(self, Rest, a, b, Vec::new()),
        })
    }

    /// `KeywordParams#|`.
    fn keywords_union(&mut self, a: &Keywords, b: &Keywords) -> Keywords {
        let mut out = Keywords::default();
        for key in a.all_keys(b) {
            let (t_req, t_opt) = (a.required(key), a.optional(key));
            let (s_req, s_opt) = (b.required(key), b.optional(key));
            if let Some(t) = t_req {
                match (s_req, s_opt, b.rest) {
                    (Some(s), _, _) => {
                        let ty = self.union(&[t, s]);
                        out.requireds.push((key, ty));
                    }
                    (None, Some(s), _) | (None, None, Some(s)) => {
                        let ty = self.union(&[t, s]);
                        out.optionals.push((key, ty));
                    }
                    _ => out.optionals.push((key, t)),
                }
            } else if let Some(t) = t_opt {
                match (s_req, s_opt, b.rest) {
                    (Some(s), _, _) | (None, Some(s), _) | (None, None, Some(s)) => {
                        let ty = self.union(&[t, s]);
                        out.optionals.push((key, ty));
                    }
                    _ => out.optionals.push((key, t)),
                }
            } else if let Some(t) = a.rest {
                if let Some(s) = s_req.or(s_opt) {
                    let ty = self.union(&[t, s]);
                    out.optionals.push((key, ty));
                }
            } else if let Some(s) = s_req.or(s_opt) {
                out.optionals.push((key, s));
            }
        }
        out.rest = match (a.rest, b.rest) {
            (Some(x), Some(y)) => Some(self.union(&[x, y])),
            (x, y) => x.or(y),
        };
        out
    }

    /// `KeywordParams#&`.
    fn keywords_intersection(&mut self, a: &Keywords, b: &Keywords) -> Option<Keywords> {
        let mut out = Keywords::default();
        for key in a.all_keys(b) {
            let (t_req, t_opt) = (a.required(key), a.optional(key));
            let (s_req, s_opt) = (b.required(key), b.optional(key));
            if let Some(t) = t_req {
                let s = s_req.or(s_opt).or(b.rest)?;
                let ty = self.intersection(&[t, s]);
                out.requireds.push((key, ty));
            } else if let Some(t) = t_opt {
                if let Some(s) = s_req {
                    let ty = self.intersection(&[t, s]);
                    out.requireds.push((key, ty));
                } else if let Some(s) = s_opt.or(b.rest) {
                    let ty = self.intersection(&[t, s]);
                    out.optionals.push((key, ty));
                }
            } else if let Some(t) = a.rest {
                if let Some(s) = s_req {
                    let ty = self.intersection(&[t, s]);
                    out.requireds.push((key, ty));
                } else if let Some(s) = s_opt {
                    let ty = self.intersection(&[t, s]);
                    out.optionals.push((key, ty));
                }
            } else if s_req.is_some() {
                return None;
            }
        }
        out.rest = match (a.rest, b.rest) {
            (Some(x), Some(y)) => Some(self.intersection(&[x, y])),
            _ => None,
        };
        Some(out)
    }

    /// `Params#|`.
    pub fn params_union(&mut self, a: &Params, b: &Params) -> Params {
        Params {
            positionals: self.merge_for_union(&a.positionals, &b.positionals),
            keywords: self.keywords_union(&a.keywords, &b.keywords),
        }
    }

    /// `Params#&`.
    pub fn params_intersection(&mut self, a: &Params, b: &Params) -> Option<Params> {
        Some(Params {
            positionals: self.merge_for_intersection(&a.positionals, &b.positionals)?,
            keywords: self.keywords_intersection(&a.keywords, &b.keywords)?,
        })
    }

    /// `MethodType#|`, on method types without type parameters.
    pub fn method_type_union(&mut self, a: &MethodType, b: &MethodType) -> Option<MethodType> {
        let (ai, bi) = (self.write_method_type(a), self.write_method_type(b));
        if self.same(ai, bi) {
            return Some(a.clone());
        }
        let params = match (&a.function.params, &b.function.params) {
            (Some(x), Some(y)) => Some(self.params_intersection(x, y)?),
            _ => return None,
        };
        let block = match (&a.block, &b.block) {
            (Some(x), Some(y)) => {
                let self_type = match (x.self_type, y.self_type) {
                    (Some(s), Some(t)) => Some(self.union(&[s, t])),
                    (None, None) => None,
                    _ => Some(self.base(self.k.bot)),
                };
                let block_params = match (&x.function.params, &y.function.params) {
                    (Some(p), Some(q)) => {
                        self.params_intersection(p, q)?;
                        Some(self.params_union(p, q))
                    }
                    (p, q) => p.clone().or(q.clone()),
                };
                let return_type =
                    self.intersection(&[x.function.return_type, y.function.return_type]);
                Some(Block {
                    function: Function {
                        params: block_params,
                        return_type,
                    },
                    optional: x.optional && y.optional,
                    self_type,
                })
            }
            (Some(x), _) if x.optional => Some(x.clone()),
            (_, Some(y)) if y.optional => Some(y.clone()),
            (None, None) => None,
            _ => return None,
        };
        let return_type = self.union(&[a.function.return_type, b.function.return_type]);
        Some(MethodType {
            type_params: Vec::new(),
            function: Function {
                params,
                return_type,
            },
            block,
        })
    }

    /// `MethodType#&`, on method types without type parameters.
    pub fn method_type_intersection(
        &mut self,
        a: &MethodType,
        b: &MethodType,
    ) -> Option<MethodType> {
        let (ai, bi) = (self.write_method_type(a), self.write_method_type(b));
        if self.same(ai, bi) {
            return Some(a.clone());
        }
        let params = match (&a.function.params, &b.function.params) {
            (Some(x), Some(y)) => Some(self.params_union(x, y)),
            (x, y) => x.clone().or(y.clone()),
        };
        let block = match (&a.block, &b.block) {
            (Some(x), Some(y)) => {
                let self_type = match (x.self_type, y.self_type) {
                    (Some(s), Some(t)) => Some(self.intersection(&[s, t])),
                    (None, None) => None,
                    _ => Some(self.base(self.k.top)),
                };
                let block_params = match (&x.function.params, &y.function.params) {
                    (Some(p), Some(q)) => Some(self.params_intersection(p, q)?),
                    _ => return None,
                };
                let return_type = self.union(&[x.function.return_type, y.function.return_type]);
                Some(Block {
                    function: Function {
                        params: block_params,
                        return_type,
                    },
                    optional: x.optional || y.optional,
                    self_type,
                })
            }
            (x, y) => x.clone().or(y.clone()),
        };
        let return_type = self.intersection(&[a.function.return_type, b.function.return_type]);
        Some(MethodType {
            type_params: Vec::new(),
            function: Function {
                params,
                return_type,
            },
            block,
        })
    }

    /// `MethodType#instantiate`: the type parameters dropped and substituted.
    pub fn instantiate(&mut self, method_type: &MethodType, s: &Substitution) -> MethodType {
        let mut without = method_type.clone();
        without.type_params.clear();
        let id = self.write_method_type(&without);
        let applied = self.apply(id, s);
        self.read_method_type(applied)
    }

    /// `Var.fresh_name`.
    pub fn fresh_name(&mut self, name: Symbol) -> Symbol {
        self.fresh += 1;
        let text = format!("{}({})", self.types.text(name), self.fresh);
        self.types.symbol(&text)
    }

    /// `TypeParam.rename(params)`: every parameter to a fresh name.
    pub fn rename(&mut self, params: &[TypeParam]) -> (Vec<TypeParam>, Substitution) {
        let names: Vec<Symbol> = params.iter().map(|p| p.name).collect();
        let fresh: Vec<Symbol> = names.iter().map(|&n| self.fresh_name(n)).collect();
        self.rename_to(params, &names, &fresh)
    }

    /// `TypeParam.rename(params, conflicting_names, new_names)`.
    pub fn rename_to(
        &mut self,
        params: &[TypeParam],
        names: &[Symbol],
        new_names: &[Symbol],
    ) -> (Vec<TypeParam>, Substitution) {
        if names.is_empty() {
            return (params.to_vec(), Substitution::empty(self));
        }
        let var = self.k.var;
        let vars: Vec<TypeId> = new_names
            .iter()
            .map(|&n| self.types.intern(var, n, &[]))
            .collect();
        let s = Substitution::build(names, &vars);
        let renamed = params
            .iter()
            .map(|param| {
                let index = names.iter().position(|&n| n == param.name);
                if index.is_some() || param.upper_bound.is_some() {
                    TypeParam {
                        name: index.map_or(param.name, |i| new_names[i]),
                        upper_bound: param.upper_bound.map(|ub| self.apply(ub, &s)),
                        default_type: param.default_type.map(|d| self.apply(d, &s)),
                        ..param.clone()
                    }
                } else {
                    param.clone()
                }
            })
            .collect();
        (renamed, s)
    }

    /// `Steep::AST::Types#level`, joined as Ruby's `level.join` does.
    pub fn level(&self, id: TypeId) -> Vec<i64> {
        let kind = self.kind(id);
        let k = &self.k;
        if kind == k.bot || kind == k.top {
            return vec![2];
        }
        if kind == k.any {
            return vec![1];
        }
        let children: Vec<TypeId> = if kind == k.union
            || kind == k.intersection
            || kind == k.tuple
            || kind == k.name_instance
            || kind == k.interface
            || kind == k.alias
        {
            self.kids(id).to_vec()
        } else if kind == k.record {
            self.kids(id).iter().map(|&f| self.kids(f)[0]).collect()
        } else if kind == k.proc || kind == k.closed_proc {
            let mut children = Vec::new();
            for &kid in self.kids(id) {
                let kid_kind = self.kind(kid);
                if kid_kind == k.function {
                    children.extend(self.each_type(kid));
                } else if kid_kind == k.block {
                    children.extend(self.each_type(self.kids(kid)[0]));
                } else {
                    children.push(kid);
                }
            }
            children
        } else {
            return vec![0];
        };
        let mut levels: Vec<Vec<i64>> = children.iter().map(|&c| self.level(c)).collect();
        levels.sort_by_key(|level| std::cmp::Reverse(level.len()));
        let mut summed: Vec<i64> = Vec::new();
        for level in levels {
            if summed.is_empty() {
                summed = level;
                continue;
            }
            for (i, value) in level.into_iter().enumerate() {
                summed[i] += value;
            }
        }
        let mut out = vec![0];
        out.extend(summed);
        out
    }
}

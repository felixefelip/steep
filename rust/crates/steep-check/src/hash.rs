//! Hash literals: `type_hash`, `type_hash_record`, and the fork's
//! `HashMutation.held_literal` (a hash a held local is set to is the record
//! it is written as).

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::construction::{Construction, Context, Pair, UNSUPPORTED};
use crate::literal::escape;

/// The `Record` key a `sym`, `int`, `str`, `true` or `false` node writes,
/// as `Canon.value` spells it.
pub(crate) fn record_key(node: &Tree) -> Option<String> {
    match (node.kind, node.children.first()) {
        ("sym", Some(Child::Sym(name))) => Some(format!("y:{}", escape(name))),
        ("str", Some(Child::Str(text))) => Some(format!("s:{}", escape(text))),
        ("int", Some(Child::Int(text))) => Some(format!("i:{text}")),
        ("true", _) => Some("b:true".to_string()),
        ("false", _) => Some("b:false".to_string()),
        _ => None,
    }
}

fn pairs(node: &Tree) -> Vec<&Tree> {
    node.children
        .iter()
        .filter_map(|c| match c {
            Child::Node(t) => Some(t),
            _ => None,
        })
        .collect()
}

impl Construction<'_, '_> {
    /// `synthesize` of `:hash` and `:kwargs`.
    pub(crate) fn synthesize_hash(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let pair = self.type_hash(ctx, node, hint)?;
        if let Some(held) = self.held_literal(&pair.1, node, hint) {
            return Ok(held);
        }
        let any = self.base_of(|k| k.any);
        let k = self.builder.factory.steep.k.name_instance;
        let untyped_hash = self.builder.factory.steep.intern(k, "::Hash", &[any, any]);
        if pair.0 == untyped_hash {
            let quiet = hint.is_some_and(|h| {
                self.untyped(h) || self.is_kind(h, |k| k.top) || self.is_kind(h, |k| k.void)
            });
            if !quiet && hint != Some(pair.0) {
                self.typing
                    .borrow_mut()
                    .add_error("Ruby::UnannotatedEmptyCollection", node);
            }
        }
        Ok(pair)
    }

    /// `type_hash`.
    pub(crate) fn type_hash(
        &mut self,
        ctx: &Context,
        node: &Tree,
        hint: Option<TypeId>,
    ) -> Res<Pair> {
        let hint = match hint {
            Some(h) => self.builder.factory.deep_expand_alias(h)?,
            None => None,
        };
        if let Some(h) = hint {
            if self.is_kind(h, |k| k.record) {
                self.typing.borrow_mut().new_child();
                let result = self.type_hash_record(ctx, node, Some(h));
                let layer = self.typing.borrow_mut().take_child();
                if let Some(pair) = result? {
                    self.typing.borrow_mut().merge(layer);
                    return Ok(pair);
                }
            } else if self.is_kind(h, |k| k.union) {
                for member in self.builder.factory.steep.kids(h).to_vec() {
                    self.typing.borrow_mut().new_child();
                    let result = self.type_hash(ctx, node, Some(member));
                    let layer = self.typing.borrow_mut().take_child();
                    let (ty, constr) = result?;
                    if self.check_relation(&constr, ty, member)?.success() {
                        self.typing.borrow_mut().merge(layer);
                        return Ok((ty, constr));
                    }
                }
            }
        }
        let steep = &self.builder.factory.steep;
        let (key_hint, value_hint) = match hint {
            Some(h)
                if steep.kind(h) == steep.k.name_instance
                    && steep.types.text(steep.atom(h)) == "::Hash" =>
            {
                let args = steep.kids(h);
                (args.first().copied(), args.get(1).copied())
            }
            _ => (None, None),
        };
        let mut key_types = Vec::new();
        let mut value_types = Vec::new();
        let mut constr = ctx.clone();
        let elements = pairs(node);
        if elements.is_empty() {
            key_types.extend(key_hint);
            value_types.extend(value_hint);
        }
        for element in elements {
            match element.kind {
                "pair" => {
                    let key = element.node(0).ok_or("pair key")?;
                    let value = element.node(1).ok_or("pair value")?;
                    let (key_type, next) = self.synthesize(&constr, key, key_hint, false)?;
                    let (value_type, next) = self.synthesize(&next, value, value_hint, false)?;
                    constr = next;
                    key_types.push(key_type);
                    value_types.push(value_type);
                }
                "kwsplat" => {
                    let any = self.base_of(|k| k.any);
                    let k = self.builder.factory.steep.k.name_instance;
                    let hint_hash = self.builder.factory.steep.intern(
                        k,
                        "::Hash",
                        &[key_hint.unwrap_or(any), value_hint.unwrap_or(any)],
                    );
                    let value = element.node(0).ok_or("a splat's value")?;
                    let (ty, _) = self.synthesize(&constr, value, Some(hint_hash), false)?;
                    self.typing.borrow_mut().add_typing(element, ty);
                    if let Some((key, value)) = self.hash_splat_key_value(ty) {
                        key_types.push(key);
                        value_types.push(value);
                    }
                }
                _ => return Err(format!("{UNSUPPORTED} `{}`", element.kind)),
            }
        }
        key_types.retain(|&t| !self.untyped(t));
        value_types.retain(|&t| !self.untyped(t));
        let any = self.base_of(|k| k.any);
        if key_types.is_empty() {
            key_types.push(any);
        }
        if value_types.is_empty() {
            value_types.push(any);
        }
        let steep = &mut self.builder.factory.steep;
        let key = steep.union(&key_types);
        let value = steep.union(&value_types);
        let hash = steep.intern(steep.k.name_instance, "::Hash", &[key, value]);
        self.typing.borrow_mut().add_typing(node, hash);
        Ok((hash, constr))
    }

    /// `HashSplat.key_value`: what `**value` adds to a hash's keys and
    /// values.
    fn hash_splat_key_value(&mut self, ty: TypeId) -> Option<(TypeId, TypeId)> {
        let steep = &self.builder.factory.steep;
        if steep.kind(ty) == steep.k.name_instance && steep.types.text(steep.atom(ty)) == "::Hash" {
            let args = steep.kids(ty);
            return Some((args[0], args[1]));
        }
        if steep.kind(ty) != steep.k.record {
            return None;
        }
        let fields = steep.kids(ty).to_vec();
        let mut keys = Vec::new();
        let mut values = Vec::new();
        for field in fields {
            let atom = self.atom_text(field);
            let k = self.builder.factory.steep.k.literal;
            keys.push(self.builder.factory.steep.intern(k, &atom, &[]));
            values.push(self.builder.factory.steep.kids(field)[0]);
        }
        let steep = &mut self.builder.factory.steep;
        Some((steep.union(&keys), steep.union(&values)))
    }

    /// `type_hash_record`: the hash as the record it writes, every key a
    /// literal; `None` where one is not.
    pub(crate) fn type_hash_record(
        &mut self,
        ctx: &Context,
        node: &Tree,
        record: Option<TypeId>,
    ) -> Res<Option<Pair>> {
        let hints: Vec<(String, TypeId, bool)> = match record {
            Some(r) => {
                let steep = &self.builder.factory.steep;
                steep
                    .kids(r)
                    .iter()
                    .map(|&field| {
                        (
                            steep.types.text(steep.atom(field)).to_string(),
                            steep.kids(field)[0],
                            steep.kind(field) == steep.k.field,
                        )
                    })
                    .collect()
            }
            None => Vec::new(),
        };
        let mut constr = ctx.clone();
        let mut elements: Vec<(String, TypeId)> = Vec::new();
        for child in pairs(node) {
            if child.kind != "pair" {
                return Ok(None);
            }
            let key_node = child.node(0).ok_or("pair key")?;
            let value_node = child.node(1).ok_or("pair value")?;
            let Some(key) = record_key(key_node) else {
                return Ok(None);
            };
            let k = self.builder.factory.steep.k.literal;
            let literal = self.builder.factory.steep.intern(k, &key, &[]);
            constr = self.synthesize(&constr, key_node, Some(literal), false)?.1;
            let hint = hints
                .iter()
                .find(|(name, _, _)| *name == key)
                .map(|&(_, t, _)| t);
            let (mut value_type, next) = self.synthesize(&constr, value_node, hint, false)?;
            constr = next;
            match hint {
                Some(hint) => {
                    if self.untyped(value_type) {
                        value_type = hint;
                    }
                }
                None => self
                    .typing
                    .borrow_mut()
                    .add_error("Ruby::UnknownRecordKey", key_node),
            }
            match elements.iter_mut().find(|(name, _)| *name == key) {
                Some(slot) => slot.1 = value_type,
                None => elements.push((key, value_type)),
            }
        }
        let steep = &mut self.builder.factory.steep;
        let fields: Vec<TypeId> = elements
            .iter()
            .map(|(key, value)| {
                let required = match record {
                    Some(_) => hints.iter().any(|(name, _, req)| name == key && *req),
                    None => true,
                };
                let kind = if required {
                    steep.k.field
                } else {
                    steep.k.optional_field
                };
                steep.intern(kind, key, &[*value])
            })
            .collect();
        let ty = steep.intern(steep.k.record, "", &fields);
        self.typing.borrow_mut().add_typing(node, ty);
        Ok(Some((ty, constr)))
    }

    /// `HashMutation.held_literal`: a hash a held local is set to, with no
    /// hint, is the record it writes, where that is a state.
    fn held_literal(&mut self, ctx: &Context, node: &Tree, hint: Option<TypeId>) -> Option<Pair> {
        if node.kind != "hash" || hint.is_some() {
            return None;
        }
        let method = ctx.method.clone()?;
        if !self.analyses(&method).held_locals.held_value(node) {
            return None;
        }
        let record = self.written_record(node)?;
        if !self.state_value(record) {
            return None;
        }
        self.typing.borrow_mut().add_typing(node, record);
        Some((record, ctx.clone()))
    }

    /// `Specializations::Arguments.written_record`, with nothing vouched for.
    pub(crate) fn written_record(&mut self, node: &Tree) -> Option<TypeId> {
        if node.kind != "hash" {
            return None;
        }
        let mut fields = Vec::new();
        for pair in pairs(node) {
            if pair.kind != "pair" {
                return None;
            }
            let key = pair.node(0)?;
            let value = pair.node(1)?;
            if !matches!(key.kind, "sym" | "str" | "int") {
                return None;
            }
            self.typing.borrow().type_of(value)?;
            let ty = self.argument_type(value)?;
            let field = self.builder.factory.steep.k.field;
            let field = self
                .builder
                .factory
                .steep
                .intern(field, &record_key(key)?, &[ty]);
            fields.push(field);
        }
        let record = self.builder.factory.steep.k.record;
        Some(self.builder.factory.steep.intern(record, "", &fields))
    }

    /// `Specializations::Arguments.argument_type`, with no exact self and
    /// nothing vouched for.
    fn argument_type(&mut self, node: &Tree) -> Option<TypeId> {
        if matches!(node.kind, "str" | "sym" | "int") {
            let atom = crate::literal::written_literal(node)?;
            let k = self.builder.factory.steep.k.literal;
            return Some(self.builder.factory.steep.intern(k, &atom, &[]));
        }
        if let Some(record) = self.written_record(node) {
            return Some(record);
        }
        let ty = self.typing.borrow().type_of(node)?;
        let steep = &mut self.builder.factory.steep;
        let kind = steep.kind(ty);
        let any = steep.base(steep.k.any);
        let union_or_untyped = |steep: &mut crate::types::Steep, types: &[TypeId]| {
            if types.is_empty() {
                any
            } else {
                steep.union(types)
            }
        };
        if kind == steep.k.tuple {
            if node.kind == "array" {
                return Some(ty);
            }
            let members = steep.kids(ty).to_vec();
            let element = union_or_untyped(steep, &members);
            return Some(steep.intern(steep.k.name_instance, "::Array", &[element]));
        }
        if kind == steep.k.record {
            let fields = steep.kids(ty).to_vec();
            let mut keys = Vec::new();
            let mut values = Vec::new();
            for field in fields {
                let atom = steep.types.text(steep.atom(field)).to_string();
                let lit = steep.intern(steep.k.literal, &atom, &[]);
                keys.push(lit);
                values.push(steep.kids(field)[0]);
            }
            let key = union_or_untyped(steep, &keys);
            let value = union_or_untyped(steep, &values);
            return Some(steep.intern(steep.k.name_instance, "::Hash", &[key, value]));
        }
        Some(ty)
    }

    /// `ObjectStates.state_value?`, for the types the port has.
    fn state_value(&self, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        self.fixed(ty)
            || crate::types::contents_state(steep, ty)
            || kind == steep.k.tuple
            || kind == steep.k.regexp_literal
            || kind == steep.k.singleton
            || (kind == steep.k.record
                && steep
                    .kids(ty)
                    .iter()
                    .all(|&f| self.held_record_value(steep.kids(f)[0])))
    }

    /// `ObjectStates.fixed?`.
    pub(crate) fn fixed(&self, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind == steep.k.literal {
            return !steep.types.text(steep.atom(ty)).starts_with("s:");
        }
        if kind == steep.k.nil {
            return true;
        }
        if kind == steep.k.object_state {
            return !crate::types::contents_state(steep, ty);
        }
        kind == steep.k.union && steep.kids(ty).iter().all(|&m| self.fixed(m))
    }

    /// `HashMutation.held_value?`.
    fn held_record_value(&self, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        self.record_value(ty)
            || (steep.kind(ty) == steep.k.record
                && steep
                    .kids(ty)
                    .iter()
                    .all(|&f| self.record_value(steep.kids(f)[0])))
    }

    /// `HashMutation.record_value?`.
    pub(crate) fn record_value(&self, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind == steep.k.union {
            return steep.kids(ty).iter().all(|&m| self.record_value(m));
        }
        self.fixed(ty)
            || kind == steep.k.any
            || kind == steep.k.regexp_literal
            || kind == steep.k.singleton
            || kind == steep.k.anonymous_class
            || kind == steep.k.name_instance
    }
}

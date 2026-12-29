//! `StringMutation.fold_in_place` and the fork's `HashMutation.fold_record`:
//! after a call with no block, what a call on a record answers and what it
//! leaves the variable holding — a read by literal key, a query, `except` and
//! `merge`, and a literal-key write on a held local or along a path into one,
//! or into the hash a class memo keeps (`stored_in_memo`). No specialization
//! runs, as in the oracle.

use steep_rbs::definition::Res;
use steep_syntax::{Child, Tree};
use steep_types::TypeId;

use crate::construction::{Construction, Context, Pair};
use crate::local_assignments::sym;
use crate::object_states::WRITES;

pub(crate) const KEY_READ: &[&str] = &["::Hash#[]"];
pub(crate) const KEY_QUERY: &[&str] = &[
    "::Hash#key?",
    "::Hash#has_key?",
    "::Hash#include?",
    "::Hash#member?",
];
const QUIET_READS: &[&str] = &[
    "::Hash#key?",
    "::Hash#has_key?",
    "::Hash#include?",
    "::Hash#member?",
    "::Hash#size",
    "::Hash#length",
    "::Hash#empty?",
    "::Hash#keys",
];
pub(crate) const STORES: &[&str] = &["::Hash#[]=", "::Hash#store"];
const CLEARS: &[&str] = &["::Hash#clear"];
const COMBINES: &[&str] = &["::Hash#except", "::Hash#merge", "::Hash#merge!"];

/// `HashMutation::EACH`.
const EACH: &str = "::Hash#each";

/// `HashMutation.blocked?`.
pub(crate) fn hash_blocked(
    registry: &crate::literal_method_registry::LiteralMethodRegistry,
    key: &str,
) -> bool {
    registry.blocked(key) || (key.starts_with("::Enumerable#") && registry.blocked(EACH))
}
/// `StringMutation::IN_PLACE`.
const STRING_IN_PLACE: &str = "::String#sub!";

/// A record's fields in order: key atom, value, required.
#[derive(Clone)]
pub(crate) struct Fields(pub(crate) Vec<(String, TypeId, bool)>);

impl Fields {
    pub(crate) fn get(&self, key: &str) -> Option<(TypeId, bool)> {
        self.0
            .iter()
            .find(|(k, _, _)| k == key)
            .map(|&(_, v, r)| (v, r))
    }

    /// `elements.merge(key => value)`, with `required` the key's new
    /// requiredness.
    pub(crate) fn with(mut self, key: &str, value: TypeId, required: bool) -> Fields {
        match self.0.iter_mut().find(|(k, _, _)| k == key) {
            Some(slot) => {
                slot.1 = value;
                slot.2 = required;
            }
            None => self.0.push((key.to_string(), value, required)),
        }
        self
    }

    fn without(mut self, key: &str) -> Fields {
        self.0.retain(|(k, _, _)| k != key);
        self
    }
}

/// `HashMutation.holder_of`: what a followed record is read off.
#[derive(Clone)]
pub(crate) enum Holder<'t> {
    /// A local nothing else names, or an ivar of `self` the body was
    /// entered with.
    Variable(String),
    /// A reader off `object`, whose state keeps the record in `ivar`.
    Read {
        object: &'t Tree,
        state: TypeId,
        ivar: String,
    },
}

impl Construction<'_, '_> {
    /// `CollectionMutation.only?`: every method a call may resolve to is one
    /// of `allowed`, and the project replaced none of them.
    pub(crate) fn only(&self, keys: &[String], allowed: &[&str]) -> bool {
        !keys.is_empty()
            && keys
                .iter()
                .all(|key| allowed.contains(&key.as_str()) && !self.registry.blocked(key))
    }

    /// `HashMutation.blocked?`: an `Enumerable` method a hash runs walks it
    /// with its `each`.
    pub(crate) fn hash_blocked(&self, key: &str) -> bool {
        hash_blocked(self.registry, key)
    }

    /// `HashMutation.reads?`.
    pub(crate) fn hash_reads(&self, keys: &[String]) -> bool {
        !keys.is_empty()
            && keys.iter().all(|key| {
                crate::object_states::READS.contains(&key.as_str()) && !self.hash_blocked(key)
            })
    }

    /// `StringMutation.fold_in_place`, after a call with no block.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn fold_in_place(
        &mut self,
        ctx: Context,
        node: &Tree,
        receiver: &Tree,
        receiver_type: TypeId,
        method_name: &str,
        arguments: &[&Tree],
        ty: TypeId,
        private: bool,
    ) -> Res<Pair> {
        if self.is_kind(receiver_type, |k| k.tuple) {
            return self.fold_array_in_place(
                ctx,
                node,
                receiver,
                receiver_type,
                method_name,
                arguments,
                ty,
                private,
            );
        }
        if let Some(record) =
            crate::types::state_contents(&self.builder.factory.steep, receiver_type)
        {
            return self.fold_in_state(
                ctx,
                node,
                receiver,
                (receiver_type, record),
                method_name,
                arguments,
                ty,
                private,
            );
        }
        if self.is_kind(receiver_type, |k| k.record) || self.record_union(receiver_type) {
            return self.fold_record(
                ctx,
                node,
                receiver,
                receiver_type,
                method_name,
                arguments,
                ty,
                private,
            );
        }
        if self.is_kind(receiver_type, |k| k.literal)
            && self.atom_of(receiver_type).starts_with("s:")
        {
            return self.fold_string_in_place(
                ctx,
                node,
                receiver,
                receiver_type,
                method_name,
                arguments,
                ty,
                private,
            );
        }
        Ok((ty, ctx))
    }

    /// `StringMutation.fold_in_place` on a literal string: what an in-place
    /// method answers on a copy is what the receiver holds after it, unless
    /// it answers nil and changed nothing.
    #[allow(clippy::too_many_arguments)]
    fn fold_string_in_place(
        &mut self,
        ctx: Context,
        node: &Tree,
        receiver: &Tree,
        receiver_type: TypeId,
        method_name: &str,
        arguments: &[&Tree],
        ty: TypeId,
        private: bool,
    ) -> Res<Pair> {
        let string = self.instance("::String");
        let keys = self.method_keys(&ctx, string, method_name, private)?;
        if keys.len() != 1 || keys[0] != STRING_IN_PLACE {
            return Ok((ty, ctx));
        }
        let Some(operands) = self.operand_types(&ctx, arguments)? else {
            return Ok((ty, ctx));
        };
        let returned = {
            let steep = &mut self.builder.factory.steep;
            let mut folder = self.folder.borrow_mut();
            crate::literal::fold_key(
                steep,
                &mut *folder,
                self.registry,
                &keys[0],
                receiver_type,
                &operands,
            )
        };
        let Some(returned) = returned else {
            return Ok((ty, ctx));
        };
        if !self.check_relation(&ctx, returned, ty)?.success() {
            return Ok((ty, ctx));
        }
        let held = if self.is_kind(returned, |k| k.nil) {
            receiver_type
        } else {
            returned
        };
        let ctx = match (receiver.kind, sym(receiver.children.first())) {
            ("lvar", Some(name)) => ctx.with_env(ctx.env.refine_types(&[(name, held)], &[], &[])),
            ("ivar", Some(name)) => ctx.with_env(ctx.env.refine_types(&[], &[(name, held)], &[])),
            _ => ctx,
        };
        self.typing.borrow_mut().add_typing(node, returned);
        Ok((returned, ctx))
    }

    /// `HashMutation.fold_in_place` on a hash's state: a key read answers
    /// what it holds or what `default` answers for a key it lacks; any
    /// other call folds over its contents.
    #[allow(clippy::too_many_arguments)]
    fn fold_in_state(
        &mut self,
        ctx: Context,
        node: &Tree,
        receiver: &Tree,
        (state, record): (TypeId, TypeId),
        method_name: &str,
        arguments: &[&Tree],
        ty: TypeId,
        private: bool,
    ) -> Res<Pair> {
        let hash = self.untyped_hash();
        let keys = self.method_keys(&ctx, hash, method_name, private)?;
        if self.only(&keys, KEY_READ) {
            if let Some(answer) = self.missed(&ctx, node, receiver, record, arguments, ty)? {
                return Ok(answer);
            }
            return self.held_entry(ctx, node, record, arguments, ty);
        }
        let reads = self.hash_reads(&keys);
        let ty = if !reads && crate::types::state_in(&self.builder.factory.steep, ty) == Some(state)
        {
            self.unknown_contents(&ctx, receiver)
        } else {
            ty
        };
        self.fold_record(
            ctx,
            node,
            receiver,
            record,
            method_name,
            arguments,
            ty,
            private,
        )
    }

    /// `HashMutation.missed`: `[]` under a literal key the record does not
    /// hold answers what `default(key)` does, where that is narrower.
    fn missed(
        &mut self,
        ctx: &Context,
        node: &Tree,
        receiver: &Tree,
        record: TypeId,
        arguments: &[&Tree],
        ty: TypeId,
    ) -> Res<Option<Pair>> {
        let [argument] = arguments else {
            return Ok(None);
        };
        let key = self.first_operand(ctx, arguments)?;
        let Some(key) = self.record_key(key)? else {
            return Ok(None);
        };
        if self.fields(record).get(&key).is_some() {
            return Ok(None);
        }
        let copy = crate::op_assignments::Copy {
            tree: Box::new(crate::op_assignments::made(
                "send",
                vec![
                    Child::Node(receiver.clone()),
                    Child::Sym(b"default".to_vec()),
                    Child::Node((*argument).clone()),
                ],
                node,
            )),
            shared: vec![(receiver, vec![0]), (argument, vec![2])],
        };
        let (default, _) = self.synthesize_made(ctx, copy, None)?;
        if self.check_relation(ctx, default, ty)?.failure() {
            return Ok(None);
        }
        self.typing.borrow_mut().add_typing(node, default);
        Ok(Some((default, ctx.clone())))
    }

    /// `HashMutation.held_entry`: what the record holds under a literal key
    /// it requires.
    fn held_entry(
        &mut self,
        ctx: Context,
        node: &Tree,
        record: TypeId,
        arguments: &[&Tree],
        ty: TypeId,
    ) -> Res<Pair> {
        if arguments.len() != 1 {
            return Ok((ty, ctx));
        }
        let key = self.first_operand(&ctx, arguments)?;
        let Some(key) = self.record_key(key)? else {
            return Ok((ty, ctx));
        };
        match self.fields(record).get(&key) {
            Some((entry, true)) => {
                self.typing.borrow_mut().add_typing(node, entry);
                Ok((entry, ctx))
            }
            _ => Ok((ty, ctx)),
        }
    }

    /// `HashMutation.unknown_contents`: the hash an ivar is declared as,
    /// without `nil`, or `Hash[untyped, untyped]`.
    pub(crate) fn unknown_contents(&mut self, ctx: &Context, receiver: &Tree) -> TypeId {
        if receiver.kind == "ivar" {
            if let Some(name) = sym(receiver.children.first()) {
                if let Some(declared) = ctx.env.declared_ivar(&name) {
                    let steep = &mut self.builder.factory.steep;
                    if steep.kind(declared) == steep.k.union {
                        let members: Vec<TypeId> = steep
                            .kids(declared)
                            .iter()
                            .copied()
                            .filter(|&t| steep.kind(t) != steep.k.nil)
                            .collect();
                        return steep.union(&members);
                    }
                    return declared;
                }
            }
        }
        self.untyped_hash()
    }

    #[allow(clippy::too_many_arguments)]
    fn fold_record(
        &mut self,
        ctx: Context,
        node: &Tree,
        receiver: &Tree,
        receiver_type: TypeId,
        method_name: &str,
        arguments: &[&Tree],
        ty: TypeId,
        private: bool,
    ) -> Res<Pair> {
        let hash = self.untyped_hash();
        let keys = self.method_keys(&ctx, hash, method_name, private)?;
        let receiver_type = self
            .left_by_arguments(&ctx, receiver)
            .unwrap_or(receiver_type);
        if let Some(answer) = self.queried(&ctx, node, receiver_type, &keys, arguments)? {
            return Ok(answer);
        }
        if let Some(answer) =
            self.combined(&ctx, node, receiver, receiver_type, &keys, arguments)?
        {
            return Ok(answer);
        }
        if self.record_union(receiver_type) {
            return self.read_union(ctx, node, receiver_type, &keys, arguments, ty);
        }
        let memo = self.memo_held_ivar(&ctx, receiver, receiver_type)?;
        let followed =
            receiver.kind == "lvar" || (memo.is_none() && self.entered_with(&ctx, receiver));
        if followed && self.only(&keys, WRITES) {
            return self.written(ctx, node, receiver, receiver_type, &keys, arguments, ty);
        }
        if self.only(&keys, WRITES) {
            if let Some((state, ivar)) = self.read_off_state(receiver)? {
                return self.written_through(
                    ctx,
                    node,
                    receiver.node(0).ok_or("an object")?,
                    (state, &ivar),
                    receiver_type,
                    &keys,
                    arguments,
                    ty,
                );
            }
        }
        if self.only(&keys, WRITES) && self.is_kind(receiver_type, |k| k.record) {
            if let Some(along) = self.path(&ctx, receiver, true)? {
                return self.written_along(ctx, node, along, receiver_type, &keys, arguments, ty);
            }
        }
        if self.only(&keys, KEY_READ) {
            return match self.read(&ctx, receiver_type, memo.as_deref(), arguments)? {
                Some(read) => {
                    self.typing.borrow_mut().add_typing(node, read);
                    Ok((read, ctx))
                }
                None => self.read_by_key(ctx, receiver, arguments, ty),
            };
        }
        match memo {
            Some(ivar) if self.only(&keys, STORES) => {
                self.stored_in_memo(ctx, receiver, receiver_type, &ivar, arguments, ty)
            }
            _ => Ok((ty, ctx)),
        }
    }

    /// `HashMutation.held_ivar`: the ivar of the hash memo a record is
    /// read through, on `self` or by the ivar a class body set it to.
    pub(crate) fn memo_held_ivar(
        &mut self,
        ctx: &Context,
        receiver: &Tree,
        receiver_type: TypeId,
    ) -> Res<Option<String>> {
        let steep = &self.builder.factory.steep;
        if steep.kind(receiver_type) != steep.k.record
            || steep.kind(ctx.self_type()) != steep.k.singleton
        {
            return Ok(None);
        }
        let singleton = steep.types.text(steep.atom(ctx.self_type())).to_string();
        if crate::hash_elements::on_self(receiver) {
            let call = self.typing.borrow().call_of(receiver).cloned();
            return match call.filter(|call| call.kind == crate::construction::CallKind::Typed) {
                Some(call) => self.tracked_hash_named(ctx, &singleton, &call.method_name),
                None => Ok(None),
            };
        }
        if receiver.kind != "ivar" {
            return Ok(None);
        }
        let Some(ivar) = sym(receiver.children.first()) else {
            return Ok(None);
        };
        Ok(self.born_hash(ctx, &singleton, &ivar)?.then_some(ivar))
    }

    /// `HashMutation.declared_hash`: what the ivar declares, without `nil`.
    pub(crate) fn declared_hash(&mut self, ctx: &Context, ivar: &str) -> TypeId {
        let declared = ctx
            .env
            .declared_ivar(ivar)
            .unwrap_or_else(|| self.base_of(|k| k.any));
        let steep = &mut self.builder.factory.steep;
        if steep.kind(declared) != steep.k.union {
            return declared;
        }
        let members: Vec<TypeId> = steep
            .kids(declared)
            .iter()
            .copied()
            .filter(|&member| steep.kind(member) != steep.k.nil)
            .collect();
        steep.union(&members)
    }

    /// `HashMutation.stored_in_memo`: what a store into a memo's hash
    /// answers, and the record it leaves.
    fn stored_in_memo(
        &mut self,
        ctx: Context,
        receiver: &Tree,
        record: TypeId,
        ivar: &str,
        arguments: &[&Tree],
        ty: TypeId,
    ) -> Res<Pair> {
        let element = self.hash_element_stored(&ctx, receiver, record, ivar, arguments)?;
        let (object, stored) = match element {
            Some((object, stored)) => (Some(object), stored),
            None => match self.stored(&ctx, record, arguments, None)? {
                Some(stored) => (None, stored),
                None => (None, self.declared_hash(&ctx, ivar)),
            },
        };
        let ctx = if receiver.kind == "ivar" {
            ctx.with_env(ctx.env.invalidate_self_pure_calls())
        } else {
            ctx
        };
        Ok((
            object.unwrap_or(ty),
            self.remembered_as(ctx, receiver, ivar, stored),
        ))
    }

    /// `Hash[untyped, untyped]`.
    pub(crate) fn untyped_hash(&mut self) -> TypeId {
        let any = self.base_of(|k| k.any);
        let k = self.builder.factory.steep.k.name_instance;
        self.builder.factory.steep.intern(k, "::Hash", &[any, any])
    }

    fn atom_of(&self, ty: TypeId) -> &str {
        let steep = &self.builder.factory.steep;
        steep.types.text(steep.atom(ty))
    }

    fn record_union(&self, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        steep.kind(ty) == steep.k.union
            && steep
                .kids(ty)
                .iter()
                .all(|&member| steep.kind(member) == steep.k.record)
    }

    pub(crate) fn fields(&self, record: TypeId) -> Fields {
        let steep = &self.builder.factory.steep;
        Fields(
            steep
                .kids(record)
                .iter()
                .map(|&field| {
                    (
                        steep.types.text(steep.atom(field)).to_string(),
                        steep.kids(field)[0],
                        steep.kind(field) == steep.k.field,
                    )
                })
                .collect(),
        )
    }

    pub(crate) fn build_record(&mut self, fields: &Fields) -> TypeId {
        let steep = &mut self.builder.factory.steep;
        let kids: Vec<TypeId> = fields
            .0
            .iter()
            .map(|(key, value, required)| {
                let kind = if *required {
                    steep.k.field
                } else {
                    steep.k.optional_field
                };
                steep.intern(kind, key, &[*value])
            })
            .collect();
        steep.intern(steep.k.record, "", &kids)
    }

    /// `HashMutation.record_key`: a symbol's or a string's literal.
    pub(crate) fn record_key(&self, ty: Option<TypeId>) -> Res<Option<String>> {
        let Some(ty) = ty else { return Ok(None) };
        if self.is_kind(ty, |k| k.singleton) {
            return Ok(Some(format!("c:{}", self.atom_of(ty))));
        }
        if !self.is_kind(ty, |k| k.literal) {
            return Ok(None);
        }
        let atom = self.atom_of(ty);
        Ok((atom.starts_with("y:") || atom.starts_with("s:")).then(|| atom.to_string()))
    }

    /// `HashMutation.read_key`: any literal's value.
    pub(crate) fn read_key(&self, ty: Option<TypeId>) -> Res<Option<String>> {
        match ty {
            Some(ty) if self.is_kind(ty, |k| k.literal) => Ok(Some(self.atom_of(ty).to_string())),
            _ => self.record_key(ty),
        }
    }

    /// `CollectionMutation.operand_types`.
    pub(crate) fn operand_types(
        &mut self,
        ctx: &Context,
        arguments: &[&Tree],
    ) -> Res<Option<Vec<TypeId>>> {
        let mut types = Vec::new();
        for &argument in arguments {
            let Some(inferred) = self.typing.borrow().type_of(argument) else {
                return Ok(None);
            };
            types.push(self.literal_operand_type(ctx, Some(argument), inferred)?);
        }
        Ok(Some(types))
    }

    pub(crate) fn first_operand(
        &mut self,
        ctx: &Context,
        arguments: &[&Tree],
    ) -> Res<Option<TypeId>> {
        Ok(self
            .operand_types(ctx, arguments)?
            .and_then(|types| types.first().copied()))
    }

    /// `HashMutation.left_by_arguments`.
    fn left_by_arguments(&mut self, ctx: &Context, receiver: &Tree) -> Option<TypeId> {
        if receiver.kind != "lvar" {
            return None;
        }
        let name = sym(receiver.children.first())?;
        if !self.followed_local(ctx, &name) {
            return None;
        }
        ctx.env
            .name(&name)
            .filter(|&t| self.is_kind(t, |k| k.record))
    }

    /// `HashMutation.queried`: `key?` by a literal key every member holds,
    /// or none lists.
    fn queried(
        &mut self,
        ctx: &Context,
        node: &Tree,
        ty: TypeId,
        keys: &[String],
        arguments: &[&Tree],
    ) -> Res<Option<Pair>> {
        if !self.only(keys, KEY_QUERY) || arguments.len() != 1 {
            return Ok(None);
        }
        let operand = self.first_operand(ctx, arguments)?;
        let Some(key) = self.record_key(operand)? else {
            return Ok(None);
        };
        let members = if self.is_kind(ty, |k| k.union) {
            self.builder.factory.steep.kids(ty).to_vec()
        } else {
            vec![ty]
        };
        let mut held: Vec<Option<bool>> = Vec::new();
        for member in members {
            let answer = match self.fields(member).get(&key) {
                Some((_, true)) => Some(true),
                Some((_, false)) => None,
                None => Some(false),
            };
            if !held.contains(&answer) {
                held.push(answer);
            }
        }
        let [Some(value)] = held[..] else {
            return Ok(None);
        };
        let k = self.builder.factory.steep.k.literal;
        let answer = self
            .builder
            .factory
            .steep
            .intern(k, &format!("b:{value}"), &[]);
        self.typing.borrow_mut().add_typing(node, answer);
        Ok(Some((answer, ctx.clone())))
    }

    /// `HashMutation.combined`: `except` and `merge` on a record answer a
    /// new one, and so does `merge!` on one only those built.
    fn combined(
        &mut self,
        ctx: &Context,
        node: &Tree,
        receiver: &Tree,
        record: TypeId,
        keys: &[String],
        arguments: &[&Tree],
    ) -> Res<Option<Pair>> {
        if node.kind != "send"
            || !self.is_kind(record, |k| k.record)
            || keys.len() != 1
            || !self.only(keys, COMBINES)
        {
            return Ok(None);
        }
        let fields = self.fields(record);
        let combined = if keys[0] == "::Hash#except" {
            self.without(ctx, fields, arguments)?
        } else if keys[0] == "::Hash#merge" || self.built_by_combine(ctx, Some(receiver))? {
            let mut merged = Some(fields);
            for argument in arguments {
                merged = match merged {
                    Some(fields) => self.with_written(ctx, fields, argument)?,
                    None => break,
                };
            }
            merged
        } else {
            None
        };
        let Some(combined) = combined else {
            return Ok(None);
        };
        let ty = self.build_record(&combined);
        let mut typing = self.typing.borrow_mut();
        typing.add_vouched(node, ty);
        typing.add_typing(node, ty);
        drop(typing);
        Ok(Some((ty, ctx.clone())))
    }

    fn without(
        &mut self,
        ctx: &Context,
        fields: Fields,
        arguments: &[&Tree],
    ) -> Res<Option<Fields>> {
        let Some(removed) = self.operand_types(ctx, arguments)? else {
            return Ok(None);
        };
        let mut names = Vec::new();
        for key in removed {
            match self.record_key(Some(key))? {
                Some(name) => names.push(name),
                None => return Ok(None),
            }
        }
        Ok(Some(
            names
                .iter()
                .fold(fields, |fields, name| fields.without(name)),
        ))
    }

    fn with_written(
        &mut self,
        ctx: &Context,
        mut fields: Fields,
        argument: &Tree,
    ) -> Res<Option<Fields>> {
        if !matches!(argument.kind, "hash" | "kwargs") {
            return Ok(None);
        }
        for pair in crate::local_assignments::nodes(argument) {
            if pair.kind != "pair" {
                return Ok(None);
            }
            let operands: Vec<&Tree> = crate::local_assignments::nodes(pair).collect();
            let Some(types) = self.operand_types(ctx, &operands)? else {
                return Ok(None);
            };
            let value = types.get(1).and_then(|&v| self.storable_value(v));
            let key = self.record_key(types.first().copied())?;
            let (Some(key), Some(value)) = (key, value) else {
                return Ok(None);
            };
            fields = fields.with(&key, value, true);
        }
        Ok(Some(fields))
    }

    fn built_by_combine(&mut self, ctx: &Context, receiver: Option<&Tree>) -> Res<bool> {
        let Some(receiver) = receiver else {
            return Ok(false);
        };
        if receiver.kind != "send" || receiver.node(0).is_none() {
            return Ok(false);
        }
        let name = sym(receiver.children.get(1)).ok_or("method name")?;
        let hash = self.untyped_hash();
        let keys = self.method_keys(ctx, hash, &name, false)?;
        if keys.len() != 1 || !COMBINES.contains(&keys[0].as_str()) {
            return Ok(false);
        }
        Ok(keys[0] != "::Hash#merge!" || self.built_by_combine(ctx, receiver.node(0))?)
    }

    /// `HashMutation.read_union`.
    fn read_union(
        &mut self,
        ctx: Context,
        node: &Tree,
        union: TypeId,
        keys: &[String],
        arguments: &[&Tree],
        ty: TypeId,
    ) -> Res<Pair> {
        if !self.only(keys, KEY_READ) || arguments.len() != 1 {
            return Ok((ty, ctx));
        }
        let operand = self.first_operand(&ctx, arguments)?;
        let Some(key) = self.read_key(operand)? else {
            return Ok((ty, ctx));
        };
        let members = self.builder.factory.steep.kids(union).to_vec();
        let reads: Vec<TypeId> = members
            .into_iter()
            .map(|record| self.member_read(record, &key))
            .collect();
        let read = self.builder.factory.steep.union(&reads);
        self.typing.borrow_mut().add_typing(node, read);
        Ok((read, ctx))
    }

    fn member_read(&mut self, record: TypeId, key: &str) -> TypeId {
        let nil = self.base_of(|k| k.nil);
        match self.fields(record).get(key) {
            None => nil,
            Some((value, true)) => value,
            Some((value, false)) => self.builder.factory.steep.union(&[value, nil]),
        }
    }

    /// `HashMutation.read`, with no memo: `nil` under a literal key the
    /// record does not hold.
    fn read(
        &mut self,
        ctx: &Context,
        record: TypeId,
        ivar: Option<&str>,
        arguments: &[&Tree],
    ) -> Res<Option<TypeId>> {
        if arguments.len() == 1 {
            let operand = self.first_operand(ctx, arguments)?;
            if let Some(key) = self.read_key(operand)? {
                if self.fields(record).get(&key).is_some() {
                    return Ok(None);
                }
                return Ok(Some(self.base_of(|k| k.nil)));
            }
        }
        let Some(ivar) = ivar else { return Ok(None) };
        let declared = self.declared_hash(ctx, ivar);
        let steep = &self.builder.factory.steep;
        let hash = steep.kind(declared) == steep.k.name_instance
            && steep.types.text(steep.atom(declared)) == "::Hash"
            && steep.kids(declared).len() == 2;
        Ok(hash.then(|| steep.kids(declared)[1]))
    }

    /// `HashMutation.read_by_key`.
    fn read_by_key(
        &mut self,
        ctx: Context,
        receiver: &Tree,
        arguments: &[&Tree],
        ty: TypeId,
    ) -> Res<Pair> {
        let key = self.first_operand(&ctx, arguments)?;
        if key.is_some_and(|k| self.is_kind(k, |k| k.literal)) {
            return Ok((ty, ctx));
        }
        let Some(holder) = self.holder_of(&ctx, receiver)? else {
            return Ok((ty, ctx));
        };
        if !self
            .holder_record(&ctx, &holder)
            .is_some_and(|record| self.nested_in(record))
        {
            return Ok((ty, ctx));
        }
        let read = self.as_class(ty);
        let ctx = self.flattened(ctx, &holder)?;
        Ok((read, ctx))
    }

    /// `HashMutation.consumed`: a call on a record a followed local keeps,
    /// or keeps under a key, that is no step of a path leaves the local
    /// keeping its records' records as their class.
    pub(crate) fn consumed(
        &mut self,
        ctx: &Context,
        receiver: &Tree,
        receiver_type: TypeId,
        keys: &[String],
        block: bool,
    ) -> Res<Option<(TypeId, Context)>> {
        let held = self.holder_of(ctx, receiver)?;
        let holder = match &held {
            Some(holder) => holder.clone(),
            None => match self.path(ctx, receiver, false)? {
                Some((holder, _)) => holder,
                None => return Ok(None),
            },
        };
        let nested = self
            .holder_record(ctx, &holder)
            .is_some_and(|record| self.nested_in(record));
        if !nested || (!block && self.steps_only(keys)) {
            return Ok(None);
        }
        let flat = if held.is_some() {
            self.flatten(receiver_type)
        } else {
            self.storable_value(receiver_type).unwrap_or(receiver_type)
        };
        Ok(Some((flat, self.flattened(ctx.clone(), &holder)?)))
    }

    fn steps_only(&self, keys: &[String]) -> bool {
        !keys.is_empty()
            && keys.iter().all(|key| {
                (KEY_READ.contains(&key.as_str())
                    || WRITES.contains(&key.as_str())
                    || QUIET_READS.contains(&key.as_str()))
                    && !self.registry.blocked(key)
            })
    }

    /// `HashMutation.flatten`: every record a record holds as its class.
    pub(crate) fn flatten(&mut self, ty: TypeId) -> TypeId {
        if !self.nested_in(ty) {
            return ty;
        }
        if self.is_kind(ty, |k| k.record) {
            let mut fields = self.fields(ty);
            for slot in fields.0.iter_mut() {
                if self.is_kind(slot.1, |k| k.record) {
                    slot.1 = self.storable_value(slot.1).unwrap_or(slot.1);
                }
            }
            return self.build_record(&fields);
        }
        if self.is_kind(ty, |k| k.object_state) {
            let steep = &self.builder.factory.steep;
            let back = steep.kids(ty)[0];
            let ivars = crate::types::state_ivars(steep, ty);
            let flat: Vec<(String, TypeId)> = ivars
                .into_iter()
                .map(|(ivar, value)| (ivar, self.flatten(value)))
                .collect();
            return crate::types::object_state(&mut self.builder.factory.steep, back, None, flat);
        }
        let union = self.is_kind(ty, |k| k.union);
        let members = self.builder.factory.steep.kids(ty).to_vec();
        let flat: Vec<TypeId> = members.into_iter().map(|m| self.flatten(m)).collect();
        if union {
            self.builder.factory.steep.union(&flat)
        } else {
            self.builder.factory.steep.intersection(&flat)
        }
    }

    fn flattened(&mut self, ctx: Context, holder: &Holder) -> Res<Context> {
        let flat = match self.holder_record(&ctx, holder) {
            Some(record) => self.flatten(record),
            None => self.untyped_hash(),
        };
        match holder {
            Holder::Variable(name) => Ok(self.refine_holder(ctx, name, Some(flat))),
            Holder::Read {
                object,
                state,
                ivar,
            } => self.left_holding(ctx, object, *state, ivar, Some(flat)),
        }
    }

    /// `HashMutation.holder_record`: the record a holder keeps.
    fn holder_record(&self, ctx: &Context, holder: &Holder) -> Option<TypeId> {
        match holder {
            Holder::Variable(name) => ctx.env.name(name),
            Holder::Read { state, ivar, .. } => {
                crate::types::state_ivars(&self.builder.factory.steep, *state)
                    .into_iter()
                    .find(|(name, _)| name == ivar)
                    .map(|(_, value)| value)
            }
        }
    }

    /// `HashMutation.moved_holder`: `holder` keeping `record`, where it is
    /// followed; what it keeps unknown otherwise, or where `record` is
    /// none.
    fn moved_holder(
        &mut self,
        ctx: Context,
        holder: &Holder,
        record: Option<TypeId>,
    ) -> Res<Context> {
        match holder {
            Holder::Variable(name) => Ok(self.refine_holder(ctx, name, record)),
            Holder::Read {
                object,
                state,
                ivar,
            } => {
                let followed = self.followed_object(&ctx, object)?;
                self.left_holding(ctx, object, *state, ivar, record.filter(|_| followed))
            }
        }
    }

    /// `HashMutation.refine_holder`: the variable `name` holding `ty`, or
    /// what it is declared to hold where none.
    fn refine_holder(&mut self, ctx: Context, name: &str, ty: Option<TypeId>) -> Context {
        if name.starts_with('@') {
            let ty = ty.unwrap_or_else(|| self.declared_hash(&ctx, name));
            return self.refine_self_ivar(ctx, name, ty);
        }
        let ty = ty.unwrap_or_else(|| self.untyped_hash());
        self.refine_local_to(ctx, name, ty)
    }

    /// `HashMutation.as_class`.
    fn as_class(&mut self, ty: TypeId) -> TypeId {
        if self.is_kind(ty, |k| k.record) {
            return self.storable_value(ty).unwrap_or(ty);
        }
        if self.is_kind(ty, |k| k.union) {
            let members = self.builder.factory.steep.kids(ty).to_vec();
            let classes: Vec<TypeId> = members.into_iter().map(|m| self.as_class(m)).collect();
            return self.builder.factory.steep.union(&classes);
        }
        ty
    }

    /// `HashMutation.holder_of`: what `node` reads a followed record off:
    /// a reader off a state, or a local nothing else names or an ivar of
    /// `self` the body was entered with.
    fn holder_of<'t>(&mut self, ctx: &Context, node: &'t Tree) -> Res<Option<Holder<'t>>> {
        if let Some((state, ivar)) = self.read_off_state(node)? {
            let object = node.node(0).ok_or("an object")?;
            return Ok(Some(Holder::Read {
                object,
                state,
                ivar,
            }));
        }
        let name = match node.kind {
            "lvar" => sym(node.children.first()),
            _ => self.self_ivar(ctx, node)?,
        };
        let Some(name) = name else { return Ok(None) };
        let followed = match node.kind {
            "lvar" => self.followed_local(ctx, &name),
            _ => self.entered_ivar(ctx, &name),
        };
        let holds_record = ctx
            .env
            .name(&name)
            .is_some_and(|t| self.is_kind(t, |k| k.record));
        Ok((followed && holds_record).then_some(Holder::Variable(name)))
    }

    /// `HashMutation.path`: `[holder, key]` where `node` reads a symbol key
    /// off a held record.
    pub(crate) fn path<'t>(
        &mut self,
        ctx: &Context,
        node: &'t Tree,
        writing: bool,
    ) -> Res<Option<(Holder<'t>, String)>> {
        if node.kind != "send" || node.children.len() != 3 {
            return Ok(None);
        }
        if sym(node.children.get(1)).as_deref() != Some("[]") {
            return Ok(None);
        }
        let Some(key) = node
            .node(2)
            .filter(|k| k.kind == "sym")
            .and_then(crate::hash::record_key)
        else {
            return Ok(None);
        };
        let Some(holder_node) = node.node(0) else {
            return Ok(None);
        };
        let holder = match self.holder_of(ctx, holder_node)? {
            Some(holder) => Some(holder),
            None if writing => self
                .held_record_local(ctx, holder_node)
                .map(Holder::Variable),
            None => None,
        };
        Ok(holder.map(|holder| (holder, key)))
    }

    fn held_record_local(&mut self, ctx: &Context, node: &Tree) -> Option<String> {
        if node.kind != "lvar" {
            return None;
        }
        let name = sym(node.children.first())?;
        let method = ctx.method.clone()?;
        let held = self.analyses(&method).held_locals.held(&name);
        let holds_record = ctx
            .env
            .name(&name)
            .is_some_and(|t| self.is_kind(t, |k| k.record));
        (held && holds_record).then_some(name)
    }

    fn left(&mut self, ctx: &Context, node: &Tree) -> bool {
        match ctx.method.clone() {
            Some(method) => self.analyses(&method).value_uses.left(node),
            None => false,
        }
    }

    /// `HashMutation.written`: a literal-key write on a local holding a
    /// record moves the record; any other leaves the local the hash.
    #[allow(clippy::too_many_arguments)]
    fn written(
        &mut self,
        ctx: Context,
        node: &Tree,
        receiver: &Tree,
        record: TypeId,
        keys: &[String],
        arguments: &[&Tree],
        ty: TypeId,
    ) -> Res<Pair> {
        let name = sym(receiver.children.first()).ok_or("variable name")?;
        let fresh =
            self.left(&ctx, node) && (receiver.kind == "ivar" || self.followed_local(&ctx, &name));
        let (moved, answer) = self.moved(&ctx, record, keys, arguments, fresh)?;
        let left = match moved {
            Some(moved) => moved,
            None => self.unknown_contents(&ctx, receiver),
        };
        let ctx = self.refined(ctx, receiver, left);
        Ok(self.answered(ctx, node, answer, ty))
    }

    /// `HashMutation.refined`: the variable `receiver` reads holding `ty`,
    /// put back into the state it held, and the name linked to it too.
    pub(crate) fn refined(&mut self, ctx: Context, receiver: &Tree, ty: TypeId) -> Context {
        let Some(name) = sym(receiver.children.first()) else {
            return ctx;
        };
        let current = if receiver.kind == "lvar" {
            ctx.env.name(&name)
        } else {
            ctx.env.ivars.get(&name).copied()
        };
        let steep = &mut self.builder.factory.steep;
        let ty = match current {
            Some(current)
                if crate::types::contents_state(steep, current)
                    && steep.kind(ty) == steep.k.record =>
            {
                crate::types::with_contents(steep, current, ty)
            }
            _ => ty,
        };
        let ctx = self.linked_refined(ctx, receiver, current, ty);
        if receiver.kind == "lvar" {
            crate::object_states::refine_local(ctx, &name, ty, &mut self.builder.factory.steep)
        } else {
            ctx.with_env(ctx.env.refine_types(&[], &[(name, ty)], &[]))
        }
    }

    fn answered(&mut self, ctx: Context, node: &Tree, answer: Option<TypeId>, ty: TypeId) -> Pair {
        match answer {
            Some(answer) => {
                self.typing.borrow_mut().add_typing(node, answer);
                (answer, ctx)
            }
            None => (ty, ctx),
        }
    }

    /// `HashMutation.refined` of a local: a record put back into the
    /// state the local held (`rewrapped`).
    fn refine_local_to(&mut self, ctx: Context, name: &str, ty: TypeId) -> Context {
        let steep = &mut self.builder.factory.steep;
        let ty = match ctx.env.name(name) {
            Some(current)
                if crate::types::contents_state(steep, current)
                    && steep.kind(ty) == steep.k.record =>
            {
                crate::types::with_contents(steep, current, ty)
            }
            _ => ty,
        };
        crate::object_states::refine_local(ctx, name, ty, &mut self.builder.factory.steep)
    }

    /// `HashMutation.written_along`: a write on a record read by key off a
    /// held one moves it in place.
    #[allow(clippy::too_many_arguments)]
    fn written_along(
        &mut self,
        ctx: Context,
        node: &Tree,
        (holder, key): (Holder, String),
        record: TypeId,
        keys: &[String],
        arguments: &[&Tree],
        ty: TypeId,
    ) -> Res<Pair> {
        let (moved, answer) = self.moved(&ctx, record, keys, arguments, false)?;
        let outer = self.holder_record(&ctx, &holder);
        let placed = match (moved, outer) {
            (Some(moved), Some(outer)) if self.is_kind(outer, |k| k.record) => {
                let fields = self.fields(outer);
                let required = fields.get(&key).is_some_and(|(_, r)| r);
                Some(self.build_record(&fields.with(&key, moved, required)))
            }
            _ => None,
        };
        let ctx = self.moved_holder(ctx, &holder, placed)?;
        Ok(self.answered(ctx, node, answer, ty))
    }

    /// `HashMutation.read_off_state`: the state the object a reader is
    /// called on holds, and the ivar the reader answers, where that ivar
    /// holds a record.
    pub(crate) fn read_off_state(&mut self, receiver: &Tree) -> Res<Option<(TypeId, String)>> {
        if !matches!(receiver.kind, "send" | "csend") || receiver.children.len() != 2 {
            return Ok(None);
        }
        let Some(object) = receiver.node(0) else {
            return Ok(None);
        };
        let Some(object_type) = self.typing.borrow().type_of(object) else {
            return Ok(None);
        };
        let Some(state) = crate::types::state_in(&self.builder.factory.steep, object_type) else {
            return Ok(None);
        };
        let call = self.typing.borrow().call_of(receiver).cloned();
        let Some(call) = call.filter(|call| call.kind == crate::construction::CallKind::Typed)
        else {
            return Ok(None);
        };
        let ivar = match call.backing_ivar {
            Some(ivar) => Some(ivar),
            None => {
                let back = self.builder.factory.steep.kids(state)[0];
                let class = self.atom_of(back).to_string();
                self.resolved_body(&class, false, &call.method_name)
                    .and_then(|(_, body)| body.returns)
                    .map(|ivar| ivar.as_str().to_string())
            }
        };
        let Some(ivar) = ivar else {
            return Ok(None);
        };
        let held = crate::types::state_ivars(&self.builder.factory.steep, state)
            .into_iter()
            .find(|(name, _)| *name == ivar);
        Ok(match held {
            Some((_, value)) if self.is_kind(value, |k| k.record) => Some((state, ivar)),
            _ => None,
        })
    }

    /// `HashMutation.declared_on`: the type `instance` declares `ivar` with,
    /// `Hash[untyped, untyped]` where it declares none.
    /// `HashMutation.widened_by`: `record` where the write `usage` may or may
    /// not have run; `None` for a write by a key it does not name.
    pub(crate) fn widened_by(
        &mut self,
        record: TypeId,
        usage: &crate::constructor_bindings::Use,
        value: TypeId,
    ) -> Option<TypeId> {
        let fields = self.fields(record);
        let called = usage.called.as_ref().map_or("", |c| c.as_str());
        if called == "clear" {
            let all = Fields(
                fields
                    .0
                    .into_iter()
                    .map(|(k, v, _)| (k, v, false))
                    .collect(),
            );
            return Some(self.build_record(&all));
        }
        let key = format!(
            "y:{}",
            crate::literal::escape(usage.key.as_ref()?.as_str().as_bytes())
        );
        let current = fields.get(&key);
        if called == "delete" {
            let fields = Fields(
                fields
                    .0
                    .into_iter()
                    .map(|(k, v, r)| {
                        let required = r && k != key;
                        (k, v, required)
                    })
                    .collect(),
            );
            return Some(self.build_record(&fields));
        }
        let (element, required) = match current {
            Some((current, required)) => (
                self.builder.factory.steep.union(&[current, value]),
                required,
            ),
            None => (value, false),
        };
        let fields = fields.with(&key, element, required);
        Some(self.build_record(&fields))
    }

    pub(crate) fn declared_on(&mut self, instance: TypeId, ivar: &str) -> TypeId {
        let class = self.atom_of(instance).to_string();
        let declared = self
            .builder
            .factory
            .builder
            .build_instance(&class.as_str().into())
            .ok()
            .and_then(|definition| {
                definition
                    .variable_types()
                    .into_iter()
                    .find(|(tag, name, _)| *tag == "IV" && name.as_ref() == ivar)
                    .map(|(_, _, ty)| ty)
            });
        match declared {
            Some(ty) => self.builder.factory.ty(ty),
            None => self.untyped_hash(),
        }
    }

    /// `HashMutation.written_through`: a write by key on what a reader of a
    /// state answers moves the state, where one variable holds the object
    /// and is followed; otherwise the state forgets the ivar.
    #[allow(clippy::too_many_arguments)]
    fn written_through(
        &mut self,
        ctx: Context,
        node: &Tree,
        object: &Tree,
        (state, ivar): (TypeId, &str),
        record: TypeId,
        keys: &[String],
        arguments: &[&Tree],
        ty: TypeId,
    ) -> Res<Pair> {
        let followed = self.followed_object(&ctx, object)?;
        let fresh = followed && self.left(&ctx, node);
        let (moved, answer) = self.moved(&ctx, record, keys, arguments, fresh)?;
        let ctx = self.left_holding(ctx, object, state, ivar, moved.filter(|_| followed))?;
        Ok(self.answered(ctx, node, answer, ty))
    }

    /// `HashMutation.followed?`: a held local, or an ivar of `self` the
    /// method holds.
    fn followed_object(&mut self, ctx: &Context, object: &Tree) -> Res<bool> {
        if object.kind == "lvar" {
            let name = sym(object.children.first()).ok_or("local name")?;
            return Ok(match ctx.method.clone() {
                Some(method) => self.held_local(ctx, &method, &name),
                None => false,
            });
        }
        let Some(holder) = self.self_ivar(ctx, object)? else {
            return Ok(false);
        };
        let Some(method) = ctx.method.clone() else {
            return Ok(false);
        };
        Ok(self.held_ivars(ctx, &method)?.held(&holder))
    }

    /// `HashMutation.left_holding`: the variable `object` reads holding
    /// `state` with `record` in `ivar`, or without `ivar`.
    fn left_holding(
        &mut self,
        ctx: Context,
        object: &Tree,
        state: TypeId,
        ivar: &str,
        record: Option<TypeId>,
    ) -> Res<Context> {
        let variable = if object.kind == "lvar" {
            sym(object.children.first())
        } else {
            self.self_ivar(&ctx, object)?
        };
        let Some(variable) = variable else {
            return Ok(ctx);
        };
        let steep = &mut self.builder.factory.steep;
        let back = steep.kids(state)[0];
        let mut ivars = crate::types::state_ivars(steep, state);
        match record {
            Some(record) => match ivars.iter_mut().find(|(name, _)| name == ivar) {
                Some(slot) => slot.1 = record,
                None => ivars.push((ivar.to_string(), record)),
            },
            None => ivars.retain(|(name, _)| name != ivar),
        }
        let left = crate::types::object_state(steep, back, None, ivars);
        let left = match ctx.env.name(&variable) {
            Some(current) if steep.kind(current) == steep.k.intersection => {
                let members: Vec<TypeId> = steep
                    .kids(current)
                    .iter()
                    .map(|&member| if member == state { left } else { member })
                    .collect();
                steep.intersection(&members)
            }
            _ => left,
        };
        Ok(if object.kind == "lvar" {
            crate::object_states::refine_local(ctx, &variable, left, steep)
        } else {
            self.refine_self_ivar(ctx, &variable, left)
        })
    }

    /// `HashMutation.moved`: the record a write leaves, and what the call
    /// answers where the write says.
    fn moved(
        &mut self,
        ctx: &Context,
        record: TypeId,
        keys: &[String],
        arguments: &[&Tree],
        fresh: bool,
    ) -> Res<(Option<TypeId>, Option<TypeId>)> {
        if self.only(keys, STORES) {
            let fresh_value = match arguments.get(1) {
                Some(&argument) if fresh => self.fresh_record(argument)?,
                _ => None,
            };
            let stored = self.stored(ctx, record, arguments, fresh_value)?;
            return Ok((stored, fresh_value));
        }
        if self.only(keys, CLEARS) && arguments.is_empty() {
            return Ok((Some(self.build_record(&Fields(Vec::new()))), None));
        }
        self.deleted(ctx, record, arguments)
    }

    pub(crate) fn stored(
        &mut self,
        ctx: &Context,
        record: TypeId,
        arguments: &[&Tree],
        fresh_value: Option<TypeId>,
    ) -> Res<Option<TypeId>> {
        let operands = self.operand_types(ctx, arguments)?;
        let value = fresh_value.or_else(|| {
            operands
                .as_ref()
                .and_then(|o| o.get(1).copied())
                .and_then(|v| self.storable_value(v))
        });
        if arguments.len() != 2 {
            return Ok(None);
        }
        let Some(key) = self.record_key(operands.and_then(|o| o.first().copied()))? else {
            return Ok(None);
        };
        let Some(value) = value else { return Ok(None) };
        let fields = self.fields(record).with(&key, value, true);
        Ok(Some(self.build_record(&fields)))
    }

    fn deleted(
        &mut self,
        ctx: &Context,
        record: TypeId,
        arguments: &[&Tree],
    ) -> Res<(Option<TypeId>, Option<TypeId>)> {
        if arguments.len() != 1 {
            return Ok((None, None));
        }
        let operand = self.first_operand(ctx, arguments)?;
        let Some(key) = self.record_key(operand)? else {
            return Ok((None, None));
        };
        let fields = self.fields(record);
        let nil = self.base_of(|k| k.nil);
        let answer = match fields.get(&key) {
            None => nil,
            Some((value, true)) => value,
            Some((value, false)) if self.is_kind(value, |k| k.nil) => value,
            Some((value, false)) => self.builder.factory.steep.union(&[value, nil]),
        };
        let left = self.build_record(&fields.without(&key));
        Ok((Some(left), Some(answer)))
    }

    /// `HashMutation.fresh_record`: a hash literal of values a record holds.
    fn fresh_record(&mut self, argument: &Tree) -> Res<Option<TypeId>> {
        if argument.kind != "hash" {
            return Ok(None);
        }
        let Some(record) = self.site_written_record(argument, None)? else {
            return Ok(None);
        };
        let values: Vec<TypeId> = self.fields(record).0.iter().map(|&(_, v, _)| v).collect();
        Ok(values
            .into_iter()
            .all(|v| self.record_value(v))
            .then_some(record))
    }

    /// `HashMutation.storable_value`.
    pub(crate) fn storable_value(&mut self, ty: TypeId) -> Option<TypeId> {
        if self.record_value(ty) {
            return Some(ty);
        }
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind == steep.k.record {
            return Some(self.untyped_hash());
        }
        if kind == steep.k.tuple {
            let any = self.base_of(|k| k.any);
            let k = self.builder.factory.steep.k.name_instance;
            return Some(self.builder.factory.steep.intern(k, "::Array", &[any]));
        }
        if kind == steep.k.literal {
            return self
                .atom_of(ty)
                .starts_with("s:")
                .then(|| self.instance("::String"));
        }
        if kind == steep.k.union {
            let members = steep.kids(ty).to_vec();
            let stored = members
                .into_iter()
                .map(|m| self.storable_value(m))
                .collect::<Option<Vec<_>>>()?;
            return Some(self.builder.factory.steep.union(&stored));
        }
        None
    }
}

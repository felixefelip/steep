//! `ArrayMutation`: which calls leave an array a held object keeps as it
//! was, and what the pushes onto it leave there. Only for an ivar whose
//! contents the body was entered with (`CollectionMutation.entered_with?`).

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use crate::blocks::BlockCall;
use crate::construction::{sym, Construction, Context, Pair};
use crate::object_states::ARRAY_READS;

pub(crate) const IN_PLACE: &[&str] = &[
    "::Array#prepend",
    "::Array#unshift",
    "::Array#push",
    "::Array#<<",
];
pub(crate) const DELETE: &str = "::Array#delete";

impl Construction<'_, '_> {
    /// `CollectionMutation.entered_with?`: an ivar the body was entered
    /// holding, or one it assigned a state of its own.
    pub(crate) fn entered_with(&self, ctx: &Context, receiver: &Tree) -> bool {
        if receiver.kind != "ivar" {
            return false;
        }
        sym(receiver.children.first()).is_some_and(|ivar| self.entered_ivar(ctx, &ivar))
    }

    /// `Exits.followed?` where the body stands: an ivar of `self` it was
    /// entered with, or one it assigned a state of its own.
    pub(crate) fn entered_ivar(&self, ctx: &Context, ivar: &str) -> bool {
        let Some(method) = &ctx.method else {
            return false;
        };
        let Some(arguments) = self.specialization_arguments(method.def_node()) else {
            return false;
        };
        arguments.self_ivars.iter().any(|(name, _)| name == ivar)
            || self.exit_assigned(&ctx.env, &arguments, ivar)
    }

    /// `ArrayMutation.widen_receiver`: a call that may change the array,
    /// and is no push this follows, leaves the ivar holding an array whose
    /// contents are not known.
    pub(crate) fn widen_tuple(
        &mut self,
        ctx: &Context,
        receiver: &Tree,
        receiver_type: TypeId,
        method_name: &str,
        private: bool,
        block: Option<&BlockCall>,
    ) -> Res<(TypeId, Context)> {
        if !self.entered_with(ctx, receiver) {
            return Ok((receiver_type, ctx.clone()));
        }
        let keys = self.array_method_keys(ctx, method_name, private)?;
        let kept = match block {
            Some(block) => self.reading_iteration(&keys, block.node),
            None => self.only(&keys, ARRAY_READS) || self.foldable_array(&keys),
        };
        if kept {
            return Ok((receiver_type, ctx.clone()));
        }
        let widened = self.array_of_elements(receiver_type);
        Ok((widened, self.refine_ivar(ctx, receiver, widened)))
    }

    /// `ArrayMutation.fold_in_place`: after a push onto the array, with no
    /// block, the ivar holding what the push leaves where every operand is
    /// known, an array whose contents are not known otherwise.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn fold_array_in_place(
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
        if !self.entered_with(&ctx, receiver) {
            return Ok((ty, ctx));
        }
        let keys = self.array_method_keys(&ctx, method_name, private)?;
        if keys.len() == 1 && keys[0] == DELETE && !self.registry.blocked(DELETE) {
            return self.array_deleted(ctx, node, receiver, receiver_type, arguments, ty);
        }
        if !self.foldable_array(&keys) {
            return Ok((ty, ctx));
        }
        let folded = match self.operand_types(&ctx, arguments)? {
            Some(operands) => {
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
            }
            None => None,
        };
        let held = folded.unwrap_or_else(|| self.array_of_elements(receiver_type));
        let ctx = self.refine_ivar(&ctx, receiver, held);
        match folded {
            Some(folded) => {
                self.typing.borrow_mut().add_typing(node, folded);
                Ok((folded, ctx))
            }
            None => Ok((ty, ctx)),
        }
    }

    /// `ArrayMutation.deleted`: `delete` of a value on a tuple of values,
    /// the tuple without the elements equal to it, and the call answering
    /// it, or `nil` where none was. Only where equal types are exactly the
    /// values that are `==`, or on an empty tuple.
    fn array_deleted(
        &mut self,
        ctx: Context,
        node: &Tree,
        receiver: &Tree,
        receiver_type: TypeId,
        arguments: &[&Tree],
        ty: TypeId,
    ) -> Res<Pair> {
        let argument = self
            .operand_types(&ctx, arguments)?
            .and_then(|types| types.first().copied());
        let elements = self.builder.factory.steep.kids(receiver_type).to_vec();
        let compared = elements.is_empty()
            || argument.is_some_and(|argument| {
                self.compared_by_type(argument) && self.compared_by_type(receiver_type)
            });
        if arguments.len() != 1 || !compared {
            let widened = self.array_of_elements(receiver_type);
            return Ok((ty, self.refine_ivar(&ctx, receiver, widened)));
        }
        let kept: Vec<TypeId> = elements
            .iter()
            .copied()
            .filter(|&element| Some(element) != argument)
            .collect();
        let answer = match argument {
            Some(argument) if kept.len() < elements.len() => argument,
            _ => self.base_of(|k| k.nil),
        };
        let steep = &mut self.builder.factory.steep;
        let tuple = steep.intern(steep.k.tuple, "", &kept);
        let ctx = self.refine_ivar(&ctx, receiver, tuple);
        self.typing.borrow_mut().add_typing(node, answer);
        Ok((answer, ctx))
    }

    fn compared_by_type(&self, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind == steep.k.literal || kind == steep.k.nil || kind == steep.k.regexp_literal {
            return true;
        }
        kind == steep.k.tuple
            && steep
                .kids(ty)
                .iter()
                .all(|&element| self.compared_by_type(element))
    }

    fn foldable_array(&self, keys: &[String]) -> bool {
        keys.len() == 1 && IN_PLACE.contains(&keys[0].as_str()) && !self.registry.blocked(&keys[0])
    }

    /// `ArrayMutation.reading_iteration?`: an iteration of the core's whose
    /// block only reads the elements it is handed.
    fn reading_iteration(&mut self, keys: &[String], block: &Tree) -> bool {
        use crate::literal_method_registry::ITERATION;
        let reading = !keys.is_empty()
            && keys.iter().all(|key| {
                self.registry.entry_open(ITERATION, key)
                    && crate::iterations::intrinsic(key)
                        .is_some_and(|entry| !entry.writes_elements())
            });
        reading && self.reads_elements_in(block)
    }

    /// Whether a block only reads what it is handed: every call it makes on
    /// an element is a reader nothing replaces.
    pub(crate) fn reads_elements_in(&mut self, block: &Tree) -> bool {
        let text =
            crate::constructor_bindings::SourceText::new(&self.source.path, self.source.code);
        let calls = {
            let bindings = self.bindings.borrow();
            crate::constructor_bindings::uses::block_element_calls(
                &text,
                bindings.element_names(),
                block,
            )
        };
        calls.is_some_and(|calls| {
            calls
                .iter()
                .all(|name| !self.element_read_replaced(name.as_str()))
        })
    }

    /// `Array[element_type(tuple)]`: `untyped` elements for an empty one.
    fn array_of_elements(&mut self, tuple: TypeId) -> TypeId {
        let elements = self.builder.factory.steep.kids(tuple).to_vec();
        let element = if elements.is_empty() {
            self.base_of(|k| k.any)
        } else {
            self.builder.factory.steep.union(&elements)
        };
        let steep = &mut self.builder.factory.steep;
        steep.intern(steep.k.name_instance, "::Array", &[element])
    }

    fn array_method_keys(
        &mut self,
        ctx: &Context,
        method_name: &str,
        private: bool,
    ) -> Res<Vec<String>> {
        let any = self.base_of(|k| k.any);
        let array = {
            let steep = &mut self.builder.factory.steep;
            steep.intern(steep.k.name_instance, "::Array", &[any])
        };
        self.method_keys(ctx, array, method_name, private)
    }

    fn refine_ivar(&self, ctx: &Context, receiver: &Tree, ty: TypeId) -> Context {
        let Some(name) = sym(receiver.children.first()) else {
            return ctx.clone();
        };
        ctx.with_env(ctx.env.refine_types(&[], &[(name, ty)], &[]))
    }
}

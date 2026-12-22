//! `ObjectStates::MemoFallbacks`: whether each value a memo's body reads
//! ahead of the memo (`a` in `a || @@x`) is `nil` or `false`, so the body
//! hands back the memo. Each is typed where the memo's call is, on a typing
//! of its own.

use std::cell::RefCell;
use steep_types::collections::HashSet;

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use crate::construction::{Construction, Context};
use crate::constructor_bindings::canon::Canon;
use crate::constructor_bindings::Memo;

thread_local! {
    static TYPING: RefCell<HashSet<String>> = RefCell::new(HashSet::default());
}

impl Construction<'_, '_> {
    /// `MemoFallbacks.falsy?`.
    pub(crate) fn memo_fallbacks_falsy(&mut self, ctx: &Context, memo: &Memo) -> Res<bool> {
        for (at, node) in memo.fallbacks.iter().zip(&memo.fallback_nodes) {
            let key = format!("{} {}", memo.ivar.as_str(), at.canon());
            if !TYPING.with(|typing| typing.borrow_mut().insert(key.clone())) {
                return Ok(false);
            }
            let typed = self.fallback_type(ctx, node);
            TYPING.with(|typing| typing.borrow_mut().remove(&key));
            match typed? {
                Some(ty) if self.falsy_type(ty) => {}
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    fn fallback_type(&mut self, ctx: &Context, node: &Tree) -> Res<Option<TypeId>> {
        self.typing.borrow_mut().new_child();
        let result = self.synthesize(ctx, node, None, false);
        self.typing.borrow_mut().take_child();
        Ok(Some(result?.0))
    }

    fn falsy_type(&self, ty: TypeId) -> bool {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        if kind == steep.k.union {
            return steep.kids(ty).iter().all(|&member| self.falsy_type(member));
        }
        if kind == steep.k.literal {
            return steep.types.text(steep.atom(ty)) == "b:false";
        }
        kind == steep.k.nil || kind == steep.k.bot
    }
}

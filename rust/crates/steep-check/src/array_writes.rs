//! `ArrayWrites`: RBS confines what `concat`, `push`, `<<`, … are handed to
//! `Elem`. Where the checker inferred `Elem` (a literal, an object with state,
//! `self`), that bound is the class it stands for, and the writer answers both
//! element types. The declared overload stays first: a generic parameter types
//! a literal argument as its class, so `["a"] << "a"` would answer
//! `Array["a" | String]`.

use steep_types::TypeId;

use crate::construction::{Construction, Context};
use crate::iface::TypeParam;
use crate::send::decl_names;
use crate::shape::{Entry, Overload};
use crate::specializations_runner::map_children;
use crate::types::Steep;

const KEYS: &[&str] = &[
    "::Array#concat",
    "::Array#push",
    "::Array#append",
    "::Array#<<",
    "::Array#unshift",
    "::Array#prepend",
    "::Array#insert",
];

impl Construction<'_, '_> {
    /// `ArrayWrites.entry`: `None` where the method stands as declared.
    pub(crate) fn array_writes_entry(
        &mut self,
        ctx: &Context,
        entry: &Entry,
        receiver_type: TypeId,
        method_name: &str,
    ) -> Option<Entry> {
        let element = self.written_element(receiver_type)?;
        let members = if self.is_kind(element, |k| k.union) {
            self.builder.factory.steep.kids(element).to_vec()
        } else {
            vec![element]
        };
        let erased: Vec<TypeId> = members
            .into_iter()
            .map(|member| self.erased_element(ctx, member))
            .collect();
        let erased = self.builder.factory.steep.union(&erased);
        if self.builder.factory.steep.same(erased, element) {
            return None;
        }
        let mut overloads = Vec::new();
        for overload in entry.overloads.iter() {
            overloads.push(overload.clone());
            if self.array_writer(overload, method_name) {
                overloads.push(generic(
                    &mut self.builder.factory.steep,
                    overload,
                    element,
                    erased,
                ));
            }
        }
        Some(Entry {
            private: entry.private,
            overloads: overloads.into(),
        })
    }

    fn written_element(&mut self, receiver_type: TypeId) -> Option<TypeId> {
        let kids = self.builder.factory.steep.kids(receiver_type).to_vec();
        if self.is_kind(receiver_type, |k| k.tuple) {
            return (!kids.is_empty()).then(|| self.builder.factory.steep.union(&kids));
        }
        self.is_array_instance(receiver_type)
            .then(|| kids.first().copied())
            .flatten()
    }

    fn erased_element(&mut self, ctx: &Context, member: TypeId) -> TypeId {
        if self.is_kind(member, |k| k.literal) {
            self.builder.literal_back_type(member)
        } else if self.is_kind(member, |k| k.object_state) {
            self.builder.factory.steep.kids(member)[0]
        } else if self.is_kind(member, |k| k.self_type) {
            ctx.self_type()
        } else {
            member
        }
    }

    fn array_writer(&self, overload: &Overload, method_name: &str) -> bool {
        let keys = decl_names(overload, method_name);
        !keys.is_empty()
            && keys
                .iter()
                .all(|key| KEYS.contains(&key.as_str()) && !self.registry.blocked(key))
    }
}

fn generic(steep: &mut Steep, overload: &Overload, element: TypeId, erased: TypeId) -> Overload {
    let name = steep.types.symbol("Added");
    let name = steep.fresh_name(name);
    let var = steep.k.var;
    let added = steep.types.intern(var, name, &[]);
    let mut method_type = steep.read_method_type(overload.method_type);
    method_type.function.params = method_type.function.params.map(|params| {
        let params = steep.write_params(&params);
        let params = replaced(steep, params, element, added);
        steep.read_params(params)
    });
    let elements = steep.union(&[element, added]);
    let instance = steep.k.name_instance;
    method_type.function.return_type = steep.intern(instance, "::Array", &[elements]);
    method_type.type_params.push(TypeParam {
        name,
        variance: "invariant".into(),
        unchecked: false,
        upper_bound: Some(erased),
        default_type: None,
    });
    Overload {
        method_type: steep.write_method_type(&method_type),
        defs: overload.defs.clone(),
    }
}

fn replaced(steep: &mut Steep, ty: TypeId, element: TypeId, added: TypeId) -> TypeId {
    if steep.same(ty, element) {
        return added;
    }
    map_children(steep, ty, |steep, child| {
        replaced(steep, child, element, added)
    })
}

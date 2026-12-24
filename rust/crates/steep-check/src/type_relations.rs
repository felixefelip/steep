//! rbs_infer's `TypeRelations`: how a signature's type relates to the one
//! a body has, asked of the subtyping check.

use std::cell::RefCell;
use std::rc::Rc;

use steep_rbs::fragment;
use steep_types::TypeId;

use crate::builder::Builder;
use crate::subtyping::Constraints;

#[derive(Clone, Copy, Debug)]
pub enum Relation {
    /// `accepts?`: `value` satisfies a declaration of `declared`.
    Accepts,
    /// `refinement?`: `value` is strictly more precise than `declared`,
    /// with `nil` among both or neither.
    Refinement,
    /// `literal_refinement?`: the same type as `declared`, said more
    /// exactly by `value`.
    LiteralRefinement,
}

/// `None` where either type cannot be compared.
pub fn relation(
    b: &mut Builder,
    relation: Relation,
    declared: &str,
    value: &str,
) -> Result<Option<bool>, String> {
    let (Some(declared), Some(value)) =
        (context_free_type(b, declared), context_free_type(b, value))
    else {
        return Ok(None);
    };
    Ok(Some(match relation {
        Relation::Accepts => subtype(b, value, declared)?,
        Relation::Refinement => {
            subtype(b, value, declared)?
                && !subtype(b, declared, value)?
                && includes_nil(b, value) == includes_nil(b, declared)
        }
        Relation::LiteralRefinement => {
            if !literal_bearing(b, value)
                || !subtype(b, value, declared)?
                || subtype(b, declared, value)?
            {
                false
            } else {
                let widened_declared = widened(b, declared);
                let widened_value = widened(b, value);
                subtype(b, widened_value, widened_declared)?
                    && subtype(b, widened_declared, widened_value)?
            }
        }
    }))
}

/// `context_free_type`: the text as a type with every name made absolute,
/// or `None` where it does not parse, names `self`/`instance`/`class`, or
/// names a type the environment does not define.
fn context_free_type(b: &mut Builder, text: &str) -> Option<TypeId> {
    let parsed = fragment::parse_type(text, false, b.factory.builder.types_mut()).ok()??;
    let ty = b.factory.ty(parsed.ty);
    if context_dependent(b, ty) {
        return None;
    }
    absolute(b, ty)
}

fn context_dependent(b: &Builder, ty: TypeId) -> bool {
    let steep = &b.factory.steep;
    let kind = steep.kind(ty);
    kind == steep.k.self_type
        || kind == steep.k.instance
        || kind == steep.k.class
        || steep.kids(ty).iter().any(|&kid| context_dependent(b, kid))
}

fn absolute(b: &mut Builder, ty: TypeId) -> Option<TypeId> {
    let steep = &b.factory.steep;
    let kind = steep.kind(ty);
    let k = &steep.k;
    let named =
        kind == k.name_instance || kind == k.singleton || kind == k.interface || kind == k.alias;
    let atom = steep.types.text(steep.atom(ty)).to_string();
    let kids = steep.kids(ty).to_vec();
    let atom = if named {
        let name = if atom.starts_with("::") {
            atom
        } else {
            format!("::{atom}")
        };
        if !b.factory.builder.env().is_type_name(&name) {
            return None;
        }
        name
    } else {
        atom
    };
    let mapped = kids
        .iter()
        .map(|&kid| absolute(b, kid))
        .collect::<Option<Vec<_>>>()?;
    Some(rebuilt(b, ty, &atom, &mapped))
}

fn rebuilt(b: &mut Builder, ty: TypeId, atom: &str, kids: &[TypeId]) -> TypeId {
    let steep = &mut b.factory.steep;
    let kind = steep.kind(ty);
    if kind == steep.k.union {
        return steep.union(kids);
    }
    if kind == steep.k.intersection {
        return steep.intersection(kids);
    }
    if steep.kids(ty) == kids && steep.types.text(steep.atom(ty)) == atom {
        return ty;
    }
    steep.intern(kind, atom, kids)
}

fn mapped(b: &mut Builder, ty: TypeId, f: fn(&mut Builder, TypeId) -> TypeId) -> TypeId {
    let steep = &b.factory.steep;
    let atom = steep.types.text(steep.atom(ty)).to_string();
    let kids: Vec<TypeId> = steep
        .kids(ty)
        .to_vec()
        .into_iter()
        .map(|kid| f(b, kid))
        .collect();
    rebuilt(b, ty, &atom, &kids)
}

fn subtype(b: &mut Builder, sub: TypeId, sup: TypeId) -> Result<bool, String> {
    let any = b.factory.steep.base(b.factory.steep.k.any);
    let constraints = Rc::new(RefCell::new(Constraints::default()));
    Ok(!b.check(0, sub, sup, constraints, any, any, any)?.failure())
}

fn includes_nil(b: &Builder, ty: TypeId) -> bool {
    let steep = &b.factory.steep;
    let alternatives = if steep.kind(ty) == steep.k.union {
        steep.kids(ty).to_vec()
    } else {
        vec![ty]
    };
    alternatives
        .iter()
        .any(|&alt| steep.kind(alt) == steep.k.nil)
}

fn literal_bearing(b: &Builder, ty: TypeId) -> bool {
    let steep = &b.factory.steep;
    steep.kind(ty) == steep.k.literal || steep.kids(ty).iter().any(|&kid| literal_bearing(b, kid))
}

/// `widen_shape(widen_booleans(widen_literals(ty)))`.
fn widened(b: &mut Builder, ty: TypeId) -> TypeId {
    let ty = widen_literals(b, ty);
    let ty = widen_booleans(b, ty);
    widen_shape(b, ty)
}

fn widen_literals(b: &mut Builder, ty: TypeId) -> TypeId {
    if b.factory.steep.kind(ty) == b.factory.steep.k.literal {
        return b.literal_back_type(ty);
    }
    mapped(b, ty, widen_literals)
}

fn widen_booleans(b: &mut Builder, ty: TypeId) -> TypeId {
    let steep = &b.factory.steep;
    if steep.kind(ty) == steep.k.name_instance
        && matches!(
            steep.types.text(steep.atom(ty)),
            "::TrueClass" | "::FalseClass"
        )
    {
        return b.factory.steep.base(b.factory.steep.k.boolean);
    }
    mapped(b, ty, widen_booleans)
}

fn widen_shape(b: &mut Builder, ty: TypeId) -> TypeId {
    if b.factory.steep.kind(ty) == b.factory.steep.k.tuple {
        let elements: Vec<TypeId> = b
            .factory
            .steep
            .kids(ty)
            .to_vec()
            .into_iter()
            .map(|e| widen_shape(b, e))
            .collect();
        let steep = &mut b.factory.steep;
        let union = steep.union(&elements);
        let name_instance = steep.k.name_instance;
        return steep.intern(name_instance, "::Array", &[union]);
    }
    mapped(b, ty, widen_shape)
}

#[cfg(test)]
mod tests {
    use super::Relation::{self, *};

    const T: Option<bool> = Some(true);
    const F: Option<bool> = Some(false);

    /// `accepts?`, `refinement?` and `literal_refinement?`.
    type Answers = (Option<bool>, Option<bool>, Option<bool>);

    /// `(declared, value, answers)`, as Steep's Ruby `TypeRelations`
    /// answers them.
    const CASES: &[(&str, &str, Answers)] = &[
        ("::Integer", "::Integer", (T, F, F)),
        ("::String", "::Integer", (F, F, F)),
        ("::Integer?", "::Integer", (T, F, F)),
        ("(::Integer | ::String)", "::Integer", (T, T, F)),
        ("::Object", "::Integer", (T, T, F)),
        ("::Integer?", "::Integer?", (T, F, F)),
        ("::Integer", "1", (T, T, T)),
        ("::String", "\"a\"", (T, T, T)),
        ("::Symbol", "1", (F, F, F)),
        ("self", "::Integer", (None, None, None)),
        ("::Integer |", "::Integer", (None, None, None)),
        ("::Array[::Integer]", "::Array[1]", (T, T, T)),
        ("bool", "true", (T, T, T)),
    ];

    fn answers(relation: Relation) -> Vec<Option<bool>> {
        let mut test = crate::test_session::TestSession::new("", &[]);
        CASES
            .iter()
            .map(|(declared, value, ..)| test.session.relation(relation, declared, value).unwrap())
            .collect()
    }

    #[test]
    fn accepts_answers_as_the_ruby_relation_does() {
        let expected: Vec<_> = CASES.iter().map(|case| case.2 .0).collect();
        assert_eq!(answers(Accepts), expected);
    }

    #[test]
    fn refinement_answers_as_the_ruby_relation_does() {
        let expected: Vec<_> = CASES.iter().map(|case| case.2 .1).collect();
        assert_eq!(answers(Refinement), expected);
    }

    #[test]
    fn literal_refinement_answers_as_the_ruby_relation_does() {
        let expected: Vec<_> = CASES.iter().map(|case| case.2 .2).collect();
        assert_eq!(answers(LiteralRefinement), expected);
    }
}

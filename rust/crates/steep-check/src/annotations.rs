//! `AST::Annotation::Collection`: the annotations `Source#annotations`
//! hands a `def` or a block, with each type made absolute in the module
//! nesting it is read in (`Factory#absolute_type`).

use steep_rbs::definition::Res;
use steep_syntax::Tree;
use steep_types::TypeId;

use crate::annotation::Annotation;
use crate::construction::{Construction, Context};

/// The annotations of one node, as `Collection` keeps them: the last of
/// each kind wins, and variables by name.
#[derive(Clone, Debug, Default)]
pub struct Annots {
    pub vars: Vec<(String, TypeId)>,
    pub ivars: Vec<(String, TypeId)>,
    pub return_type: Option<TypeId>,
    pub block_type: Option<TypeId>,
    pub self_type: Option<TypeId>,
    /// `self_method_name`, which only the method entry facts read.
    pub self_method: Option<String>,
    pub break_type: Option<TypeId>,
    pub implements: Option<Vec<crate::annotation::ImplementsModule>>,
    /// `method_type_annotations`, each type made absolute.
    pub methods: Vec<(String, TypeId)>,
}

fn put(list: &mut Vec<(String, TypeId)>, name: &str, ty: TypeId) {
    match list.iter_mut().find(|(n, _)| n == name) {
        Some(slot) => slot.1 = ty,
        None => list.push((name.to_string(), ty)),
    }
}

impl Annots {
    pub fn var(&self, name: &str) -> Option<TypeId> {
        self.vars.iter().find(|(n, _)| n == name).map(|&(_, t)| t)
    }

    pub fn is_empty(&self) -> bool {
        self.vars.is_empty()
            && self.ivars.is_empty()
            && self.return_type.is_none()
            && self.block_type.is_none()
            && self.self_type.is_none()
            && self.break_type.is_none()
            && self.implements.is_none()
            && self.methods.is_empty()
    }
}

impl Construction<'_, '_> {
    /// `source.annotations(block: node, context: nesting)`, each type made
    /// absolute. The kinds only a class or a module reads are left out.
    pub(crate) fn annotations_of(&mut self, ctx: &Context, node: &Tree) -> Res<Annots> {
        let id = self.typing.borrow().source_id(node);
        let list: Vec<Annotation> = match self.source.annotations.get(&id) {
            Some(list) => list.clone(),
            None => return Ok(Annots::default()),
        };
        let mut annots = Annots::default();
        for annotation in list {
            match annotation {
                Annotation::VarType { name, ty } => {
                    let ty = self.absolute_type(ctx, ty);
                    put(&mut annots.vars, &name, ty);
                }
                Annotation::IvarType { name, ty } => {
                    let ty = self.absolute_type(ctx, ty);
                    put(&mut annots.ivars, &name, ty);
                }
                Annotation::ReturnType(ty) => {
                    annots.return_type = Some(self.absolute_type(ctx, ty))
                }
                Annotation::BlockType(ty) => annots.block_type = Some(self.absolute_type(ctx, ty)),
                Annotation::SelfType(ty) => annots.self_type = Some(self.absolute_type(ctx, ty)),
                Annotation::SelfMethod { ty, method } => {
                    annots.self_type = Some(self.absolute_type(ctx, ty));
                    annots.self_method = Some(method);
                }
                Annotation::BreakType(ty) => annots.break_type = Some(self.absolute_type(ctx, ty)),
                Annotation::Implements(names) => annots.implements = Some(names),
                Annotation::MethodType { name, ty } => {
                    let ty = self.absolute_type(ctx, ty);
                    put(&mut annots.methods, &name, ty);
                }
                Annotation::ConstType { .. }
                | Annotation::InstanceType(_)
                | Annotation::ModuleType(_)
                | Annotation::Dynamic(_) => {}
            }
        }
        Ok(annots)
    }

    /// `Factory#absolute_type`: every class, interface and alias name in
    /// `ty` resolved from the nesting, or made absolute as written.
    pub(crate) fn absolute_type(&mut self, ctx: &Context, ty: TypeId) -> TypeId {
        let context: Vec<steep_rbs::definition::Name> =
            ctx.nesting.iter().flatten().flatten().cloned().collect();
        self.absolute_type_in(ty, &context)
    }

    pub(crate) fn absolute_type_in(
        &mut self,
        ty: TypeId,
        context: &[steep_rbs::definition::Name],
    ) -> TypeId {
        let steep = &self.builder.factory.steep;
        let kind = steep.kind(ty);
        let k = &steep.k;
        let named = kind == k.name_instance
            || kind == k.singleton
            || kind == k.interface
            || kind == k.alias;
        let atom = steep.types.text(steep.atom(ty)).to_string();
        let kids = steep.kids(ty).to_vec();
        let union = kind == k.union;
        let intersection = kind == k.intersection;
        let mapped: Vec<TypeId> = kids
            .iter()
            .map(|&kid| self.absolute_type_in(kid, context))
            .collect();
        let atom = if named {
            match self
                .builder
                .factory
                .builder
                .env()
                .resolve_type_name(&atom, context)
            {
                Some(resolved) => resolved.to_string(),
                None if atom.starts_with("::") => atom,
                None => format!("::{atom}"),
            }
        } else {
            atom
        };
        let mapped = if named {
            self.builder.factory.default_args(&atom, mapped)
        } else {
            mapped
        };
        let steep = &mut self.builder.factory.steep;
        if union {
            return steep.union(&mapped);
        }
        if intersection {
            return steep.intersection(&mapped);
        }
        if !named && mapped == kids {
            return ty;
        }
        steep.intern(kind, &atom, &mapped)
    }
}

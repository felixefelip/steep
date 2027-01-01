//! The interfaces a signature types a value by. One that is only mixed in
//! says what a class answers; one that types a value says what may be called
//! on whatever is given for it.

use steep_types::collections::HashSet;
use steep_types::{TypeId, Types};

use crate::ast::{Applied, Decl, Member, Signature};

/// The name of each interface some type of `signatures` names.
pub(crate) fn typing_values(signatures: &[Signature], types: &Types) -> HashSet<String> {
    let mut found = Found {
        types,
        seen: HashSet::default(),
        interfaces: HashSet::default(),
    };
    for signature in signatures {
        for decl in &signature.decls {
            found.decl(decl);
        }
    }
    found.interfaces
}

struct Found<'t> {
    types: &'t Types,
    seen: HashSet<TypeId>,
    interfaces: HashSet<String>,
}

impl Found<'_> {
    fn ty(&mut self, ty: TypeId) {
        if !self.seen.insert(ty) {
            return;
        }
        let node = self.types.node(ty);
        if self.types.text(node.kind) == "Interface" {
            self.interfaces
                .insert(self.types.text(node.atom).to_string());
        }
        self.each(&node.kids);
    }

    fn each(&mut self, types: &[TypeId]) {
        for &ty in types {
            self.ty(ty);
        }
    }

    fn decl(&mut self, decl: &Decl) {
        match decl {
            Decl::Class {
                params,
                super_class,
                members,
                ..
            } => {
                self.each(params);
                if let Some(super_class) = super_class {
                    self.each(&super_class.args);
                }
                self.members(members);
            }
            Decl::Module {
                params,
                self_types,
                members,
                ..
            } => {
                self.each(params);
                for self_type in self_types {
                    self.self_type(self_type);
                }
                self.members(members);
            }
            Decl::Interface {
                params, members, ..
            } => {
                self.each(params);
                self.members(members);
            }
            Decl::TypeAlias { params, ty, .. } => {
                self.each(params);
                self.ty(*ty);
            }
            Decl::Constant { ty, .. } | Decl::Global { ty, .. } => self.ty(*ty),
            Decl::ClassAlias { .. } | Decl::ModuleAlias { .. } => {}
        }
    }

    /// `module Enumerable : _Each`: what the module's methods call on `self`.
    fn self_type(&mut self, self_type: &Applied) {
        self.interfaces.insert(self_type.name.render(self.types));
        self.each(&self_type.args);
    }

    fn members(&mut self, members: &[Member]) {
        for member in members {
            match member {
                Member::Decl(decl) => self.decl(decl),
                Member::Def { overloads, .. } => self.each(overloads),
                Member::Include(mixin) | Member::Extend(mixin) | Member::Prepend(mixin) => {
                    self.each(&mixin.args);
                }
                Member::Attr { ty, .. }
                | Member::InstanceVariable { ty, .. }
                | Member::ClassInstanceVariable { ty, .. }
                | Member::ClassVariable { ty, .. } => self.ty(*ty),
                Member::Alias { .. } | Member::Public | Member::Private => {}
            }
        }
    }
}

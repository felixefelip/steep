//! The canonical text of a signature (`rust/scripts/canon.rb`), rendered from
//! the values `ast` reads.

use std::fmt::Write;

use steep_types::{TypeId, Types};

use crate::ast::{Applied, Decl, Ivar, Member, Signature, UseClause};

pub fn signature(signature: &Signature, types: &Types) -> String {
    let mut out = String::new();
    if let Some(value) = signature.resolve_type_names {
        let _ = writeln!(out, "resolve_type_names {value}");
    }
    for clauses in &signature.uses {
        let rendered: Vec<String> = clauses
            .iter()
            .map(|clause| match clause {
                UseClause::Single {
                    name,
                    new_name: Some(new_name),
                } => format!("{} as {}", name.render(types), types.text(*new_name)),
                UseClause::Single {
                    name,
                    new_name: None,
                } => name.render(types),
                UseClause::Wildcard { namespace } => format!("{}*", namespace.render(types)),
            })
            .collect();
        let _ = writeln!(out, "use {}", rendered.join(", "));
    }
    for decl in &signature.decls {
        declaration(decl, types, &mut out, "");
    }
    out
}

fn ty(id: TypeId, types: &Types) -> String {
    let mut out = String::new();
    types.canonical(id, &mut out);
    out
}

fn list(ids: &[TypeId], types: &Types) -> String {
    format!(
        "[{}]",
        ids.iter()
            .map(|&id| ty(id, types))
            .collect::<Vec<_>>()
            .join(" ")
    )
}

fn applied(applied: &Applied, types: &Types) -> String {
    format!(
        "{}{}",
        applied.name.render(types),
        list(&applied.args, types)
    )
}

fn declaration(decl: &Decl, types: &Types, out: &mut String, indent: &str) {
    match decl {
        Decl::Class {
            name,
            params,
            super_class,
            members,
            ..
        } => {
            let super_class = super_class
                .as_ref()
                .map_or_else(|| "-".to_string(), |s| applied(s, types));
            let _ = writeln!(
                out,
                "{indent}class {} {} < {super_class}",
                name.render(types),
                list(params, types)
            );
            body(members, types, out, indent);
        }
        Decl::Module {
            name,
            params,
            self_types,
            members,
            ..
        } => {
            let self_types: Vec<String> = self_types.iter().map(|s| applied(s, types)).collect();
            let _ = writeln!(
                out,
                "{indent}module {} {} self {}",
                name.render(types),
                list(params, types),
                self_types.join(" ")
            );
            body(members, types, out, indent);
        }
        Decl::Interface {
            name,
            params,
            members,
            ..
        } => {
            let _ = writeln!(
                out,
                "{indent}interface {} {}",
                name.render(types),
                list(params, types)
            );
            body(members, types, out, indent);
        }
        Decl::TypeAlias {
            name,
            params,
            ty: alias,
            ..
        } => {
            let _ = writeln!(
                out,
                "{indent}type {} {} = {}",
                name.render(types),
                list(params, types),
                ty(*alias, types)
            );
        }
        Decl::Constant {
            name, ty: constant, ..
        } => {
            let _ = writeln!(
                out,
                "{indent}const {} {}",
                name.render(types),
                ty(*constant, types)
            );
        }
        Decl::Global {
            name, ty: global, ..
        } => {
            let _ = writeln!(
                out,
                "{indent}global {} {}",
                types.text(*name),
                ty(*global, types)
            );
        }
        Decl::ClassAlias {
            new_name, old_name, ..
        } => {
            let _ = writeln!(
                out,
                "{indent}class_alias {} {}",
                new_name.render(types),
                old_name.render(types)
            );
        }
        Decl::ModuleAlias {
            new_name, old_name, ..
        } => {
            let _ = writeln!(
                out,
                "{indent}module_alias {} {}",
                new_name.render(types),
                old_name.render(types)
            );
        }
    }
}

fn body(members: &[Member], types: &Types, out: &mut String, indent: &str) {
    let inner = format!("{indent}  ");
    for m in members {
        member(m, types, out, &inner);
    }
    let _ = writeln!(out, "{indent}end");
}

fn member(member: &Member, types: &Types, out: &mut String, indent: &str) {
    match member {
        Member::Decl(decl) => declaration(decl, types, out, indent),
        Member::Def {
            kind,
            name,
            visibility,
            overloading,
            overloads,
            ..
        } => {
            let _ = writeln!(
                out,
                "{indent}def {} {} {} {}",
                kind.as_str(),
                types.text(*name),
                visibility.as_str(),
                if *overloading { 1 } else { 0 }
            );
            for &overload in overloads {
                let _ = writeln!(out, "{indent}  | {}", ty(overload, types));
            }
        }
        Member::Attr {
            which,
            singleton,
            name,
            ivar,
            visibility,
            ty: attr,
            ..
        } => {
            let ivar = match ivar {
                Ivar::Default => "-",
                Ivar::None => "~",
                Ivar::Named(name) => name,
            };
            let kind = if *singleton { "singleton" } else { "instance" };
            let _ = writeln!(
                out,
                "{indent}{} {kind} {} {ivar} {} {}",
                which.as_str(),
                types.text(*name),
                visibility.as_str(),
                ty(*attr, types)
            );
        }
        Member::Alias {
            singleton,
            new_name,
            old_name,
            ..
        } => {
            let kind = if *singleton { "singleton" } else { "instance" };
            let _ = writeln!(
                out,
                "{indent}alias {kind} {} {}",
                types.text(*new_name),
                types.text(*old_name)
            );
        }
        Member::Include(m) => {
            let _ = writeln!(out, "{indent}include {}", applied(m, types));
        }
        Member::Extend(m) => {
            let _ = writeln!(out, "{indent}extend {}", applied(m, types));
        }
        Member::Prepend(m) => {
            let _ = writeln!(out, "{indent}prepend {}", applied(m, types));
        }
        Member::InstanceVariable { name, ty: var } => {
            let _ = writeln!(
                out,
                "{indent}ivar {} {}",
                types.text(*name),
                ty(*var, types)
            );
        }
        Member::ClassInstanceVariable { name, ty: var } => {
            let _ = writeln!(
                out,
                "{indent}civar {} {}",
                types.text(*name),
                ty(*var, types)
            );
        }
        Member::ClassVariable { name, ty: var } => {
            let _ = writeln!(
                out,
                "{indent}cvar {} {}",
                types.text(*name),
                ty(*var, types)
            );
        }
        Member::Public => {
            let _ = writeln!(out, "{indent}public");
        }
        Member::Private => {
            let _ = writeln!(out, "{indent}private");
        }
    }
}

//! The tree `Parser::Ruby33` builds with the default builder, as the fork's
//! project indexes parse a source (`LiteralMethodRegistry`,
//! `ConstructorBindingRegistry`): Steep's tree without the builder flags
//! Steep turns on (`emit_lambda`, `emit_procarg0`, `emit_kwargs`,
//! `emit_forward_arg`), and with Ruby 3.3's reading of `it`.

use crate::builder::Map;
use crate::tree::{Child, Tree};

fn node(kind: &'static str, children: Vec<Child>, from: &Tree) -> Tree {
    Tree {
        kind,
        children,
        loc: from.loc.clone(),
    }
}

/// `tree` as the default builder writes it.
pub fn legacy(tree: &Tree) -> Tree {
    convert(tree, false)
}

/// `implicit_it`: inside an `itblock`'s body, where `it` names the block's
/// parameter, which Ruby 3.3 reads as a call.
fn convert(tree: &Tree, implicit_it: bool) -> Tree {
    match tree.kind {
        "lambda" => {
            // `call_lambda`: a send whose selector is the `->` itself.
            let arrow = tree.loc.as_ref().and_then(|map| map.expression);
            Tree {
                kind: "send",
                children: vec![Child::Nil, Child::Sym(b"lambda".to_vec())],
                loc: Some(Map::new(
                    "Send",
                    arrow,
                    &[
                        ("dot", None),
                        ("selector", arrow),
                        ("begin", None),
                        ("end", None),
                    ],
                )),
            }
        }
        "kwargs" => node("hash", children(tree, implicit_it), tree),
        "procarg0" => match tree.children.as_slice() {
            [Child::Sym(name)] => node("arg", vec![Child::Sym(name.clone())], tree),
            _ => node("mlhs", children(tree, implicit_it), tree),
        },
        "args" if matches!(tree.children.as_slice(), [Child::Node(only)] if only.kind == "forward_arg") => {
            node("forward_args", Vec::new(), tree)
        }
        "itblock" => {
            let send = match tree.children.first() {
                Some(Child::Node(send)) => Child::Node(convert(send, implicit_it)),
                other => other.cloned().unwrap_or(Child::Nil),
            };
            let body = match tree.children.get(2) {
                Some(Child::Node(body)) => Child::Node(convert(body, true)),
                other => other.cloned().unwrap_or(Child::Nil),
            };
            node(
                "block",
                vec![send, Child::Node(node("args", Vec::new(), tree)), body],
                tree,
            )
        }
        "lvar"
            if implicit_it
                && matches!(tree.children.as_slice(), [Child::Sym(name)] if name == b"it") =>
        {
            node("send", vec![Child::Nil, Child::Sym(b"it".to_vec())], tree)
        }
        _ => node(tree.kind, children(tree, implicit_it), tree),
    }
}

fn children(tree: &Tree, implicit_it: bool) -> Vec<Child> {
    tree.children
        .iter()
        .map(|child| match child {
            Child::Node(child) => Child::Node(convert(child, implicit_it)),
            other => other.clone(),
        })
        .collect()
}

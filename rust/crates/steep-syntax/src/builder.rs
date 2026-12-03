//! `Parser::Builders::Default` as `Steep::Source::Builder` configures it
//! (`emit_lambda`, `emit_procarg0`, `emit_kwargs`, `emit_forward_arg` on;
//! `emit_index`, `emit_encoding` off; `__FILE__` and `__LINE__` as literals),
//! with the source map each node carries. Tokens and ranges are in byte
//! offsets; `Tree::render` turns them into the character offsets the gem uses.

use crate::tree::{Child, Tree};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Range {
    pub begin: u32,
    pub end: u32,
}

impl Range {
    pub fn new(begin: u32, end: u32) -> Range {
        Range { begin, end }
    }

    /// `Range#join`.
    pub fn join(self, other: Range) -> Range {
        Range::new(self.begin.min(other.begin), self.end.max(other.end))
    }

    /// `Range#begin`: the empty range where this one starts.
    pub fn start(self) -> Range {
        Range::new(self.begin, self.begin)
    }
}

/// A `[value, range]` token. `loc(token)` is its range when it has a value.
#[derive(Clone, PartialEq, Debug)]
pub struct Token {
    pub value: Vec<u8>,
    pub range: Range,
}

pub type Tok = Option<Token>;

pub fn loc(token: &Tok) -> Option<Range> {
    token.as_ref().map(|t| t.range)
}

fn value(token: &Tok) -> Vec<u8> {
    token.as_ref().map(|t| t.value.clone()).unwrap_or_default()
}

/// A `Parser::Source::Map`: its class below `Parser::Source::Map` (empty for
/// the base class), its expression and its other components, by name.
#[derive(Clone, PartialEq, Debug)]
pub struct Map {
    pub class: &'static str,
    pub expression: Option<Range>,
    pub parts: Vec<(&'static str, Option<Range>)>,
}

impl Map {
    pub fn new(
        class: &'static str,
        expression: Option<Range>,
        parts: &[(&'static str, Option<Range>)],
    ) -> Map {
        Map {
            class,
            expression,
            parts: parts.to_vec(),
        }
    }

    pub fn get(&self, name: &str) -> Option<Range> {
        self.parts
            .iter()
            .find(|(n, _)| *n == name)
            .and_then(|(_, r)| *r)
    }

    fn set(&mut self, name: &'static str, range: Option<Range>) {
        match self.parts.iter_mut().find(|(n, _)| *n == name) {
            Some(slot) => slot.1 = range,
            None => self.parts.push((name, range)),
        }
    }

    /// `#with_operator`.
    pub fn with_operator(mut self, operator: Option<Range>) -> Map {
        self.set("operator", operator);
        self
    }

    /// `#with_expression`.
    pub fn with_expression(mut self, expression: Option<Range>) -> Map {
        self.expression = expression;
        self
    }
}

fn expression(tree: &Tree) -> Option<Range> {
    tree.loc.as_ref().and_then(|m| m.expression)
}

fn join(a: Option<Range>, b: Option<Range>) -> Option<Range> {
    match (a, b) {
        (Some(a), Some(b)) => Some(a.join(b)),
        _ => None,
    }
}

fn join_exprs(left: &Tree, right: &Tree) -> Option<Range> {
    join(expression(left), expression(right))
}

fn kid(tree: Tree) -> Child {
    Child::Node(tree)
}

fn opt(tree: Option<Tree>) -> Child {
    tree.map_or(Child::Nil, Child::Node)
}

fn sym(name: &[u8]) -> Child {
    Child::Sym(name.to_vec())
}

fn n(kind: &'static str, children: Vec<Child>, map: Option<Map>) -> Tree {
    Tree {
        kind,
        children,
        loc: map,
    }
}

// ------------------------------------------------------------- maps ----

fn token_map(token: &Tok) -> Option<Map> {
    Some(Map::new("", loc(token), &[]))
}

fn expr_map(range: Option<Range>) -> Option<Map> {
    Some(Map::new("", range, &[]))
}

fn collection(begin: Option<Range>, end: Option<Range>, expression: Option<Range>) -> Option<Map> {
    Some(Map::new(
        "Collection",
        expression,
        &[("begin", begin), ("end", end)],
    ))
}

fn unquoted_map(token: &Tok) -> Option<Map> {
    collection(None, None, loc(token))
}

fn prefix_string_map(token: &Tok) -> Option<Map> {
    let range = loc(token);
    collection(range.map(|r| Range::new(r.begin, r.begin + 1)), None, range)
}

/// `collection_map` over nodes, `None` among them counting as nothing.
fn collection_map(begin: &Tok, parts: &[&Tree], end: &Tok) -> Option<Map> {
    let expression = if begin.is_none() || end.is_none() {
        if let (Some(first), Some(last)) = (parts.first(), parts.last()) {
            join_exprs(first, last)
        } else if begin.is_some() {
            loc(begin)
        } else if end.is_some() {
            loc(end)
        } else {
            None
        }
    } else {
        join(loc(begin), loc(end))
    };
    collection(loc(begin), loc(end), expression)
}

fn string_map(begin: &Tok, parts: &[&Tree], end: &Tok) -> Option<Map> {
    if begin.as_ref().is_some_and(|t| t.value.starts_with(b"<<")) {
        let body = match (parts.first(), parts.last()) {
            (Some(first), Some(last)) => join_exprs(first, last),
            _ => loc(end).map(Range::start),
        };
        return Some(Map::new(
            "Heredoc",
            loc(begin),
            &[("heredoc_body", body), ("heredoc_end", loc(end))],
        ));
    }
    collection_map(begin, parts, end)
}

fn operator_map(operator: Option<Range>, expression: Option<Range>) -> Option<Map> {
    Some(Map::new("Operator", expression, &[("operator", operator)]))
}

fn binary_op_map(left: &Tree, op: &Tok, right: &Tree) -> Option<Map> {
    operator_map(loc(op), join_exprs(left, right))
}

fn unary_op_map(op: &Tok, arg: Option<&Tree>) -> Option<Map> {
    let expression = match arg {
        None => loc(op),
        Some(arg) => join(loc(op), expression(arg)),
    };
    operator_map(loc(op), expression)
}

fn variable(name: Option<Range>, expression: Option<Range>) -> Option<Map> {
    Some(Map::new("Variable", expression, &[("name", name)]))
}

fn variable_map(name: &Tok) -> Option<Map> {
    variable(loc(name), loc(name))
}

fn arg_prefix_map(op: &Tok, name: &Tok) -> Option<Map> {
    let expression = if name.is_none() {
        loc(op)
    } else {
        join(loc(op), loc(name))
    };
    variable(loc(name), expression)
}

fn kwarg_map(name: &Tok, value: Option<&Tree>) -> Option<Map> {
    let label = loc(name);
    let name_range = label.map(|r| Range::new(r.begin, r.end - 1));
    let expression = match value {
        Some(v) => join(label, expression(v)),
        None => label,
    };
    variable(name_range, expression)
}

fn constant_map(scope: Option<&Tree>, colon2: &Tok, name: &Tok) -> Option<Map> {
    let expression = match scope {
        None => loc(name),
        Some(scope) => join(expression(scope), loc(name)),
    };
    Some(Map::new(
        "Constant",
        expression,
        &[("double_colon", loc(colon2)), ("name", loc(name))],
    ))
}

fn send(
    dot: Option<Range>,
    selector: Option<Range>,
    begin: Option<Range>,
    end: Option<Range>,
    expression: Option<Range>,
) -> Option<Map> {
    Some(Map::new(
        "Send",
        expression,
        &[
            ("dot", dot),
            ("selector", selector),
            ("begin", begin),
            ("end", end),
        ],
    ))
}

fn send_map(
    receiver: Option<&Tree>,
    dot: &Tok,
    selector: &Tok,
    begin: &Tok,
    args: &[Tree],
    end: &Tok,
) -> Option<Map> {
    let begin_l = match receiver {
        Some(r) => expression(r),
        None => loc(selector),
    };
    let end_l = if end.is_some() {
        loc(end)
    } else if let Some(last) = args.last() {
        expression(last)
    } else {
        loc(selector)
    };
    send(
        loc(dot),
        loc(selector),
        loc(begin),
        loc(end),
        join(begin_l, end_l),
    )
}

fn keyword(
    keyword: Option<Range>,
    begin: Option<Range>,
    end: Option<Range>,
    expression: Option<Range>,
) -> Option<Map> {
    Some(Map::new(
        "Keyword",
        expression,
        &[("keyword", keyword), ("begin", begin), ("end", end)],
    ))
}

/// `keyword_map`, with `args` as Ruby holds them: `None` for a `nil` element.
fn keyword_map(keyword_t: &Tok, begin: &Tok, args: &[Option<&Tree>], end: &Tok) -> Option<Map> {
    let end_l = if end.is_some() {
        loc(end)
    } else if let Some(Some(last)) = args.last() {
        expression(last)
    } else if args.len() > 1 {
        args[args.len() - 2].and_then(expression)
    } else {
        loc(keyword_t)
    };
    keyword(
        loc(keyword_t),
        loc(begin),
        loc(end),
        join(loc(keyword_t), end_l),
    )
}

fn keyword_mod_map(pre: &Tree, keyword_t: &Tok, post: &Tree) -> Option<Map> {
    keyword(loc(keyword_t), None, None, join_exprs(pre, post))
}

fn condition(
    keyword: Option<Range>,
    begin: Option<Range>,
    else_l: Option<Range>,
    end: Option<Range>,
    expression: Option<Range>,
) -> Option<Map> {
    Some(Map::new(
        "Condition",
        expression,
        &[
            ("keyword", keyword),
            ("begin", begin),
            ("else", else_l),
            ("end", end),
        ],
    ))
}

fn condition_map(
    keyword_t: &Tok,
    cond: Option<&Tree>,
    begin: &Tok,
    body: Option<&Tree>,
    else_t: &Tok,
    else_e: Option<&Tree>,
    end: &Tok,
) -> Option<Map> {
    let end_l = if end.is_some() {
        loc(end)
    } else if let Some(e) = else_e.and_then(expression) {
        Some(e)
    } else if loc(else_t).is_some() {
        loc(else_t)
    } else if let Some(b) = body.and_then(expression) {
        Some(b)
    } else if loc(begin).is_some() {
        loc(begin)
    } else {
        cond.and_then(expression)
    };
    condition(
        loc(keyword_t),
        loc(begin),
        loc(else_t),
        loc(end),
        join(loc(keyword_t), end_l),
    )
}

fn eh_keyword_map(
    body: Option<&Tree>,
    keyword_t: &Tok,
    body_es: &[Option<&Tree>],
    else_t: &Tok,
    else_e: Option<&Tree>,
) -> Option<Map> {
    let begin_l = match body {
        None => match keyword_t {
            None => body_es.first().copied().flatten().and_then(expression),
            Some(_) => loc(keyword_t),
        },
        Some(b) => expression(b),
    };
    let end_l = if else_t.is_some() {
        match else_e {
            None => loc(else_t),
            Some(e) => expression(e),
        }
    } else if let Some(Some(last)) = body_es.last() {
        expression(last)
    } else {
        loc(keyword_t)
    };
    condition(
        loc(keyword_t),
        None,
        loc(else_t),
        None,
        join(begin_l, end_l),
    )
}

fn definition(
    keyword: Option<Range>,
    operator: Option<Range>,
    name: Option<Range>,
    end: Option<Range>,
) -> Option<Map> {
    Some(Map::new(
        "Definition",
        join(keyword, end),
        &[
            ("keyword", keyword),
            ("operator", operator),
            ("name", name),
            ("end", end),
        ],
    ))
}

fn method_definition(
    keyword: Option<Range>,
    operator: Option<Range>,
    name: Option<Range>,
    end: Option<Range>,
    assignment: Option<Range>,
    body: Option<Range>,
) -> Option<Map> {
    Some(Map::new(
        "MethodDefinition",
        join(keyword, end.or(body)),
        &[
            ("keyword", keyword),
            ("operator", operator),
            ("name", name),
            ("end", end),
            ("assignment", assignment),
        ],
    ))
}

// ---------------------------------------------------------- builder ----

#[derive(Clone, Copy)]
pub struct Builder<'a> {
    pub path: &'a str,
    pub source: &'a [u8],
}

impl<'a> Builder<'a> {
    pub fn nil(&self, t: &Tok) -> Tree {
        n("nil", Vec::new(), token_map(t))
    }

    pub fn true_(&self, t: &Tok) -> Tree {
        n("true", Vec::new(), token_map(t))
    }

    pub fn false_(&self, t: &Tok) -> Tree {
        n("false", Vec::new(), token_map(t))
    }

    pub fn self_(&self, t: &Tok) -> Tree {
        n("self", Vec::new(), token_map(t))
    }

    pub fn numeric(&self, kind: &'static str, value: Child, t: &Tok) -> Tree {
        n(kind, vec![value], operator_map(None, loc(t)))
    }

    /// `unary_num`: the sign arrives as a Symbol and is never applied.
    pub fn unary_num(&self, sign: &Tok, numeric: Tree) -> Tree {
        let operator = loc(sign);
        let expression = join(operator, expression(&numeric));
        n(
            numeric.kind,
            numeric.children,
            operator_map(operator, expression),
        )
    }

    pub fn file(&self, t: &Tok) -> Tree {
        n(
            "str",
            vec![Child::Str(self.path.as_bytes().to_vec())],
            token_map(t),
        )
    }

    pub fn line(&self, t: &Tok) -> Tree {
        let offset = loc(t).map_or(0, |r| r.begin as usize);
        let line = 1 + self.source[..offset]
            .iter()
            .filter(|&&b| b == b'\n')
            .count();
        n("int", vec![Child::Int(line.to_string())], token_map(t))
    }

    pub fn encoding(&self, t: &Tok) -> Tree {
        let inner = n("const", vec![Child::Nil, sym(b"Encoding")], None);
        n("const", vec![kid(inner), sym(b"UTF_8")], token_map(t))
    }

    pub fn string_internal(&self, t: &Tok) -> Tree {
        n("str", vec![Child::Str(value(t))], unquoted_map(t))
    }

    pub fn string_compose(&self, begin: &Tok, parts: Vec<Tree>, end: &Tok) -> Tree {
        if parts.len() == 1 && matches!(parts[0].kind, "str" | "dstr") {
            if begin.is_none() && end.is_none() {
                return parts.into_iter().next().expect("part");
            }
            let map = string_map(begin, &[&parts[0]], end);
            let first = parts.into_iter().next().expect("part");
            return n("str", first.children, map);
        }
        let refs: Vec<&Tree> = parts.iter().collect();
        let map = string_map(begin, &refs, end);
        n("dstr", parts.into_iter().map(kid).collect(), map)
    }

    pub fn character(&self, t: &Tok) -> Tree {
        n("str", vec![Child::Str(value(t))], prefix_string_map(t))
    }

    pub fn symbol(&self, t: &Tok) -> Tree {
        n("sym", vec![Child::Sym(value(t))], prefix_string_map(t))
    }

    pub fn symbol_internal(&self, t: &Tok) -> Tree {
        n("sym", vec![Child::Sym(value(t))], unquoted_map(t))
    }

    pub fn symbol_compose(&self, begin: &Tok, parts: Vec<Tree>, end: &Tok) -> Tree {
        if parts.len() == 1 && matches!(parts[0].kind, "str" | "dstr") {
            let first = &parts[0];
            let name = match first.children.first() {
                Some(Child::Str(text)) => text.clone(),
                _ => Vec::new(),
            };
            let expression = if begin.is_none() || end.is_none() {
                expression(first)
            } else {
                join(loc(begin), loc(end))
            };
            return n(
                "sym",
                vec![Child::Sym(name)],
                collection(loc(begin), loc(end), expression),
            );
        }
        let refs: Vec<&Tree> = parts.iter().collect();
        let map = collection_map(begin, &refs, end);
        n("dsym", parts.into_iter().map(kid).collect(), map)
    }

    pub fn xstring_compose(&self, begin: &Tok, parts: Vec<Tree>, end: &Tok) -> Tree {
        let refs: Vec<&Tree> = parts.iter().collect();
        let map = string_map(begin, &refs, end);
        n("xstr", parts.into_iter().map(kid).collect(), map)
    }

    pub fn regexp_options(&self, t: &Tok) -> Tree {
        let mut flags = value(t);
        flags.sort();
        flags.dedup();
        n(
            "regopt",
            flags.iter().map(|&f| Child::Sym(vec![f])).collect(),
            token_map(t),
        )
    }

    pub fn regexp_compose(&self, begin: &Tok, parts: Vec<Tree>, end: &Tok, options: Tree) -> Tree {
        let map = collection(loc(begin), loc(end), join(loc(begin), expression(&options)));
        let mut children: Vec<Child> = parts.into_iter().map(kid).collect();
        children.push(kid(options));
        n("regexp", children, map)
    }

    pub fn array(&self, begin: &Tok, elements: Vec<Tree>, end: &Tok) -> Tree {
        let refs: Vec<&Tree> = elements.iter().collect();
        let map = collection_map(begin, &refs, end);
        n("array", elements.into_iter().map(kid).collect(), map)
    }

    pub fn splat(&self, star: &Tok, arg: Option<Tree>) -> Tree {
        let map = unary_op_map(star, arg.as_ref());
        n("splat", arg.into_iter().map(kid).collect(), map)
    }

    pub fn pair(&self, key: Tree, assoc: &Tok, value: Tree) -> Tree {
        let map = binary_op_map(&key, assoc, &value);
        n("pair", vec![kid(key), kid(value)], map)
    }

    pub fn pair_keyword(&self, key_t: &Tok, value_e: Tree) -> Tree {
        let key_range = loc(key_t).expect("key");
        let key_l = Range::new(key_range.begin, key_range.end - 1);
        let colon_l = Range::new(key_range.end - 1, key_range.end);
        let key = n(
            "sym",
            vec![Child::Sym(value(key_t))],
            collection(None, None, Some(key_l)),
        );
        let map = operator_map(Some(colon_l), join(Some(key_range), expression(&value_e)));
        n("pair", vec![kid(key), kid(value_e)], map)
    }

    pub fn pair_quoted(&self, begin: &Tok, parts: Vec<Tree>, end: &Tok, value_e: Tree) -> Tree {
        let end_l = loc(end).expect("end");
        let quote_l = Range::new(end_l.end - 2, end_l.end - 1);
        let colon_l = Range::new(end_l.end - 1, end_l.end);
        let quote = Some(Token {
            value: value(end),
            range: quote_l,
        });
        let key = self.symbol_compose(begin, parts, &quote);
        let map = operator_map(Some(colon_l), join(loc(begin), expression(&value_e)));
        n("pair", vec![kid(key), kid(value_e)], map)
    }

    pub fn kwsplat(&self, dstar: &Tok, arg: Tree) -> Tree {
        let map = unary_op_map(dstar, Some(&arg));
        n("kwsplat", vec![kid(arg)], map)
    }

    pub fn associate(&self, begin: &Tok, pairs: Vec<Tree>, end: &Tok) -> Tree {
        let refs: Vec<&Tree> = pairs.iter().collect();
        let map = collection_map(begin, &refs, end);
        n("hash", pairs.into_iter().map(kid).collect(), map)
    }

    pub fn range(
        &self,
        kind: &'static str,
        lhs: Option<Tree>,
        op: &Tok,
        rhs: Option<Tree>,
    ) -> Tree {
        let expression = match (&lhs, &rhs) {
            (Some(l), Some(r)) => join_exprs(l, r),
            (Some(l), None) => join(expression(l), loc(op)),
            (None, Some(r)) => join(loc(op), expression(r)),
            (None, None) => None,
        };
        n(
            kind,
            vec![opt(lhs), opt(rhs)],
            operator_map(loc(op), expression),
        )
    }

    pub fn variable(&self, kind: &'static str, t: &Tok) -> Tree {
        n(kind, vec![Child::Sym(value(t))], variable_map(t))
    }

    pub fn ref_(&self, kind: &'static str, value_child: Child, t: &Tok) -> Tree {
        n(kind, vec![value_child], token_map(t))
    }

    pub fn const_(&self, name: &Tok) -> Tree {
        n(
            "const",
            vec![Child::Nil, Child::Sym(value(name))],
            constant_map(None, &None, name),
        )
    }

    pub fn const_global(&self, colon3: &Tok, name: &Tok) -> Tree {
        let cbase = n("cbase", Vec::new(), token_map(colon3));
        let map = constant_map(Some(&cbase), colon3, name);
        n("const", vec![kid(cbase), Child::Sym(value(name))], map)
    }

    pub fn const_fetch(&self, scope: Tree, colon2: &Tok, name: &Tok) -> Tree {
        let map = constant_map(Some(&scope), colon2, name);
        n("const", vec![kid(scope), Child::Sym(value(name))], map)
    }

    pub fn assignable(&self, tree: Tree) -> Tree {
        let kind = match tree.kind {
            "cvar" => "cvasgn",
            "ivar" => "ivasgn",
            "gvar" => "gvasgn",
            "const" => "casgn",
            "ident" => "lvasgn",
            other => other,
        };
        tree.retyped(kind)
    }

    pub fn assign(&self, mut lhs: Tree, eql: &Tok, rhs: Tree) -> Tree {
        let expression = join_exprs(&lhs, &rhs);
        lhs.loc = lhs
            .loc
            .map(|m| m.with_operator(loc(eql)).with_expression(expression));
        lhs.children.push(kid(rhs));
        lhs
    }

    pub fn op_assign(&self, lhs: Tree, op: &Tok, rhs: Tree) -> Tree {
        let map = lhs.loc.clone().map(|m| {
            m.with_operator(loc(op))
                .with_expression(join_exprs(&lhs, &rhs))
        });
        let lhs = if lhs.kind == "index" {
            lhs.retyped("indexasgn")
        } else {
            lhs
        };
        match value(op).as_slice() {
            b"&&" => n("and_asgn", vec![kid(lhs), kid(rhs)], map),
            b"||" => n("or_asgn", vec![kid(lhs), kid(rhs)], map),
            operator => n("op_asgn", vec![kid(lhs), sym(operator), kid(rhs)], map),
        }
    }

    pub fn multi_lhs(&self, begin: &Tok, items: Vec<Tree>, end: &Tok) -> Tree {
        let refs: Vec<&Tree> = items.iter().collect();
        let map = collection_map(begin, &refs, end);
        n("mlhs", items.into_iter().map(kid).collect(), map)
    }

    pub fn multi_assign(&self, lhs: Tree, eql: &Tok, rhs: Tree) -> Tree {
        let map = binary_op_map(&lhs, eql, &rhs);
        n("masgn", vec![kid(lhs), kid(rhs)], map)
    }

    pub fn def_class(
        &self,
        class_t: &Tok,
        name: Tree,
        lt: &Tok,
        superclass: Option<Tree>,
        body: Option<Tree>,
        end: &Tok,
    ) -> Tree {
        let map = definition(loc(class_t), loc(lt), expression(&name), loc(end));
        n("class", vec![kid(name), opt(superclass), opt(body)], map)
    }

    pub fn def_sclass(
        &self,
        class_t: &Tok,
        lshft: &Tok,
        expr: Tree,
        body: Option<Tree>,
        end: &Tok,
    ) -> Tree {
        let map = definition(loc(class_t), loc(lshft), None, loc(end));
        n("sclass", vec![kid(expr), opt(body)], map)
    }

    pub fn def_module(&self, module_t: &Tok, name: Tree, body: Option<Tree>, end: &Tok) -> Tree {
        let map = definition(loc(module_t), None, expression(&name), loc(end));
        n("module", vec![kid(name), opt(body)], map)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn def(
        &self,
        def_t: &Tok,
        definee: Option<Tree>,
        dot: &Tok,
        name_t: &Tok,
        args: Tree,
        assignment: &Tok,
        body: Option<Tree>,
        end: &Tok,
    ) -> Tree {
        let map = if assignment.is_some() {
            method_definition(
                loc(def_t),
                loc(dot),
                loc(name_t),
                None,
                loc(assignment),
                body.as_ref().and_then(expression),
            )
        } else {
            method_definition(loc(def_t), loc(dot), loc(name_t), loc(end), None, None)
        };
        let name = Child::Sym(value(name_t));
        match definee {
            Some(definee) => n("defs", vec![kid(definee), name, kid(args), opt(body)], map),
            None => n("def", vec![name, kid(args), opt(body)], map),
        }
    }

    pub fn undef_method(&self, undef_t: &Tok, names: Vec<Tree>) -> Tree {
        let refs: Vec<Option<&Tree>> = names.iter().map(Some).collect();
        let map = keyword_map(undef_t, &None, &refs, &None);
        n("undef", names.into_iter().map(kid).collect(), map)
    }

    pub fn alias(&self, alias_t: &Tok, to: Tree, from: Tree) -> Tree {
        let map = keyword_map(alias_t, &None, &[Some(&to), Some(&from)], &None);
        n("alias", vec![kid(to), kid(from)], map)
    }

    pub fn args(&self, begin: &Tok, args: Vec<Tree>, end: &Tok) -> Tree {
        let refs: Vec<&Tree> = args.iter().collect();
        let map = collection_map(begin, &refs, end);
        n("args", args.into_iter().map(kid).collect(), map)
    }

    pub fn numargs(&self, max: u8) -> Tree {
        n("numargs", vec![Child::Int(max.to_string())], None)
    }

    pub fn itarg(&self) -> Tree {
        n("itarg", vec![sym(b"it")], None)
    }

    pub fn token_node(&self, kind: &'static str, t: &Tok) -> Tree {
        n(kind, Vec::new(), token_map(t))
    }

    pub fn arg(&self, kind: &'static str, name: &Tok) -> Tree {
        n(kind, vec![Child::Sym(value(name))], variable_map(name))
    }

    pub fn optarg(&self, name: &Tok, eql: &Tok, value_e: Tree) -> Tree {
        let map = variable_map(name).map(|m| {
            m.with_operator(loc(eql))
                .with_expression(join(loc(name), expression(&value_e)))
        });
        n("optarg", vec![Child::Sym(value(name)), kid(value_e)], map)
    }

    /// `restarg`, `kwrestarg` and `blockarg`: a prefix and an optional name.
    pub fn prefixed_arg(&self, kind: &'static str, op: &Tok, name: &Tok, keep_nil: bool) -> Tree {
        let children = match name {
            Some(t) => vec![Child::Sym(t.value.clone())],
            None if keep_nil => vec![Child::Nil],
            None => Vec::new(),
        };
        n(kind, children, arg_prefix_map(op, name))
    }

    pub fn kwarg(&self, name: &Tok) -> Tree {
        n(
            "kwarg",
            vec![Child::Sym(value(name))],
            kwarg_map(name, None),
        )
    }

    pub fn kwoptarg(&self, name: &Tok, value_e: Tree) -> Tree {
        let map = kwarg_map(name, Some(&value_e));
        n("kwoptarg", vec![Child::Sym(value(name)), kid(value_e)], map)
    }

    pub fn kwnilarg(&self, dstar: &Tok, nil_t: &Tok) -> Tree {
        n("kwnilarg", Vec::new(), arg_prefix_map(dstar, nil_t))
    }

    pub fn procarg0(&self, arg: Tree) -> Tree {
        arg.retyped("procarg0")
    }

    fn rewrite_kwargs(args: &mut [Tree]) {
        let kwargs = |t: &Tree| {
            t.kind == "hash"
                && t.loc
                    .as_ref()
                    .is_some_and(|m| m.get("begin").is_none() && m.get("end").is_none())
        };
        let count = args.len();
        if count > 0 && kwargs(&args[count - 1]) {
            args[count - 1].kind = "kwargs";
        } else if count > 1 && args[count - 1].kind == "block_pass" && kwargs(&args[count - 2]) {
            args[count - 2].kind = "kwargs";
        }
    }

    pub fn call_method(
        &self,
        receiver: Option<Tree>,
        dot: &Tok,
        selector: &Tok,
        lparen: &Tok,
        mut args: Vec<Tree>,
        rparen: &Tok,
    ) -> Tree {
        let kind = if dot.as_ref().is_some_and(|t| t.value == b"&.") {
            "csend"
        } else {
            "send"
        };
        Self::rewrite_kwargs(&mut args);
        let map = send_map(receiver.as_ref(), dot, selector, lparen, &args, rparen);
        let name = match selector {
            Some(t) => t.value.clone(),
            None => b"call".to_vec(),
        };
        let mut children = vec![opt(receiver), Child::Sym(name)];
        children.extend(args.into_iter().map(kid));
        n(kind, children, map)
    }

    pub fn lambda(&self, t: &Tok) -> Tree {
        n("lambda", Vec::new(), expr_map(loc(t)))
    }

    /// `block`, with Prism's override for `it` blocks.
    pub fn block(
        &self,
        call: Tree,
        begin: &Tok,
        args: Tree,
        body: Option<Tree>,
        end: &Tok,
    ) -> Tree {
        let (kind, args) = match args.kind {
            "itarg" => ("itblock", sym(b"it")),
            "numargs" => (
                "numblock",
                args.children.into_iter().next().unwrap_or(Child::Nil),
            ),
            _ => ("block", kid(args)),
        };
        if matches!(
            call.kind,
            "send" | "csend" | "index" | "super" | "zsuper" | "lambda"
        ) {
            let map = collection(loc(begin), loc(end), join(expression(&call), loc(end)));
            return n(kind, vec![kid(call), args, opt(body)], map);
        }
        let outer_kind = call.kind;
        let outer_loc = call.loc.clone();
        let actual = match call.children.into_iter().next() {
            Some(Child::Node(t)) => t,
            _ => return n(kind, Vec::new(), None),
        };
        let map = collection(loc(begin), loc(end), join(expression(&actual), loc(end)));
        let block = n(kind, vec![kid(actual), args, opt(body)], map);
        let outer_expression = join(
            outer_loc.as_ref().and_then(|m| m.expression),
            expression(&block),
        );
        n(
            outer_kind,
            vec![kid(block)],
            outer_loc.map(|m| m.with_expression(outer_expression)),
        )
    }

    pub fn block_pass(&self, amper: &Tok, arg: Option<Tree>) -> Tree {
        let map = unary_op_map(amper, arg.as_ref());
        n("block_pass", vec![opt(arg)], map)
    }

    pub fn attr_asgn(&self, receiver: Option<Tree>, dot: &Tok, selector: &Tok) -> Tree {
        let kind = if dot.as_ref().is_some_and(|t| t.value == b"&.") {
            "csend"
        } else {
            "send"
        };
        let map = send_map(receiver.as_ref(), dot, selector, &None, &[], &None);
        let mut name = value(selector);
        name.push(b'=');
        n(kind, vec![opt(receiver), Child::Sym(name)], map)
    }

    pub fn index(
        &self,
        receiver: Tree,
        lbrack: &Tok,
        mut indexes: Vec<Tree>,
        rbrack: &Tok,
        assign: bool,
    ) -> Tree {
        Self::rewrite_kwargs(&mut indexes);
        let map = send(
            None,
            join(loc(lbrack), loc(rbrack)),
            None,
            None,
            join(expression(&receiver), loc(rbrack)),
        );
        let mut children = vec![kid(receiver), sym(if assign { b"[]=" } else { b"[]" })];
        children.extend(indexes.into_iter().map(kid));
        n("send", children, map)
    }

    pub fn match_op(&self, receiver: Tree, match_t: &Tok, arg: Tree) -> Tree {
        let map = send(None, loc(match_t), None, None, join_exprs(&receiver, &arg));
        n("match_with_lvasgn", vec![kid(receiver), kid(arg)], map)
    }

    pub fn not_op(&self, not_t: &Tok, begin: &Tok, receiver: Option<Tree>, end: &Tok) -> Tree {
        match receiver {
            None => {
                let nil_node = n("begin", Vec::new(), collection_map(begin, &[], end));
                let map = send(
                    None,
                    loc(not_t),
                    None,
                    None,
                    join(loc(not_t), expression(&nil_node)),
                );
                n("send", vec![kid(nil_node), sym(b"!")], map)
            }
            Some(receiver) => {
                let map = send_map(
                    None,
                    &None,
                    not_t,
                    begin,
                    std::slice::from_ref(&receiver),
                    end,
                );
                n(
                    "send",
                    vec![kid(self.check_condition(receiver)), sym(b"!")],
                    map,
                )
            }
        }
    }

    pub fn logical_op(&self, kind: &'static str, lhs: Tree, op: &Tok, rhs: Tree) -> Tree {
        let map = binary_op_map(&lhs, op, &rhs);
        n(kind, vec![kid(lhs), kid(rhs)], map)
    }

    pub fn check_condition(&self, cond: Tree) -> Tree {
        match cond.kind {
            "begin" if cond.children.len() == 1 => {
                let Tree {
                    kind,
                    children,
                    loc,
                } = cond;
                let inner = match children.into_iter().next() {
                    Some(Child::Node(t)) => Child::Node(self.check_condition(t)),
                    other => other.unwrap_or(Child::Nil),
                };
                n(kind, vec![inner], loc)
            }
            "and" | "or" | "irange" | "erange" => {
                let kind = match cond.kind {
                    "irange" => "iflipflop",
                    "erange" => "eflipflop",
                    k => k,
                };
                let Tree { children, loc, .. } = cond;
                let children = children
                    .into_iter()
                    .map(|c| match c {
                        Child::Node(t) => Child::Node(self.check_condition(t)),
                        other => other,
                    })
                    .collect();
                n(kind, children, loc)
            }
            "regexp" => {
                let map = expr_map(expression(&cond));
                n("match_current_line", vec![kid(cond)], map)
            }
            _ => cond,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn condition(
        &self,
        cond_t: &Tok,
        cond: Tree,
        then_t: &Tok,
        if_true: Option<Tree>,
        else_t: &Tok,
        if_false: Option<Tree>,
        end: &Tok,
    ) -> Tree {
        let map = condition_map(
            cond_t,
            Some(&cond),
            then_t,
            if_true.as_ref(),
            else_t,
            if_false.as_ref(),
            end,
        );
        n(
            "if",
            vec![kid(self.check_condition(cond)), opt(if_true), opt(if_false)],
            map,
        )
    }

    pub fn condition_mod(
        &self,
        if_true: Option<Tree>,
        if_false: Option<Tree>,
        cond_t: &Tok,
        cond: Tree,
    ) -> Tree {
        let pre = if_true
            .as_ref()
            .or(if_false.as_ref())
            .expect("modifier body");
        let map = keyword_mod_map(pre, cond_t, &cond);
        n(
            "if",
            vec![kid(self.check_condition(cond)), opt(if_true), opt(if_false)],
            map,
        )
    }

    pub fn ternary(
        &self,
        cond: Tree,
        question: &Tok,
        if_true: Option<Tree>,
        colon: &Tok,
        if_false: Option<Tree>,
    ) -> Tree {
        let end = if_false.as_ref().and_then(expression);
        let map = Some(Map::new(
            "Ternary",
            join(expression(&cond), end),
            &[("question", loc(question)), ("colon", loc(colon))],
        ));
        n(
            "if",
            vec![kid(self.check_condition(cond)), opt(if_true), opt(if_false)],
            map,
        )
    }

    pub fn when(
        &self,
        when_t: &Tok,
        patterns: Vec<Tree>,
        then_t: &Tok,
        body: Option<Tree>,
    ) -> Tree {
        let mut refs: Vec<Option<&Tree>> = patterns.iter().map(Some).collect();
        refs.push(body.as_ref());
        let map = keyword_map(when_t, then_t, &refs, &None);
        let mut children: Vec<Child> = patterns.into_iter().map(kid).collect();
        children.push(opt(body));
        n("when", children, map)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn case(
        &self,
        kind: &'static str,
        case_t: &Tok,
        expr: Option<Tree>,
        bodies: Vec<Tree>,
        else_t: &Tok,
        else_body: Option<Tree>,
        end: &Tok,
    ) -> Tree {
        let else_body = if kind == "case_match" && else_t.is_some() && else_body.is_none() {
            Some(n("empty_else", Vec::new(), token_map(else_t)))
        } else {
            else_body
        };
        let map = condition_map(
            case_t,
            expr.as_ref(),
            &None,
            None,
            else_t,
            else_body.as_ref(),
            end,
        );
        let mut children = vec![opt(expr)];
        children.extend(bodies.into_iter().map(kid));
        children.push(opt(else_body));
        n(kind, children, map)
    }

    pub fn loop_(
        &self,
        kind: &'static str,
        keyword_t: &Tok,
        cond: Tree,
        do_t: &Tok,
        body: Option<Tree>,
        end: &Tok,
    ) -> Tree {
        let map = keyword_map(keyword_t, do_t, &[], end);
        n(kind, vec![kid(self.check_condition(cond)), opt(body)], map)
    }

    pub fn loop_mod(&self, kind: &'static str, body: Tree, keyword_t: &Tok, cond: Tree) -> Tree {
        let kind = match (kind, body.kind) {
            ("while", "kwbegin") => "while_post",
            ("until", "kwbegin") => "until_post",
            (k, _) => k,
        };
        let map = keyword_mod_map(&body, keyword_t, &cond);
        n(kind, vec![kid(self.check_condition(cond)), kid(body)], map)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn for_(
        &self,
        for_t: &Tok,
        iterator: Tree,
        in_t: &Tok,
        iteratee: Tree,
        do_t: &Tok,
        body: Option<Tree>,
        end: &Tok,
    ) -> Tree {
        let map = Some(Map::new(
            "For",
            join(loc(for_t), loc(end)),
            &[
                ("keyword", loc(for_t)),
                ("in", loc(in_t)),
                ("begin", loc(do_t)),
                ("end", loc(end)),
            ],
        ));
        n("for", vec![kid(iterator), kid(iteratee), opt(body)], map)
    }

    pub fn keyword_cmd(
        &self,
        kind: &'static str,
        keyword_t: &Tok,
        lparen: &Tok,
        mut args: Vec<Tree>,
        rparen: &Tok,
    ) -> Tree {
        if kind == "yield" || kind == "super" {
            Self::rewrite_kwargs(&mut args);
        }
        let refs: Vec<Option<&Tree>> = args.iter().map(Some).collect();
        let map = keyword_map(keyword_t, lparen, &refs, rparen);
        n(kind, args.into_iter().map(kid).collect(), map)
    }

    pub fn exe(
        &self,
        kind: &'static str,
        keyword_t: &Tok,
        lbrace: &Tok,
        body: Option<Tree>,
        rbrace: &Tok,
    ) -> Tree {
        let map = keyword_map(keyword_t, lbrace, &[], rbrace);
        n(kind, vec![opt(body)], map)
    }

    pub fn rescue_body(
        &self,
        rescue_t: &Tok,
        exc_list: Option<Tree>,
        assoc: &Tok,
        exc_var: Option<Tree>,
        then_t: &Tok,
        body: Option<Tree>,
    ) -> Tree {
        let end_l = body
            .as_ref()
            .and_then(expression)
            .or_else(|| if then_t.is_some() { loc(then_t) } else { None })
            .or_else(|| exc_var.as_ref().and_then(expression))
            .or_else(|| exc_list.as_ref().and_then(expression))
            .or_else(|| loc(rescue_t));
        let map = Some(Map::new(
            "RescueBody",
            join(loc(rescue_t), end_l),
            &[
                ("keyword", loc(rescue_t)),
                ("assoc", loc(assoc)),
                ("begin", loc(then_t)),
            ],
        ));
        n("resbody", vec![opt(exc_list), opt(exc_var), opt(body)], map)
    }

    pub fn begin_body(
        &self,
        body: Option<Tree>,
        rescues: Vec<Tree>,
        else_t: &Tok,
        else_body: Option<Tree>,
        ensure_t: &Tok,
        ensure_body: Option<Tree>,
    ) -> Option<Tree> {
        let mut body = body;
        if !rescues.is_empty() {
            let refs: Vec<Option<&Tree>> = rescues.iter().map(Some).collect();
            let (else_t2, else_e) = if else_t.is_some() {
                (else_t.clone(), else_body.as_ref())
            } else {
                (None, None)
            };
            let map = eh_keyword_map(body.as_ref(), &None, &refs, &else_t2, else_e);
            let mut children = vec![opt(body)];
            children.extend(rescues.into_iter().map(kid));
            children.push(if else_t.is_some() {
                opt(else_body)
            } else {
                Child::Nil
            });
            body = Some(n("rescue", children, map));
        } else if else_t.is_some() {
            let mut statements: Vec<Tree> = Vec::new();
            if let Some(b) = body {
                if b.kind == "begin" {
                    statements.extend(b.children.into_iter().filter_map(|c| match c {
                        Child::Node(t) => Some(t),
                        _ => None,
                    }));
                } else {
                    statements.push(b);
                }
            }
            let else_refs: Vec<&Tree> = else_body.iter().collect();
            let else_map = collection_map(else_t, &else_refs, &None);
            statements.push(n("begin", vec![opt(else_body)], else_map));
            let refs: Vec<&Tree> = statements.iter().collect();
            let map = collection_map(&None, &refs, &None);
            body = Some(n("begin", statements.into_iter().map(kid).collect(), map));
        }
        if ensure_t.is_some() {
            let map = eh_keyword_map(
                body.as_ref(),
                ensure_t,
                &[ensure_body.as_ref()],
                &None,
                None,
            );
            body = Some(n("ensure", vec![opt(body), opt(ensure_body)], map));
        }
        body
    }

    pub fn compstmt(&self, statements: Vec<Tree>) -> Option<Tree> {
        match statements.len() {
            0 => None,
            1 => statements.into_iter().next(),
            _ => {
                let refs: Vec<&Tree> = statements.iter().collect();
                let map = collection_map(&None, &refs, &None);
                Some(n("begin", statements.into_iter().map(kid).collect(), map))
            }
        }
    }

    fn bare(tree: &Tree) -> bool {
        tree.loc
            .as_ref()
            .is_some_and(|m| m.get("begin").is_none() && m.get("end").is_none())
    }

    pub fn begin(&self, begin: &Tok, body: Option<Tree>, end: &Tok) -> Tree {
        match body {
            None => n("begin", Vec::new(), collection_map(begin, &[], end)),
            Some(body) if body.kind == "mlhs" || (body.kind == "begin" && Self::bare(&body)) => {
                let parts: Vec<&Tree> = body
                    .children
                    .iter()
                    .filter_map(|c| match c {
                        Child::Node(t) => Some(t),
                        _ => None,
                    })
                    .collect();
                let map = collection_map(begin, &parts, end);
                n(body.kind, body.children, map)
            }
            Some(body) => {
                let map = collection_map(begin, &[&body], end);
                n("begin", vec![kid(body)], map)
            }
        }
    }

    pub fn begin_keyword(&self, begin: &Tok, body: Option<Tree>, end: &Tok) -> Tree {
        match body {
            None => n("kwbegin", Vec::new(), collection_map(begin, &[], end)),
            Some(body) if body.kind == "begin" && Self::bare(&body) => {
                let parts: Vec<&Tree> = body
                    .children
                    .iter()
                    .filter_map(|c| match c {
                        Child::Node(t) => Some(t),
                        _ => None,
                    })
                    .collect();
                let map = collection_map(begin, &parts, end);
                n("kwbegin", body.children, map)
            }
            Some(body) => {
                let map = collection_map(begin, &[&body], end);
                n("kwbegin", vec![kid(body)], map)
            }
        }
    }

    pub fn binary(&self, kind: &'static str, lhs: Tree, op: &Tok, rhs: Tree) -> Tree {
        let map = binary_op_map(&lhs, op, &rhs);
        n(kind, vec![kid(lhs), kid(rhs)], map)
    }

    pub fn in_pattern(
        &self,
        in_t: &Tok,
        pattern: Option<Tree>,
        guard: Option<Tree>,
        then_t: &Tok,
        body: Option<Tree>,
    ) -> Tree {
        let refs: Vec<Option<&Tree>> = [pattern.as_ref(), guard.as_ref(), body.as_ref()]
            .into_iter()
            .flatten()
            .map(Some)
            .collect();
        let map = keyword_map(in_t, then_t, &refs, &None);
        n("in_pattern", vec![opt(pattern), opt(guard), opt(body)], map)
    }

    pub fn guard(&self, kind: &'static str, keyword_t: &Tok, body: Tree) -> Tree {
        let map = keyword(
            loc(keyword_t),
            None,
            None,
            join(loc(keyword_t), expression(&body)),
        );
        n(kind, vec![kid(body)], map)
    }

    pub fn match_var(&self, name: &Tok) -> Tree {
        n(
            "match_var",
            vec![Child::Sym(value(name))],
            variable_map(name),
        )
    }

    pub fn match_hash_var(&self, name: &Tok) -> Tree {
        let expr = loc(name).expect("name");
        let name_l = Range::new(expr.begin, expr.end - 1);
        n(
            "match_var",
            vec![Child::Sym(value(name))],
            variable(Some(name_l), Some(expr)),
        )
    }

    pub fn match_hash_var_from_str(&self, begin: &Tok, strings: Vec<Tree>, end: &Tok) -> Tree {
        let Some(string) = strings.into_iter().next() else {
            return n("match_var", Vec::new(), None);
        };
        match string.kind {
            "str" => {
                let name = match string.children.first() {
                    Some(Child::Str(s)) => s.clone(),
                    _ => Vec::new(),
                };
                let map = string
                    .loc
                    .clone()
                    .unwrap_or_else(|| Map::new("", None, &[]));
                let mut name_l = map.expression;
                if let (Some(b), Some(nl)) = (map.get("begin"), name_l) {
                    name_l = Some(Range::new(nl.begin + (b.end - b.begin), nl.end));
                }
                if let (Some(e), Some(nl)) = (map.get("end"), name_l) {
                    name_l = Some(Range::new(nl.begin, nl.end - (e.end - e.begin)));
                }
                let expr_l = join(join(loc(begin), map.expression), loc(end));
                n(
                    "match_var",
                    vec![Child::Sym(name)],
                    variable(name_l, expr_l),
                )
            }
            "begin" => {
                let inner: Vec<Tree> = string
                    .children
                    .into_iter()
                    .filter_map(|c| match c {
                        Child::Node(t) => Some(t),
                        _ => None,
                    })
                    .collect();
                self.match_hash_var_from_str(begin, inner, end)
            }
            _ => n("match_var", Vec::new(), None),
        }
    }

    pub fn match_rest(&self, star: &Tok, name: &Tok) -> Tree {
        match name {
            None => n("match_rest", Vec::new(), unary_op_map(star, None)),
            Some(_) => {
                let var = self.match_var(name);
                let map = unary_op_map(star, Some(&var));
                n("match_rest", vec![kid(var)], map)
            }
        }
    }

    pub fn collection(
        &self,
        kind: &'static str,
        begin: &Tok,
        elements: Vec<Tree>,
        end: &Tok,
    ) -> Tree {
        let refs: Vec<&Tree> = elements.iter().collect();
        let map = collection_map(begin, &refs, end);
        n(kind, elements.into_iter().map(kid).collect(), map)
    }

    pub fn array_pattern(&self, begin: &Tok, elements: Vec<Tree>, end: &Tok) -> Tree {
        let refs: Vec<&Tree> = elements.iter().collect();
        let map = collection_map(begin, &refs, end);
        let mut trailing = false;
        let children: Vec<Child> = elements
            .into_iter()
            .map(|e| {
                if e.kind == "match_with_trailing_comma" {
                    trailing = true;
                    e.children.into_iter().next().unwrap_or(Child::Nil)
                } else {
                    trailing = false;
                    kid(e)
                }
            })
            .collect();
        n(
            if trailing {
                "array_pattern_with_tail"
            } else {
                "array_pattern"
            },
            children,
            map,
        )
    }

    pub fn match_with_trailing_comma(&self, matched: Tree, comma: &Tok) -> Tree {
        let map = expr_map(join(expression(&matched), loc(comma)));
        n("match_with_trailing_comma", vec![kid(matched)], map)
    }

    pub fn const_pattern(&self, constant: Tree, ldelim: &Tok, pattern: Tree, rdelim: &Tok) -> Tree {
        let map = collection(
            loc(ldelim),
            loc(rdelim),
            join(expression(&constant), loc(rdelim)),
        );
        n("const_pattern", vec![kid(constant), kid(pattern)], map)
    }

    pub fn pin(&self, pin_t: &Tok, var: Tree) -> Tree {
        let map = send(
            None,
            loc(pin_t),
            None,
            None,
            join(loc(pin_t), expression(&var)),
        );
        n("pin", vec![kid(var)], map)
    }

    pub fn match_nil_pattern(&self, dstar: &Tok, nil_t: &Tok) -> Tree {
        n(
            "match_nil_pattern",
            Vec::new(),
            arg_prefix_map(dstar, nil_t),
        )
    }

    pub fn heredoc_join(&self, appendee: Tree, child: &Tree, text: Vec<u8>) -> Tree {
        let expression = join_exprs(&appendee, child);
        let map = appendee.loc.map(|m| m.with_expression(expression));
        n("str", vec![Child::Str(text)], map)
    }

    pub fn ident_lvar(&self, name: &[u8], range: Range) -> Tree {
        let t = Some(Token {
            value: name.to_vec(),
            range,
        });
        n("lvar", vec![sym(name)], variable_map(&t))
    }
}

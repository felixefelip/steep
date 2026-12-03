//! `Prism::Translation::Parser::Compiler` with Steep's builder
//! (`Steep::Source::Builder`: `emit_lambda`, `emit_procarg0`, `emit_kwargs`
//! and `emit_forward_arg` on; `__FILE__` and `__LINE__` written as literals),
//! building only the tree's types and children.

use ruby_prism::{Location, Node, NodeList};

use crate::tree::{Child, Tree};

pub struct Compiler<'a> {
    pub source: &'a [u8],
    pub path: &'a str,
    forwarding: Vec<&'static str>,
    in_destructure: bool,
    in_pattern: bool,
}

type Res<T> = Result<T, String>;

fn kid(tree: Tree) -> Child {
    Child::Node(tree)
}

fn opt(tree: Option<Tree>) -> Child {
    tree.map_or(Child::Nil, Child::Node)
}

fn sym(name: &[u8]) -> Child {
    Child::Sym(name.to_vec())
}

fn slice<'p>(location: &Location<'p>) -> &'p [u8] {
    location.as_slice()
}

fn lines(text: &[u8]) -> Vec<&[u8]> {
    let mut out = Vec::new();
    let mut start = 0;
    for (index, &byte) in text.iter().enumerate() {
        if byte == b'\n' {
            out.push(&text[start..=index]);
            start = index + 1;
        }
    }
    if start < text.len() {
        out.push(&text[start..]);
    }
    out
}

/// The number of backslashes right before the line's trailing `\r?\n`.
fn trailing_backslashes(line: &[u8], allow_cr: bool) -> Option<usize> {
    let mut end = line.len();
    if end == 0 || line[end - 1] != b'\n' {
        return None;
    }
    end -= 1;
    if allow_cr && end > 0 && line[end - 1] == b'\r' {
        end -= 1;
    }
    Some(
        line[..end]
            .iter()
            .rev()
            .take_while(|&&b| b == b'\\')
            .count(),
    )
}

impl<'a> Compiler<'a> {
    pub fn new(source: &'a [u8], path: &'a str) -> Compiler<'a> {
        Compiler {
            source,
            path,
            forwarding: Vec::new(),
            in_destructure: false,
            in_pattern: false,
        }
    }

    fn with<T>(
        &mut self,
        forwarding: Option<Vec<&'static str>>,
        in_destructure: Option<bool>,
        in_pattern: Option<bool>,
        body: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let saved = (
            self.forwarding.clone(),
            self.in_destructure,
            self.in_pattern,
        );
        if let Some(f) = forwarding {
            self.forwarding = f;
        }
        if let Some(d) = in_destructure {
            self.in_destructure = d;
        }
        if let Some(p) = in_pattern {
            self.in_pattern = p;
        }
        let result = body(self);
        self.forwarding = saved.0;
        self.in_destructure = saved.1;
        self.in_pattern = saved.2;
        result
    }

    fn line_of(&self, offset: u32) -> usize {
        1 + self.source[..offset as usize]
            .iter()
            .filter(|&&b| b == b'\n')
            .count()
    }

    pub fn visit_opt(&mut self, node: Option<Node<'_>>) -> Res<Option<Tree>> {
        match node {
            Some(node) => self.visit(&node),
            None => Ok(None),
        }
    }

    fn visit_all(&mut self, nodes: &NodeList<'_>) -> Res<Vec<Tree>> {
        let mut out = Vec::new();
        for n in nodes.iter() {
            out.extend(self.visit(&n)?);
        }
        Ok(out)
    }

    fn visit_nodes(&mut self, nodes: &[Node<'_>]) -> Res<Vec<Tree>> {
        let mut out = Vec::new();
        for n in nodes {
            out.extend(self.visit(n)?);
        }
        Ok(out)
    }

    fn must(&mut self, node: &Node<'_>) -> Res<Tree> {
        self.visit(node)?
            .ok_or_else(|| "expected a node".to_string())
    }

    // --------------------------------------------------------- builder ----

    fn assignable(&self, tree: Tree) -> Tree {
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

    fn assign(&self, mut lhs: Tree, rhs: Option<Tree>) -> Tree {
        lhs.children.push(opt(rhs));
        lhs
    }

    fn op_assign(&self, lhs: Tree, operator: &[u8], rhs: Option<Tree>) -> Tree {
        let lhs = if lhs.kind == "index" {
            lhs.retyped("indexasgn")
        } else {
            lhs
        };
        match operator {
            b"&&" => Tree::new("and_asgn", vec![kid(lhs), opt(rhs)]),
            b"||" => Tree::new("or_asgn", vec![kid(lhs), opt(rhs)]),
            _ => Tree::new("op_asgn", vec![kid(lhs), sym(operator), opt(rhs)]),
        }
    }

    fn rewrite_kwargs(args: &mut [Tree]) {
        let kwargs = |t: &Tree| t.kind == "hash" && t.bare;
        let n = args.len();
        if n > 0 && kwargs(&args[n - 1]) {
            args[n - 1].kind = "kwargs";
        } else if n > 1 && args[n - 1].kind == "block_pass" && kwargs(&args[n - 2]) {
            args[n - 2].kind = "kwargs";
        }
    }

    fn call_method(
        &self,
        receiver: Option<Tree>,
        dot: Option<&[u8]>,
        selector: Option<&[u8]>,
        mut args: Vec<Tree>,
    ) -> Tree {
        let kind = if dot == Some(b"&.") { "csend" } else { "send" };
        Self::rewrite_kwargs(&mut args);
        let mut children = vec![opt(receiver), sym(selector.unwrap_or(b"call"))];
        children.extend(args.into_iter().map(kid));
        Tree::new(kind, children)
    }

    fn index(&self, receiver: Option<Tree>, mut args: Vec<Tree>, assign: bool) -> Tree {
        Self::rewrite_kwargs(&mut args);
        let mut children = vec![opt(receiver), sym(if assign { b"[]=" } else { b"[]" })];
        children.extend(args.into_iter().map(kid));
        Tree::new("send", children)
    }

    fn attr_asgn(&self, receiver: Option<Tree>, dot: Option<&[u8]>, selector: &[u8]) -> Tree {
        let kind = if dot == Some(b"&.") { "csend" } else { "send" };
        let mut name = selector.to_vec();
        name.push(b'=');
        Tree::new(kind, vec![opt(receiver), Child::Sym(name)])
    }

    fn str(&self, value: &[u8]) -> Tree {
        Tree::new("str", vec![Child::Str(value.to_vec())])
    }

    fn string_compose(&self, delimited: bool, parts: Vec<Tree>) -> Tree {
        if parts.len() == 1 && matches!(parts[0].kind, "str" | "dstr") {
            let first = parts.into_iter().next().expect("part");
            if !delimited {
                return first;
            }
            return Tree::new("str", first.children);
        }
        Tree::new("dstr", parts.into_iter().map(kid).collect())
    }

    fn symbol_compose(&self, parts: Vec<Tree>) -> Tree {
        if parts.len() == 1 && matches!(parts[0].kind, "str" | "dstr") {
            let first = parts.into_iter().next().expect("part");
            let name = match first.children.first() {
                Some(Child::Str(text)) => text.clone(),
                _ => Vec::new(),
            };
            return Tree::new("sym", vec![Child::Sym(name)]);
        }
        Tree::new("dsym", parts.into_iter().map(kid).collect())
    }

    fn regexp_compose(&self, parts: Vec<Tree>, options: &[u8]) -> Tree {
        let mut flags: Vec<u8> = options.to_vec();
        flags.sort();
        flags.dedup();
        let regopt = Tree::new(
            "regopt",
            flags.iter().map(|&f| Child::Sym(vec![f])).collect(),
        );
        let mut children: Vec<Child> = parts.into_iter().map(kid).collect();
        children.push(kid(regopt));
        Tree::new("regexp", children)
    }

    fn hash(&self, pairs: Vec<Tree>, braces: bool) -> Tree {
        let mut tree = Tree::new("hash", pairs.into_iter().map(kid).collect());
        tree.bare = !braces;
        tree
    }

    fn pair_keyword(&self, key: &[u8], value: Option<Tree>) -> Tree {
        Tree::new(
            "pair",
            vec![kid(Tree::new("sym", vec![sym(key)])), opt(value)],
        )
    }

    fn keyword_cmd(&self, kind: &'static str, mut args: Vec<Tree>) -> Tree {
        if kind == "yield" || kind == "super" {
            Self::rewrite_kwargs(&mut args);
        }
        Tree::new(kind, args.into_iter().map(kid).collect())
    }

    /// `Builder#begin`: a body already a bare `begin` or an `mlhs` takes the
    /// delimiters itself.
    fn begin(&self, body: Option<Tree>) -> Tree {
        match body {
            None => Tree::new("begin", Vec::new()),
            Some(body) if body.kind == "mlhs" || (body.kind == "begin" && body.bare) => {
                Tree::new(body.kind, body.children)
            }
            Some(body) => Tree::new("begin", vec![kid(body)]),
        }
    }

    fn begin_keyword(&self, body: Option<Tree>) -> Tree {
        match body {
            None => Tree::new("kwbegin", Vec::new()),
            Some(body) if body.kind == "begin" && body.bare => Tree::new("kwbegin", body.children),
            Some(body) => Tree::new("kwbegin", vec![kid(body)]),
        }
    }

    fn compstmt(&self, statements: Vec<Tree>) -> Option<Tree> {
        match statements.len() {
            0 => None,
            1 => statements.into_iter().next(),
            _ => {
                let mut tree = Tree::new("begin", statements.into_iter().map(kid).collect());
                tree.bare = true;
                Some(tree)
            }
        }
    }

    fn begin_body(
        &self,
        body: Option<Tree>,
        rescues: Vec<Tree>,
        else_given: bool,
        else_body: Option<Tree>,
        ensure_given: bool,
        ensure_body: Option<Tree>,
    ) -> Option<Tree> {
        let mut body = body;
        if !rescues.is_empty() {
            let mut children = vec![opt(body)];
            children.extend(rescues.into_iter().map(kid));
            children.push(if else_given {
                opt(else_body)
            } else {
                Child::Nil
            });
            body = Some(Tree::new("rescue", children));
        } else if else_given {
            let mut statements: Vec<Child> = Vec::new();
            if let Some(b) = body {
                if b.kind == "begin" {
                    statements.extend(b.children);
                } else {
                    statements.push(kid(b));
                }
            }
            statements.push(kid(Tree::new("begin", vec![opt(else_body)])));
            let mut tree = Tree::new("begin", statements);
            tree.bare = true;
            body = Some(tree);
        }
        if ensure_given {
            body = Some(Tree::new("ensure", vec![opt(body), opt(ensure_body)]));
        }
        body
    }

    fn check_condition(&self, cond: Tree) -> Tree {
        match cond.kind {
            "begin" if cond.children.len() == 1 => {
                let bare = cond.bare;
                let inner = match cond.children.into_iter().next() {
                    Some(Child::Node(t)) => Child::Node(self.check_condition(t)),
                    other => other.unwrap_or(Child::Nil),
                };
                let mut tree = Tree::new("begin", vec![inner]);
                tree.bare = bare;
                tree
            }
            "and" | "or" | "irange" | "erange" => {
                let kind = match cond.kind {
                    "irange" => "iflipflop",
                    "erange" => "eflipflop",
                    k => k,
                };
                let children = cond
                    .children
                    .into_iter()
                    .map(|c| match c {
                        Child::Node(t) => Child::Node(self.check_condition(t)),
                        other => other,
                    })
                    .collect();
                Tree::new(kind, children)
            }
            "regexp" => Tree::new("match_current_line", vec![kid(cond)]),
            _ => cond,
        }
    }

    fn condition(&self, cond: Tree, if_true: Option<Tree>, if_false: Option<Tree>) -> Tree {
        Tree::new(
            "if",
            vec![kid(self.check_condition(cond)), opt(if_true), opt(if_false)],
        )
    }

    /// `Builder#block`, with Prism's override for `it` blocks.
    fn block(&self, call: Tree, args: Tree, body: Option<Tree>) -> Tree {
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
            return Tree::new(kind, vec![kid(call), args, opt(body)]);
        }
        let outer = call.kind;
        let actual = call.children.into_iter().next().unwrap_or(Child::Nil);
        let block = Tree::new(kind, vec![actual, args, opt(body)]);
        Tree::new(outer, vec![kid(block)])
    }

    fn args(&self, args: Vec<Tree>) -> Tree {
        Tree::new("args", args.into_iter().map(kid).collect())
    }

    fn named(&self, kind: &'static str, name: &[u8]) -> Tree {
        Tree::new(kind, vec![sym(name)])
    }

    fn match_var(&self, name: &[u8]) -> Tree {
        self.named("match_var", name)
    }

    // -------------------------------------------------------- compiler ----

    fn dot(loc: Option<Location<'_>>) -> Option<Vec<u8>> {
        loc.map(|l| slice(&l).to_vec())
    }

    fn chomp_eq(loc: &Location<'_>) -> Vec<u8> {
        let text = slice(loc);
        text.strip_suffix(b"=").unwrap_or(text).to_vec()
    }

    fn visit_block(&mut self, call: Tree, block: Option<Node<'_>>) -> Res<Tree> {
        let Some(block) = block else {
            return Ok(call);
        };
        let block = block.as_block_node().ok_or("expected a block")?;
        let args = match block.parameters() {
            None => self.args(Vec::new()),
            Some(parameters) => {
                if parameters.as_numbered_parameters_node().is_some()
                    || parameters.as_it_parameters_node().is_some()
                {
                    self.must(&parameters)?
                } else {
                    let parameters = parameters
                        .as_block_parameters_node()
                        .ok_or("block parameters")?;
                    let mut list = Vec::new();
                    match parameters.parameters() {
                        Some(params) if procarg0(&params) => {
                            let parameter = params.requireds().iter().next().expect("required");
                            let visited = if parameter.as_required_parameter_node().is_some() {
                                self.must(&parameter)?
                            } else {
                                self.with(None, Some(true), None, |c| c.must(&parameter))?
                            };
                            list.push(visited.retyped("procarg0"));
                            list.extend(self.visit_all(&parameters.locals())?);
                        }
                        _ => {
                            if let Some(params) = parameters.parameters() {
                                list.extend(self.parameters(&params)?);
                            }
                            list.extend(self.visit_all(&parameters.locals())?);
                        }
                    }
                    self.args(list)
                }
            }
        };
        let body = self.visit_opt(block.body())?;
        Ok(self.block(call, args, body))
    }

    fn parameters(&mut self, node: &ruby_prism::ParametersNode<'_>) -> Res<Vec<Tree>> {
        let mut params = Vec::new();
        for required in node.requireds().iter() {
            if required.as_required_parameter_node().is_some() {
                params.extend(self.visit(&required)?);
            } else {
                params.extend(self.with(None, Some(true), None, |c| c.visit(&required))?);
            }
        }
        params.extend(self.visit_all(&node.optionals())?);
        if let Some(rest) = node.rest() {
            if rest.as_implicit_rest_node().is_none() {
                params.extend(self.visit(&rest)?);
            }
        }
        for post in node.posts().iter() {
            if post.as_required_parameter_node().is_some() {
                params.extend(self.visit(&post)?);
            } else {
                params.extend(self.with(None, Some(true), None, |c| c.visit(&post))?);
            }
        }
        params.extend(self.visit_all(&node.keywords())?);
        if let Some(keyword_rest) = node.keyword_rest() {
            params.extend(self.visit(&keyword_rest)?);
        }
        if let Some(block) = node.block() {
            params.extend(self.visit(&block)?);
        }
        Ok(params)
    }

    fn find_forwarding(node: Option<&ruby_prism::ParametersNode<'_>>) -> Vec<&'static str> {
        let Some(node) = node else {
            return Vec::new();
        };
        let mut forwarding = Vec::new();
        if let Some(rest) = node.rest().and_then(|r| r.as_rest_parameter_node()) {
            if rest.name().is_none() {
                forwarding.push("*");
            }
        }
        if let Some(rest) = node.keyword_rest() {
            if let Some(kw) = rest.as_keyword_rest_parameter_node() {
                if kw.name().is_none() {
                    forwarding.push("**");
                }
            }
        }
        if let Some(block) = node.block().and_then(|b| b.as_block_parameter_node()) {
            if block.name().is_none() {
                forwarding.push("&");
            }
        }
        if node
            .keyword_rest()
            .is_some_and(|r| r.as_forwarding_parameter_node().is_some())
        {
            for f in ["&", "..."] {
                if !forwarding.contains(&f) {
                    forwarding.push(f);
                }
            }
        }
        forwarding
    }

    fn numeric_value(&self, node: &Node<'_>, negate: bool) -> Res<Child> {
        if let Some(n) = node.as_integer_node() {
            let value = n.value();
            let (negative, digits) = value.to_u32_digits();
            let mut text = decimal(digits);
            if (negative ^ negate) && text != "0" {
                text.insert(0, '-');
            }
            return Ok(Child::Int(text));
        }
        if let Some(n) = node.as_float_node() {
            return Ok(Child::Float(if negate { -n.value() } else { n.value() }));
        }
        if let Some(n) = node.as_rational_node() {
            let (numerator, denominator) = (n.numerator(), n.denominator());
            let (nneg, num) = numerator.to_u32_digits();
            let (_, den) = denominator.to_u32_digits();
            let (num, den) = reduce(to_u128(num), to_u128(den));
            let negative = nneg ^ negate && num != 0;
            return Ok(Child::Rational(format!(
                "{}{num}/{den}",
                if negative { "-" } else { "" }
            )));
        }
        if let Some(n) = node.as_imaginary_node() {
            let inner = self.numeric_value(&n.numeric(), negate)?;
            let imaginary = match inner {
                Child::Int(text) => text,
                Child::Float(value) => crate::tree::float_inspect(value),
                Child::Rational(text) => format!("({text})*"),
                _ => return Err("imaginary of an imaginary".to_string()),
            };
            let (sign, magnitude) = match imaginary.strip_prefix('-') {
                Some(rest) => ('-', rest.to_string()),
                None => ('+', imaginary),
            };
            return Ok(Child::Complex(format!("0{sign}{magnitude}i")));
        }
        Err("not a number".to_string())
    }

    fn numeric(&self, node: &Node<'_>, negate: bool) -> Res<Tree> {
        let kind = if node.as_integer_node().is_some() {
            "int"
        } else if node.as_float_node().is_some() {
            "float"
        } else if node.as_rational_node().is_some() {
            "rational"
        } else {
            "complex"
        };
        Ok(Tree::new(kind, vec![self.numeric_value(node, negate)?]))
    }

    fn string_nodes_from_interpolation(
        &mut self,
        parts: &NodeList<'_>,
        opening: Option<&[u8]>,
    ) -> Res<Vec<Tree>> {
        let mut out = Vec::new();
        for part in parts.iter() {
            if let Some(s) = part.as_string_node() {
                let content = slice(&s.content_loc());
                if content.contains(&b'\n') && s.opening_loc().is_none() {
                    out.extend(self.line_continuations(s.unescaped(), content, opening));
                    continue;
                }
            }
            out.extend(self.visit(&part)?);
        }
        Ok(out)
    }

    /// `string_nodes_from_line_continuations`: one `str` per source line,
    /// joining lines a backslash continues.
    fn line_continuations(
        &self,
        unescaped: &[u8],
        escaped: &[u8],
        opening: Option<&[u8]>,
    ) -> Vec<Tree> {
        let unescaped = lines(unescaped);
        let escaped = lines(escaped);
        let starts = |p: &[u8]| opening.is_some_and(|o| o.starts_with(p));
        let percent_array = starts(b"%w") || starts(b"%W") || starts(b"%i") || starts(b"%I");
        let regex = opening == Some(b"/") || starts(b"%r");
        let mut out = Vec::new();
        if opening.is_some_and(|o| o.ends_with(b"'"))
            || starts(b"%q")
            || starts(b"%s")
            || starts(b"%w")
            || starts(b"%i")
        {
            let mut current: Vec<u8> = Vec::new();
            for (index, line) in escaped.iter().enumerate() {
                current.extend_from_slice(unescaped.get(index).copied().unwrap_or(b""));
                if percent_array
                    && trailing_backslashes(line, false).is_some_and(|n| n > 0)
                    && index != escaped.len() - 1
                {
                    continue;
                }
                out.push(self.str(&current));
                current.clear();
            }
            return out;
        }
        let mut do_next: Vec<bool> = Vec::new();
        let mut chunk: Vec<&[u8]> = Vec::new();
        let mut chunks: Vec<Vec<&[u8]>> = Vec::new();
        for (index, line) in escaped.iter().enumerate() {
            chunk.push(line);
            let continues = trailing_backslashes(line, true).is_some_and(|n| n % 2 == 1);
            if !continues || index == escaped.len() - 1 {
                chunks.push(std::mem::take(&mut chunk));
            }
        }
        for lines in chunks {
            let count: usize = if regex {
                0
            } else {
                lines
                    .iter()
                    .map(|line| {
                        let mut count = escaped_newlines(line);
                        if !line.ends_with(b"\n") && count > 0 {
                            count -= 1;
                        }
                        count
                    })
                    .sum()
            };
            let extra = if percent_array { lines.len() } else { 1 };
            let total = count + extra;
            do_next.extend(std::iter::repeat_n(false, total - 1));
            do_next.push(true);
        }
        let mut current: Vec<u8> = Vec::new();
        for (index, line) in unescaped.iter().enumerate() {
            current.extend_from_slice(line);
            if do_next.get(index).copied().unwrap_or(false) {
                out.push(self.str(&current));
                current.clear();
            }
        }
        out
    }

    /// `visit_heredoc`: parts with their trailing-newline-less strings joined.
    fn heredoc(&mut self, opening: &[u8], parts: Vec<HeredocPart<'_>>) -> Res<Vec<Tree>> {
        let mut children: Vec<Tree> = Vec::new();
        let indented =
            opening.starts_with(b"<<~") && matches!(parts.first(), Some(HeredocPart::Node(_)));
        if indented {
            children.push(self.str(b""));
        }
        for part in parts {
            let pushing = match part {
                HeredocPart::Text { unescaped, content } if content.contains(&b'\n') => {
                    self.line_continuations(&unescaped, &content, Some(opening))
                }
                HeredocPart::Text { unescaped, .. } => vec![self.str(&unescaped)],
                HeredocPart::Node(n) => self.visit(&n)?.into_iter().collect(),
            };
            for child in pushing {
                let text = |t: &Tree| match t.children.first() {
                    Some(Child::Str(s)) => Some(s.clone()),
                    _ => None,
                };
                if child.kind == "str"
                    && text(&child).is_some_and(|s| s.is_empty())
                    && child.children.len() == 1
                {
                    continue;
                }
                let appendable = children.last().is_some_and(|last| {
                    last.kind == "str" && text(last).is_some_and(|s| !s.ends_with(b"\n"))
                });
                if child.kind == "str" && appendable {
                    let last = children.last_mut().expect("last");
                    let mut joined = text(last).unwrap_or_default();
                    joined.extend(text(&child).unwrap_or_default());
                    *last = self.str(&joined);
                } else {
                    children.push(child);
                }
            }
        }
        if indented {
            children.remove(0);
        }
        Ok(children)
    }

    fn heredoc_parts<'p>(&self, node: &Node<'p>) -> Vec<HeredocPart<'p>> {
        if let Some(s) = node.as_string_node() {
            return vec![HeredocPart::Text {
                unescaped: s.unescaped().to_vec(),
                content: slice(&s.content_loc()).to_vec(),
            }];
        }
        if let Some(x) = node.as_x_string_node() {
            return vec![HeredocPart::Text {
                unescaped: x.unescaped().to_vec(),
                content: slice(&x.content_loc()).to_vec(),
            }];
        }
        let parts = if let Some(i) = node.as_interpolated_string_node() {
            i.parts()
        } else if let Some(i) = node.as_interpolated_x_string_node() {
            i.parts()
        } else {
            return Vec::new();
        };
        parts
            .iter()
            .map(|p| match p.as_string_node() {
                Some(s) if s.opening_loc().is_none() => HeredocPart::Text {
                    unescaped: s.unescaped().to_vec(),
                    content: slice(&s.location()).to_vec(),
                },
                _ => HeredocPart::Node(p),
            })
            .collect()
    }

    fn string_part(
        &mut self,
        unescaped: &[u8],
        content: &[u8],
        opening: Option<&[u8]>,
    ) -> Vec<Tree> {
        if content.contains(&b'\n') {
            self.line_continuations(unescaped, content, opening)
        } else {
            vec![self.str(unescaped)]
        }
    }

    fn multi_target_elements<'p>(
        lefts: NodeList<'p>,
        rest: Option<Node<'p>>,
        rights: NodeList<'p>,
    ) -> Vec<Node<'p>> {
        let mut elements: Vec<Node<'p>> = lefts.iter().collect();
        if let Some(rest) = rest {
            if rest.as_implicit_rest_node().is_none() {
                elements.push(rest);
            }
        }
        elements.extend(rights.iter());
        elements
    }

    fn within_pattern(&mut self, node: &Node<'_>) -> Res<Option<Tree>> {
        self.with(None, None, Some(true), |c| c.visit(node))
    }

    fn statements(
        &mut self,
        statements: Option<ruby_prism::StatementsNode<'_>>,
    ) -> Res<Option<Tree>> {
        match statements {
            Some(s) => self.visit(&s.as_node()),
            None => Ok(None),
        }
    }

    /// `visit_*`: the tree a Prism node becomes, `None` for one that is
    /// nothing (empty statements).
    pub fn visit(&mut self, node: &Node<'_>) -> Res<Option<Tree>> {
        macro_rules! cast {
            ($method:ident) => {
                node.$method().expect("node kind")
            };
        }
        let tree = match node {
            Node::AliasMethodNode { .. } => {
                let n = cast!(as_alias_method_node);
                Tree::new(
                    "alias",
                    vec![
                        opt(self.visit(&n.new_name())?),
                        opt(self.visit(&n.old_name())?),
                    ],
                )
            }
            Node::AliasGlobalVariableNode { .. } => {
                let n = cast!(as_alias_global_variable_node);
                Tree::new(
                    "alias",
                    vec![
                        opt(self.visit(&n.new_name())?),
                        opt(self.visit(&n.old_name())?),
                    ],
                )
            }
            Node::AlternationPatternNode { .. } => {
                let n = cast!(as_alternation_pattern_node);
                Tree::new(
                    "match_alt",
                    vec![opt(self.visit(&n.left())?), opt(self.visit(&n.right())?)],
                )
            }
            Node::AndNode { .. } => {
                let n = cast!(as_and_node);
                Tree::new(
                    "and",
                    vec![opt(self.visit(&n.left())?), opt(self.visit(&n.right())?)],
                )
            }
            Node::OrNode { .. } => {
                let n = cast!(as_or_node);
                Tree::new(
                    "or",
                    vec![opt(self.visit(&n.left())?), opt(self.visit(&n.right())?)],
                )
            }
            Node::ArrayNode { .. } => {
                let n = cast!(as_array_node);
                let opening = n.opening_loc().map(|l| slice(&l).to_vec());
                let percent = opening.as_deref().is_some_and(|o| {
                    o.starts_with(b"%w")
                        || o.starts_with(b"%W")
                        || o.starts_with(b"%i")
                        || o.starts_with(b"%I")
                });
                let elements = if percent {
                    let mut elements = Vec::new();
                    for element in n.elements().iter() {
                        if let Some(s) = element.as_string_node() {
                            let content = slice(&s.content_loc());
                            elements.extend(self.string_part(
                                s.unescaped(),
                                content,
                                opening.as_deref(),
                            ));
                        } else if let Some(i) = element.as_interpolated_string_node() {
                            let parts = self
                                .string_nodes_from_interpolation(&i.parts(), opening.as_deref())?;
                            elements.push(self.string_compose(
                                i.opening_loc().is_some() || i.closing_loc().is_some(),
                                parts,
                            ));
                        } else {
                            elements.extend(self.visit(&element)?);
                        }
                    }
                    elements
                } else {
                    self.visit_all(&n.elements())?
                };
                Tree::new("array", elements.into_iter().map(kid).collect())
            }
            Node::ArrayPatternNode { .. } => {
                let n = cast!(as_array_pattern_node);
                let mut elements: Vec<Node<'_>> = n.requireds().iter().collect();
                let implicit = n
                    .rest()
                    .is_some_and(|r| r.as_implicit_rest_node().is_some());
                if let Some(rest) = n.rest() {
                    if !implicit {
                        elements.push(rest);
                    }
                }
                elements.extend(n.posts().iter());
                let mut visited = self.visit_nodes(&elements)?;
                if implicit {
                    if let Some(last) = visited.pop() {
                        visited.push(Tree::new("match_with_trailing_comma", vec![kid(last)]));
                    }
                }
                let pattern = |visited: Vec<Tree>| {
                    let trailing = visited
                        .last()
                        .is_some_and(|l| l.kind == "match_with_trailing_comma");
                    let elements: Vec<Child> = visited
                        .into_iter()
                        .map(|e| {
                            if e.kind == "match_with_trailing_comma" {
                                e.children.into_iter().next().unwrap_or(Child::Nil)
                            } else {
                                kid(e)
                            }
                        })
                        .collect();
                    Tree::new(
                        if trailing {
                            "array_pattern_with_tail"
                        } else {
                            "array_pattern"
                        },
                        elements,
                    )
                };
                match n.constant() {
                    Some(constant) => {
                        let constant = self.must(&constant)?;
                        Tree::new("const_pattern", vec![kid(constant), kid(pattern(visited))])
                    }
                    None => pattern(visited),
                }
            }
            Node::ArgumentsNode { .. } => {
                return Err("arguments are read by their parent".to_string());
            }
            Node::AssocNode { .. } => {
                let n = cast!(as_assoc_node);
                let key = n.key();
                let value = n.value();
                if let Some(implicit) = value.as_implicit_node() {
                    if self.in_pattern {
                        if let Some(s) = key.as_symbol_node() {
                            self.match_var(s.unescaped())
                        } else {
                            let parts = self.visit_all(
                                &key.as_interpolated_symbol_node()
                                    .ok_or("pattern key")?
                                    .parts(),
                            )?;
                            self.match_var_from_str(parts)?
                        }
                    } else {
                        let value = implicit.value();
                        let implicit_value = if let Some(call) = value.as_call_node() {
                            self.call_method(None, None, Some(call.name().as_slice()), Vec::new())
                        } else if let Some(c) = value.as_constant_read_node() {
                            Tree::new("const", vec![Child::Nil, sym(c.name().as_slice())])
                        } else {
                            let name = local_name(&value).ok_or("implicit value")?;
                            self.named("lvar", &name)
                        };
                        let key_name = key
                            .as_symbol_node()
                            .ok_or("implicit key")?
                            .unescaped()
                            .to_vec();
                        self.pair_keyword(&key_name, Some(implicit_value))
                    }
                } else if n.operator_loc().is_some() {
                    Tree::new(
                        "pair",
                        vec![opt(self.visit(&key)?), opt(self.visit(&value)?)],
                    )
                } else if key
                    .as_symbol_node()
                    .is_some_and(|s| s.opening_loc().is_none())
                {
                    let name = key.as_symbol_node().expect("symbol").unescaped().to_vec();
                    let value = self.visit(&value)?;
                    self.pair_keyword(&name, value)
                } else {
                    let parts = if let Some(s) = key.as_symbol_node() {
                        vec![self.str(s.unescaped())]
                    } else {
                        self.visit_all(
                            &key.as_interpolated_symbol_node()
                                .ok_or("quoted key")?
                                .parts(),
                        )?
                    };
                    let key = self.symbol_compose(parts);
                    Tree::new("pair", vec![kid(key), opt(self.visit(&value)?)])
                }
            }
            Node::AssocSplatNode { .. } => {
                let n = cast!(as_assoc_splat_node);
                if self.in_pattern {
                    self.match_rest(n.value().map(|v| slice(&v.location()).to_vec()))
                } else if n.value().is_none() && self.forwarding.contains(&"**") {
                    Tree::new("forwarded_kwrestarg", Vec::new())
                } else {
                    Tree::new("kwsplat", vec![opt(self.visit_opt(n.value())?)])
                }
            }
            Node::BackReferenceReadNode { .. } => self.named("back_ref", slice(&node.location())),
            Node::BeginNode { .. } => {
                let n = cast!(as_begin_node);
                let mut rescues = Vec::new();
                let mut clause = n.rescue_clause();
                while let Some(rescue) = clause {
                    let exceptions = self.visit_all(&rescue.exceptions())?;
                    let list = if exceptions.is_empty() {
                        None
                    } else {
                        Some(Tree::new(
                            "array",
                            exceptions.into_iter().map(kid).collect(),
                        ))
                    };
                    let reference = self.visit_opt(rescue.reference())?;
                    let statements = self.statements(rescue.statements())?;
                    rescues.push(Tree::new(
                        "resbody",
                        vec![opt(list), opt(reference), opt(statements)],
                    ));
                    clause = rescue.subsequent();
                }
                let body = self.statements(n.statements())?;
                let else_body = match n.else_clause() {
                    Some(e) => self.statements(e.statements())?,
                    None => None,
                };
                let ensure_body = match n.ensure_clause() {
                    Some(e) => self.statements(e.statements())?,
                    None => None,
                };
                let begin_body = self.begin_body(
                    body,
                    rescues,
                    n.else_clause().is_some(),
                    else_body,
                    n.ensure_clause().is_some(),
                    ensure_body,
                );
                if n.begin_keyword_loc().is_some() {
                    self.begin_keyword(begin_body)
                } else {
                    return Ok(begin_body);
                }
            }
            Node::BlockArgumentNode { .. } => {
                let n = cast!(as_block_argument_node);
                Tree::new("block_pass", vec![opt(self.visit_opt(n.expression())?)])
            }
            Node::BlockLocalVariableNode { .. } => self.named("shadowarg", slice(&node.location())),
            Node::BlockNode { .. } => return Err("Cannot directly compile block nodes".to_string()),
            Node::BlockParameterNode { .. } => {
                let n = cast!(as_block_parameter_node);
                Tree::new(
                    "blockarg",
                    vec![n.name().map_or(Child::Nil, |name| sym(name.as_slice()))],
                )
            }
            Node::BlockParametersNode { .. } => {
                let n = cast!(as_block_parameters_node);
                let mut list = match n.parameters() {
                    Some(p) => self.parameters(&p)?,
                    None => Vec::new(),
                };
                list.extend(self.visit_all(&n.locals())?);
                return Err(format!("block parameters outside a block ({})", list.len()));
            }
            Node::BreakNode { .. } => {
                let n = cast!(as_break_node);
                let args = self.arguments(n.arguments())?;
                self.keyword_cmd("break", args)
            }
            Node::NextNode { .. } => {
                let n = cast!(as_next_node);
                let args = self.arguments(n.arguments())?;
                self.keyword_cmd("next", args)
            }
            Node::ReturnNode { .. } => {
                let n = cast!(as_return_node);
                let args = self.arguments(n.arguments())?;
                self.keyword_cmd("return", args)
            }
            Node::CallNode { .. } => return self.call(node).map(Some),
            Node::CallOperatorWriteNode { .. } => {
                let n = cast!(as_call_operator_write_node);
                let receiver = self.visit_opt(n.receiver())?;
                let dot = Self::dot(n.call_operator_loc());
                let call = self.call_method(
                    receiver,
                    dot.as_deref(),
                    n.message_loc().map(|_| n.read_name().as_slice()),
                    Vec::new(),
                );
                let value = self.visit(&n.value())?;
                self.op_assign(call, &Self::chomp_eq(&n.binary_operator_loc()), value)
            }
            Node::CallAndWriteNode { .. } => {
                let n = cast!(as_call_and_write_node);
                let receiver = self.visit_opt(n.receiver())?;
                let dot = Self::dot(n.call_operator_loc());
                let call = self.call_method(
                    receiver,
                    dot.as_deref(),
                    n.message_loc().map(|_| n.read_name().as_slice()),
                    Vec::new(),
                );
                let value = self.visit(&n.value())?;
                self.op_assign(call, &Self::chomp_eq(&n.operator_loc()), value)
            }
            Node::CallOrWriteNode { .. } => {
                let n = cast!(as_call_or_write_node);
                let receiver = self.visit_opt(n.receiver())?;
                let dot = Self::dot(n.call_operator_loc());
                let call = self.call_method(
                    receiver,
                    dot.as_deref(),
                    n.message_loc().map(|_| n.read_name().as_slice()),
                    Vec::new(),
                );
                let value = self.visit(&n.value())?;
                self.op_assign(call, &Self::chomp_eq(&n.operator_loc()), value)
            }
            Node::CallTargetNode { .. } => {
                let n = cast!(as_call_target_node);
                let receiver = self.visit(&n.receiver())?;
                let dot = slice(&n.call_operator_loc()).to_vec();
                self.attr_asgn(receiver, Some(&dot), slice(&n.message_loc()))
            }
            Node::CapturePatternNode { .. } => {
                let n = cast!(as_capture_pattern_node);
                let value = self.visit(&n.value())?;
                let target = self.visit(&n.target().as_node())?;
                Tree::new("match_as", vec![opt(value), opt(target)])
            }
            Node::CaseNode { .. } => {
                let n = cast!(as_case_node);
                let mut children = vec![opt(self.visit_opt(n.predicate())?)];
                children.extend(self.visit_all(&n.conditions())?.into_iter().map(kid));
                let else_body = match n.else_clause() {
                    Some(e) => self.statements(e.statements())?,
                    None => None,
                };
                children.push(opt(else_body));
                Tree::new("case", children)
            }
            Node::CaseMatchNode { .. } => {
                let n = cast!(as_case_match_node);
                let mut children = vec![opt(self.visit_opt(n.predicate())?)];
                children.extend(self.visit_all(&n.conditions())?.into_iter().map(kid));
                let else_body = match n.else_clause() {
                    Some(e) => match self.statements(e.statements())? {
                        Some(body) => Some(body),
                        None => Some(Tree::new("empty_else", Vec::new())),
                    },
                    None => None,
                };
                children.push(opt(else_body));
                Tree::new("case_match", children)
            }
            Node::ClassNode { .. } => {
                let n = cast!(as_class_node);
                let name = self.visit(&n.constant_path())?;
                let superclass = self.visit_opt(n.superclass())?;
                let body = self.with(Some(Vec::new()), None, None, |c| c.visit_opt(n.body()))?;
                Tree::new("class", vec![opt(name), opt(superclass), opt(body)])
            }
            Node::ModuleNode { .. } => {
                let n = cast!(as_module_node);
                let name = self.visit(&n.constant_path())?;
                let body = self.with(Some(Vec::new()), None, None, |c| c.visit_opt(n.body()))?;
                Tree::new("module", vec![opt(name), opt(body)])
            }
            Node::SingletonClassNode { .. } => {
                let n = cast!(as_singleton_class_node);
                let expr = self.visit(&n.expression())?;
                let body = self.with(Some(Vec::new()), None, None, |c| c.visit_opt(n.body()))?;
                Tree::new("sclass", vec![opt(expr), opt(body)])
            }
            Node::ClassVariableReadNode { .. } => self.named("cvar", slice(&node.location())),
            Node::ClassVariableTargetNode { .. } => self.named("cvasgn", slice(&node.location())),
            Node::ClassVariableWriteNode { .. } => {
                let n = cast!(as_class_variable_write_node);
                let value = self.visit(&n.value())?;
                self.assign(self.named("cvasgn", slice(&n.name_loc())), value)
            }
            Node::ClassVariableOperatorWriteNode { .. } => {
                let n = cast!(as_class_variable_operator_write_node);
                let value = self.visit(&n.value())?;
                self.op_assign(
                    self.named("cvasgn", slice(&n.name_loc())),
                    &Self::chomp_eq(&n.binary_operator_loc()),
                    value,
                )
            }
            Node::ClassVariableAndWriteNode { .. } => {
                let n = cast!(as_class_variable_and_write_node);
                let value = self.visit(&n.value())?;
                self.op_assign(
                    self.named("cvasgn", slice(&n.name_loc())),
                    &Self::chomp_eq(&n.operator_loc()),
                    value,
                )
            }
            Node::ClassVariableOrWriteNode { .. } => {
                let n = cast!(as_class_variable_or_write_node);
                let value = self.visit(&n.value())?;
                self.op_assign(
                    self.named("cvasgn", slice(&n.name_loc())),
                    &Self::chomp_eq(&n.operator_loc()),
                    value,
                )
            }
            Node::InstanceVariableReadNode { .. } => self.named("ivar", slice(&node.location())),
            Node::InstanceVariableTargetNode { .. } => {
                self.named("ivasgn", slice(&node.location()))
            }
            Node::InstanceVariableWriteNode { .. } => {
                let n = cast!(as_instance_variable_write_node);
                let value = self.visit(&n.value())?;
                self.assign(self.named("ivasgn", slice(&n.name_loc())), value)
            }
            Node::InstanceVariableOperatorWriteNode { .. } => {
                let n = cast!(as_instance_variable_operator_write_node);
                let value = self.visit(&n.value())?;
                self.op_assign(
                    self.named("ivasgn", slice(&n.name_loc())),
                    &Self::chomp_eq(&n.binary_operator_loc()),
                    value,
                )
            }
            Node::InstanceVariableAndWriteNode { .. } => {
                let n = cast!(as_instance_variable_and_write_node);
                let value = self.visit(&n.value())?;
                self.op_assign(
                    self.named("ivasgn", slice(&n.name_loc())),
                    &Self::chomp_eq(&n.operator_loc()),
                    value,
                )
            }
            Node::InstanceVariableOrWriteNode { .. } => {
                let n = cast!(as_instance_variable_or_write_node);
                let value = self.visit(&n.value())?;
                self.op_assign(
                    self.named("ivasgn", slice(&n.name_loc())),
                    &Self::chomp_eq(&n.operator_loc()),
                    value,
                )
            }
            Node::GlobalVariableReadNode { .. } => self.named("gvar", slice(&node.location())),
            Node::GlobalVariableTargetNode { .. } => self.named("gvasgn", slice(&node.location())),
            Node::GlobalVariableWriteNode { .. } => {
                let n = cast!(as_global_variable_write_node);
                let value = self.visit(&n.value())?;
                self.assign(self.named("gvasgn", slice(&n.name_loc())), value)
            }
            Node::GlobalVariableOperatorWriteNode { .. } => {
                let n = cast!(as_global_variable_operator_write_node);
                let value = self.visit(&n.value())?;
                self.op_assign(
                    self.named("gvasgn", slice(&n.name_loc())),
                    &Self::chomp_eq(&n.binary_operator_loc()),
                    value,
                )
            }
            Node::GlobalVariableAndWriteNode { .. } => {
                let n = cast!(as_global_variable_and_write_node);
                let value = self.visit(&n.value())?;
                self.op_assign(
                    self.named("gvasgn", slice(&n.name_loc())),
                    &Self::chomp_eq(&n.operator_loc()),
                    value,
                )
            }
            Node::GlobalVariableOrWriteNode { .. } => {
                let n = cast!(as_global_variable_or_write_node);
                let value = self.visit(&n.value())?;
                self.op_assign(
                    self.named("gvasgn", slice(&n.name_loc())),
                    &Self::chomp_eq(&n.operator_loc()),
                    value,
                )
            }
            Node::LocalVariableReadNode { .. } => {
                let n = cast!(as_local_variable_read_node);
                self.named("lvar", n.name().as_slice())
            }
            Node::ItLocalVariableReadNode { .. } => self.named("lvar", b"it"),
            Node::LocalVariableTargetNode { .. } => {
                let n = cast!(as_local_variable_target_node);
                if self.in_pattern {
                    self.match_var(n.name().as_slice())
                } else {
                    self.named("lvasgn", slice(&node.location()))
                }
            }
            Node::LocalVariableWriteNode { .. } => {
                let n = cast!(as_local_variable_write_node);
                let value = self.visit(&n.value())?;
                self.assign(self.named("lvasgn", slice(&n.name_loc())), value)
            }
            Node::LocalVariableOperatorWriteNode { .. } => {
                let n = cast!(as_local_variable_operator_write_node);
                let value = self.visit(&n.value())?;
                self.op_assign(
                    self.named("lvasgn", slice(&n.name_loc())),
                    &Self::chomp_eq(&n.binary_operator_loc()),
                    value,
                )
            }
            Node::LocalVariableAndWriteNode { .. } => {
                let n = cast!(as_local_variable_and_write_node);
                let value = self.visit(&n.value())?;
                self.op_assign(
                    self.named("lvasgn", slice(&n.name_loc())),
                    &Self::chomp_eq(&n.operator_loc()),
                    value,
                )
            }
            Node::LocalVariableOrWriteNode { .. } => {
                let n = cast!(as_local_variable_or_write_node);
                let value = self.visit(&n.value())?;
                self.op_assign(
                    self.named("lvasgn", slice(&n.name_loc())),
                    &Self::chomp_eq(&n.operator_loc()),
                    value,
                )
            }
            Node::ConstantReadNode { .. } => {
                let n = cast!(as_constant_read_node);
                Tree::new("const", vec![Child::Nil, sym(n.name().as_slice())])
            }
            Node::ConstantTargetNode { .. } => {
                let n = cast!(as_constant_target_node);
                Tree::new("casgn", vec![Child::Nil, sym(n.name().as_slice())])
            }
            Node::ConstantWriteNode { .. } => {
                let n = cast!(as_constant_write_node);
                let value = self.visit(&n.value())?;
                self.assign(
                    Tree::new("casgn", vec![Child::Nil, sym(n.name().as_slice())]),
                    value,
                )
            }
            Node::ConstantOperatorWriteNode { .. } => {
                let n = cast!(as_constant_operator_write_node);
                let value = self.visit(&n.value())?;
                self.op_assign(
                    Tree::new("casgn", vec![Child::Nil, sym(n.name().as_slice())]),
                    &Self::chomp_eq(&n.binary_operator_loc()),
                    value,
                )
            }
            Node::ConstantAndWriteNode { .. } => {
                let n = cast!(as_constant_and_write_node);
                let value = self.visit(&n.value())?;
                self.op_assign(
                    Tree::new("casgn", vec![Child::Nil, sym(n.name().as_slice())]),
                    &Self::chomp_eq(&n.operator_loc()),
                    value,
                )
            }
            Node::ConstantOrWriteNode { .. } => {
                let n = cast!(as_constant_or_write_node);
                let value = self.visit(&n.value())?;
                self.op_assign(
                    Tree::new("casgn", vec![Child::Nil, sym(n.name().as_slice())]),
                    &Self::chomp_eq(&n.operator_loc()),
                    value,
                )
            }
            Node::ConstantPathNode { .. } => {
                let n = cast!(as_constant_path_node);
                let name = n.name().map(|c| c.as_slice().to_vec()).unwrap_or_default();
                match n.parent() {
                    None => Tree::new(
                        "const",
                        vec![kid(Tree::new("cbase", Vec::new())), Child::Sym(name)],
                    ),
                    Some(parent) => {
                        Tree::new("const", vec![opt(self.visit(&parent)?), Child::Sym(name)])
                    }
                }
            }
            Node::ConstantPathTargetNode { .. } => {
                let n = cast!(as_constant_path_target_node);
                let name = n.name().map(|c| c.as_slice().to_vec()).unwrap_or_default();
                let scope = match n.parent() {
                    None => kid(Tree::new("cbase", Vec::new())),
                    Some(parent) => opt(self.visit(&parent)?),
                };
                Tree::new("casgn", vec![scope, Child::Sym(name)])
            }
            Node::ConstantPathWriteNode { .. } => {
                let n = cast!(as_constant_path_write_node);
                let target = self.must(&n.target().as_node())?;
                let value = self.visit(&n.value())?;
                self.assign(self.assignable(target), value)
            }
            Node::ConstantPathOperatorWriteNode { .. } => {
                let n = cast!(as_constant_path_operator_write_node);
                let target = self.must(&n.target().as_node())?;
                let value = self.visit(&n.value())?;
                self.op_assign(
                    self.assignable(target),
                    &Self::chomp_eq(&n.binary_operator_loc()),
                    value,
                )
            }
            Node::ConstantPathAndWriteNode { .. } => {
                let n = cast!(as_constant_path_and_write_node);
                let target = self.must(&n.target().as_node())?;
                let value = self.visit(&n.value())?;
                self.op_assign(
                    self.assignable(target),
                    &Self::chomp_eq(&n.operator_loc()),
                    value,
                )
            }
            Node::ConstantPathOrWriteNode { .. } => {
                let n = cast!(as_constant_path_or_write_node);
                let target = self.must(&n.target().as_node())?;
                let value = self.visit(&n.value())?;
                self.op_assign(
                    self.assignable(target),
                    &Self::chomp_eq(&n.operator_loc()),
                    value,
                )
            }
            Node::DefNode { .. } => {
                let n = cast!(as_def_node);
                let args = match n.parameters() {
                    Some(p) => self.parameters(&p)?,
                    None => Vec::new(),
                };
                let args = self.args(args);
                let forwarding = Self::find_forwarding(n.parameters().as_ref());
                let body = self.with(Some(forwarding), None, None, |c| c.visit_opt(n.body()))?;
                let name = sym(slice(&n.name_loc()));
                match n.receiver() {
                    Some(receiver) => {
                        let definee = match receiver.as_parentheses_node() {
                            Some(p) => self.visit_opt(p.body())?,
                            None => self.visit(&receiver)?,
                        };
                        Tree::new("defs", vec![opt(definee), name, kid(args), opt(body)])
                    }
                    None => Tree::new("def", vec![name, kid(args), opt(body)]),
                }
            }
            Node::DefinedNode { .. } => {
                let n = cast!(as_defined_node);
                let value = self.visit(&n.value())?;
                let newline = n.lparen_loc().is_some_and(|lparen| {
                    let start = n.keyword_loc().start() as usize;
                    self.source[start..lparen.end() as usize].contains(&b'\n')
                });
                if newline {
                    let begun = self.begin(value);
                    self.keyword_cmd("defined?", vec![begun])
                } else {
                    self.keyword_cmd("defined?", value.into_iter().collect())
                }
            }
            Node::ElseNode { .. } => {
                let n = cast!(as_else_node);
                return self.statements(n.statements());
            }
            Node::EmbeddedStatementsNode { .. } => {
                let n = cast!(as_embedded_statements_node);
                let body = self.statements(n.statements())?;
                self.begin(body)
            }
            Node::EmbeddedVariableNode { .. } => {
                let n = cast!(as_embedded_variable_node);
                return self.visit(&n.variable());
            }
            Node::EnsureNode { .. } => {
                return Err("Cannot directly compile ensure nodes".to_string())
            }
            Node::FalseNode { .. } => Tree::new("false", Vec::new()),
            Node::TrueNode { .. } => Tree::new("true", Vec::new()),
            Node::NilNode { .. } => Tree::new("nil", Vec::new()),
            Node::SelfNode { .. } => Tree::new("self", Vec::new()),
            Node::FindPatternNode { .. } => {
                let n = cast!(as_find_pattern_node);
                let mut elements = vec![n.left().as_node()];
                elements.extend(n.requireds().iter());
                elements.push(n.right().as_node());
                let visited = self.visit_nodes(&elements)?;
                let pattern = Tree::new("find_pattern", visited.into_iter().map(kid).collect());
                match n.constant() {
                    Some(constant) => Tree::new(
                        "const_pattern",
                        vec![opt(self.visit(&constant)?), kid(pattern)],
                    ),
                    None => pattern,
                }
            }
            Node::FloatNode { .. }
            | Node::IntegerNode { .. }
            | Node::RationalNode { .. }
            | Node::ImaginaryNode { .. } => self.numeric(node, false)?,
            Node::ForNode { .. } => {
                let n = cast!(as_for_node);
                let index = self.visit(&n.index())?;
                let collection = self.visit(&n.collection())?;
                let body = self.statements(n.statements())?;
                Tree::new("for", vec![opt(index), opt(collection), opt(body)])
            }
            Node::ForwardingArgumentsNode { .. } => Tree::new("forwarded_args", Vec::new()),
            Node::ForwardingParameterNode { .. } => Tree::new("forward_arg", Vec::new()),
            Node::ForwardingSuperNode { .. } => {
                let n = cast!(as_forwarding_super_node);
                let call = self.keyword_cmd("zsuper", Vec::new());
                return self
                    .visit_block(call, n.block().map(|b| b.as_node()))
                    .map(Some);
            }
            Node::HashNode { .. } => {
                let n = cast!(as_hash_node);
                let pairs = self.visit_all(&n.elements())?;
                self.hash(pairs, true)
            }
            Node::KeywordHashNode { .. } => {
                let n = cast!(as_keyword_hash_node);
                let pairs = self.visit_all(&n.elements())?;
                self.hash(pairs, false)
            }
            Node::HashPatternNode { .. } => {
                let n = cast!(as_hash_pattern_node);
                let mut elements: Vec<Node<'_>> = n.elements().iter().collect();
                elements.extend(n.rest());
                let visited = self.visit_nodes(&elements)?;
                let pattern = Tree::new("hash_pattern", visited.into_iter().map(kid).collect());
                match n.constant() {
                    Some(constant) => Tree::new(
                        "const_pattern",
                        vec![opt(self.visit(&constant)?), kid(pattern)],
                    ),
                    None => pattern,
                }
            }
            Node::IfNode { .. } => {
                let n = cast!(as_if_node);
                let predicate = self.must(&n.predicate())?;
                let statements = self.statements(n.statements())?;
                let subsequent = self.visit_opt(n.subsequent())?;
                self.condition(predicate, statements, subsequent)
            }
            Node::UnlessNode { .. } => {
                let n = cast!(as_unless_node);
                let predicate = self.must(&n.predicate())?;
                let statements = self.statements(n.statements())?;
                let else_body = match n.else_clause() {
                    Some(e) => self.statements(e.statements())?,
                    None => None,
                };
                self.condition(predicate, else_body, statements)
            }
            Node::ImplicitNode { .. } => {
                return Err("Cannot directly compile implicit nodes".to_string())
            }
            Node::ImplicitRestNode { .. } => {
                return Err("Cannot compile implicit rest nodes".to_string())
            }
            Node::InNode { .. } => {
                let n = cast!(as_in_node);
                let pattern_node = n.pattern();
                let (pattern, guard) = if let Some(i) = pattern_node.as_if_node() {
                    let pattern =
                        self.with(None, None, Some(true), |c| c.statements(i.statements()))?;
                    let guard = Tree::new("if_guard", vec![opt(self.visit(&i.predicate())?)]);
                    (pattern, Some(guard))
                } else if let Some(u) = pattern_node.as_unless_node() {
                    let pattern =
                        self.with(None, None, Some(true), |c| c.statements(u.statements()))?;
                    let guard = Tree::new("unless_guard", vec![opt(self.visit(&u.predicate())?)]);
                    (pattern, Some(guard))
                } else {
                    (self.within_pattern(&pattern_node)?, None)
                };
                let body = self.statements(n.statements())?;
                Tree::new("in_pattern", vec![opt(pattern), opt(guard), opt(body)])
            }
            Node::IndexOperatorWriteNode { .. } => {
                let n = cast!(as_index_operator_write_node);
                let receiver = self.visit_opt(n.receiver())?;
                let mut args = self.arguments(n.arguments())?;
                args.extend(self.visit_opt(n.block().map(|b| b.as_node()))?);
                let lhs = self.index(receiver, args, false);
                let value = self.visit(&n.value())?;
                self.op_assign(lhs, &Self::chomp_eq(&n.binary_operator_loc()), value)
            }
            Node::IndexAndWriteNode { .. } => {
                let n = cast!(as_index_and_write_node);
                let receiver = self.visit_opt(n.receiver())?;
                let mut args = self.arguments(n.arguments())?;
                args.extend(self.visit_opt(n.block().map(|b| b.as_node()))?);
                let lhs = self.index(receiver, args, false);
                let value = self.visit(&n.value())?;
                self.op_assign(lhs, &Self::chomp_eq(&n.operator_loc()), value)
            }
            Node::IndexOrWriteNode { .. } => {
                let n = cast!(as_index_or_write_node);
                let receiver = self.visit_opt(n.receiver())?;
                let mut args = self.arguments(n.arguments())?;
                args.extend(self.visit_opt(n.block().map(|b| b.as_node()))?);
                let lhs = self.index(receiver, args, false);
                let value = self.visit(&n.value())?;
                self.op_assign(lhs, &Self::chomp_eq(&n.operator_loc()), value)
            }
            Node::IndexTargetNode { .. } => {
                let n = cast!(as_index_target_node);
                let receiver = self.visit(&n.receiver())?;
                let args = self.arguments(n.arguments())?;
                self.index(receiver, args, true)
            }
            Node::InterpolatedRegularExpressionNode { .. } => {
                let n = cast!(as_interpolated_regular_expression_node);
                let opening = slice(&n.opening_loc()).to_vec();
                let parts = self.string_nodes_from_interpolation(&n.parts(), Some(&opening))?;
                self.regexp_compose(parts, &slice(&n.closing_loc())[1..])
            }
            Node::InterpolatedMatchLastLineNode { .. } => {
                let n = cast!(as_interpolated_match_last_line_node);
                let opening = slice(&n.opening_loc()).to_vec();
                let parts = self.string_nodes_from_interpolation(&n.parts(), Some(&opening))?;
                self.regexp_compose(parts, &slice(&n.closing_loc())[1..])
            }
            Node::InterpolatedStringNode { .. } => {
                let n = cast!(as_interpolated_string_node);
                let opening = n.opening_loc().map(|l| slice(&l).to_vec());
                if opening.as_deref().is_some_and(|o| o.starts_with(b"<<")) {
                    let opening = opening.expect("opening");
                    let parts = self.heredoc_parts(node);
                    let children = self.heredoc(&opening, parts)?;
                    self.string_compose(true, children)
                } else {
                    let parts =
                        self.string_nodes_from_interpolation(&n.parts(), opening.as_deref())?;
                    self.string_compose(
                        n.opening_loc().is_some() || n.closing_loc().is_some(),
                        parts,
                    )
                }
            }
            Node::InterpolatedSymbolNode { .. } => {
                let n = cast!(as_interpolated_symbol_node);
                let opening = n.opening_loc().map(|l| slice(&l).to_vec());
                let parts = self.string_nodes_from_interpolation(&n.parts(), opening.as_deref())?;
                self.symbol_compose(parts)
            }
            Node::InterpolatedXStringNode { .. } => {
                let n = cast!(as_interpolated_x_string_node);
                let opening = slice(&n.opening_loc()).to_vec();
                let parts = if opening.starts_with(b"<<") {
                    let parts = self.heredoc_parts(node);
                    self.heredoc(&opening, parts)?
                } else {
                    self.string_nodes_from_interpolation(&n.parts(), Some(&opening))?
                };
                Tree::new("xstr", parts.into_iter().map(kid).collect())
            }
            Node::ItParametersNode { .. } => Tree::new("itarg", vec![sym(b"it")]),
            Node::KeywordRestParameterNode { .. } => {
                let n = cast!(as_keyword_rest_parameter_node);
                match n.name() {
                    Some(name) => self.named("kwrestarg", name.as_slice()),
                    None => Tree::new("kwrestarg", Vec::new()),
                }
            }
            Node::LambdaNode { .. } => {
                let n = cast!(as_lambda_node);
                let args = match n.parameters() {
                    None => self.args(Vec::new()),
                    Some(p)
                        if p.as_numbered_parameters_node().is_some()
                            || p.as_it_parameters_node().is_some() =>
                    {
                        self.must(&p)?
                    }
                    Some(p) => {
                        let p = p.as_block_parameters_node().ok_or("lambda parameters")?;
                        let mut list = match p.parameters() {
                            Some(params) => self.parameters(&params)?,
                            None => Vec::new(),
                        };
                        list.extend(self.visit_all(&p.locals())?);
                        self.args(list)
                    }
                };
                let body = self.visit_opt(n.body())?;
                self.block(Tree::new("lambda", Vec::new()), args, body)
            }
            Node::MatchPredicateNode { .. } => {
                let n = cast!(as_match_predicate_node);
                let value = self.visit(&n.value())?;
                let pattern = self.within_pattern(&n.pattern())?;
                Tree::new("match_pattern_p", vec![opt(value), opt(pattern)])
            }
            Node::MatchRequiredNode { .. } => {
                let n = cast!(as_match_required_node);
                let value = self.visit(&n.value())?;
                let pattern = self.within_pattern(&n.pattern())?;
                Tree::new("match_pattern", vec![opt(value), opt(pattern)])
            }
            Node::MatchWriteNode { .. } => {
                let n = cast!(as_match_write_node);
                let call = n.call();
                let receiver = self.visit_opt(call.receiver())?;
                let arg = match call.arguments() {
                    Some(args) => self.visit_opt(args.arguments().iter().next())?,
                    None => None,
                };
                Tree::new("match_with_lvasgn", vec![opt(receiver), opt(arg)])
            }
            Node::MultiTargetNode { .. } => {
                let n = cast!(as_multi_target_node);
                let elements = Self::multi_target_elements(n.lefts(), n.rest(), n.rights());
                let visited = self.visit_nodes(&elements)?;
                Tree::new("mlhs", visited.into_iter().map(kid).collect())
            }
            Node::MultiWriteNode { .. } => {
                let n = cast!(as_multi_write_node);
                let mut elements = Self::multi_target_elements(n.lefts(), n.rest(), n.rights());
                if elements.len() == 1 && n.rest().is_none() {
                    if let Some(inner) = elements[0].as_multi_target_node() {
                        elements = Self::multi_target_elements(
                            inner.lefts(),
                            inner.rest(),
                            inner.rights(),
                        );
                    }
                }
                let visited = self.visit_nodes(&elements)?;
                let lhs = Tree::new("mlhs", visited.into_iter().map(kid).collect());
                let value = self.visit(&n.value())?;
                Tree::new("masgn", vec![kid(lhs), opt(value)])
            }
            Node::NoKeywordsParameterNode { .. } => {
                if self.in_pattern {
                    Tree::new("match_nil_pattern", Vec::new())
                } else {
                    Tree::new("kwnilarg", Vec::new())
                }
            }
            Node::NumberedParametersNode { .. } => {
                let n = cast!(as_numbered_parameters_node);
                Tree::new("numargs", vec![Child::Int(n.maximum().to_string())])
            }
            Node::NumberedReferenceReadNode { .. } => {
                let n = cast!(as_numbered_reference_read_node);
                Tree::new("nth_ref", vec![Child::Int(n.number().to_string())])
            }
            Node::OptionalKeywordParameterNode { .. } => {
                let n = cast!(as_optional_keyword_parameter_node);
                let value = self.visit(&n.value())?;
                Tree::new("kwoptarg", vec![sym(n.name().as_slice()), opt(value)])
            }
            Node::OptionalParameterNode { .. } => {
                let n = cast!(as_optional_parameter_node);
                let value = self.visit(&n.value())?;
                Tree::new("optarg", vec![sym(slice(&n.name_loc())), opt(value)])
            }
            Node::ParametersNode { .. } => {
                let n = cast!(as_parameters_node);
                let list = self.parameters(&n)?;
                return Err(format!("parameters outside a definition ({})", list.len()));
            }
            Node::ParenthesesNode { .. } => {
                let n = cast!(as_parentheses_node);
                let body = self.visit_opt(n.body())?;
                self.begin(body)
            }
            Node::PinnedExpressionNode { .. } => {
                let n = cast!(as_pinned_expression_node);
                let parts = self.with(None, None, Some(false), |c| c.visit(&n.expression()))?;
                let expression = self.begin(parts);
                Tree::new("pin", vec![kid(expression)])
            }
            Node::PinnedVariableNode { .. } => {
                let n = cast!(as_pinned_variable_node);
                Tree::new("pin", vec![opt(self.visit(&n.variable())?)])
            }
            Node::PostExecutionNode { .. } => {
                let n = cast!(as_post_execution_node);
                Tree::new("postexe", vec![opt(self.statements(n.statements())?)])
            }
            Node::PreExecutionNode { .. } => {
                let n = cast!(as_pre_execution_node);
                Tree::new("preexe", vec![opt(self.statements(n.statements())?)])
            }
            Node::ProgramNode { .. } => {
                let n = cast!(as_program_node);
                return self.visit(&n.statements().as_node());
            }
            Node::RangeNode { .. } | Node::FlipFlopNode { .. } => {
                let (left, right, exclusive) = if let Some(r) = node.as_range_node() {
                    (r.left(), r.right(), r.is_exclude_end())
                } else {
                    let f = cast!(as_flip_flop_node);
                    (f.left(), f.right(), f.is_exclude_end())
                };
                let left = self.visit_opt(left)?;
                let right = self.visit_opt(right)?;
                Tree::new(
                    if exclusive { "erange" } else { "irange" },
                    vec![opt(left), opt(right)],
                )
            }
            Node::RedoNode { .. } => self.keyword_cmd("redo", Vec::new()),
            Node::RetryNode { .. } => self.keyword_cmd("retry", Vec::new()),
            Node::RegularExpressionNode { .. } | Node::MatchLastLineNode { .. } => {
                let (opening, content, closing, unescaped) =
                    if let Some(r) = node.as_regular_expression_node() {
                        (
                            r.opening_loc(),
                            r.content_loc(),
                            r.closing_loc(),
                            r.unescaped().to_vec(),
                        )
                    } else {
                        let m = cast!(as_match_last_line_node);
                        (
                            m.opening_loc(),
                            m.content_loc(),
                            m.closing_loc(),
                            m.unescaped().to_vec(),
                        )
                    };
                let content = slice(&content);
                let parts = if content.is_empty() {
                    Vec::new()
                } else {
                    self.string_part(&unescaped, content, Some(slice(&opening)))
                };
                self.regexp_compose(parts, &slice(&closing)[1..])
            }
            Node::RequiredKeywordParameterNode { .. } => {
                let n = cast!(as_required_keyword_parameter_node);
                self.named("kwarg", n.name().as_slice())
            }
            Node::RequiredParameterNode { .. } => self.named("arg", slice(&node.location())),
            Node::RescueModifierNode { .. } => {
                let n = cast!(as_rescue_modifier_node);
                let expression = self.visit(&n.expression())?;
                let rescue = self.visit(&n.rescue_expression())?;
                let resbody = Tree::new("resbody", vec![Child::Nil, Child::Nil, opt(rescue)]);
                return Ok(self.begin_body(expression, vec![resbody], false, None, false, None));
            }
            Node::RescueNode { .. } => {
                return Err("Cannot directly compile rescue nodes".to_string())
            }
            Node::RestParameterNode { .. } => {
                let n = cast!(as_rest_parameter_node);
                match n.name() {
                    Some(name) => self.named("restarg", name.as_slice()),
                    None => Tree::new("restarg", Vec::new()),
                }
            }
            Node::ShareableConstantNode { .. } => {
                let n = cast!(as_shareable_constant_node);
                return self.visit(&n.write());
            }
            Node::SourceEncodingNode { .. } => Tree::new(
                "const",
                vec![
                    kid(Tree::new("const", vec![Child::Nil, sym(b"Encoding")])),
                    sym(b"UTF_8"),
                ],
            ),
            Node::SourceFileNode { .. } => self.str(self.path.as_bytes()),
            Node::SourceLineNode { .. } => Tree::new(
                "int",
                vec![Child::Int(
                    self.line_of(node.location().start()).to_string(),
                )],
            ),
            Node::SplatNode { .. } => {
                let n = cast!(as_splat_node);
                if n.expression().is_none() && self.forwarding.contains(&"*") {
                    Tree::new("forwarded_restarg", Vec::new())
                } else if self.in_destructure {
                    match n.expression() {
                        Some(e) => self.named("restarg", slice(&e.location())),
                        None => Tree::new("restarg", Vec::new()),
                    }
                } else if self.in_pattern {
                    self.match_rest(n.expression().map(|e| slice(&e.location()).to_vec()))
                } else {
                    Tree::new(
                        "splat",
                        self.visit_opt(n.expression())?
                            .into_iter()
                            .map(kid)
                            .collect(),
                    )
                }
            }
            Node::StatementsNode { .. } => {
                let n = cast!(as_statements_node);
                let body = self.visit_all(&n.body())?;
                return Ok(self.compstmt(body));
            }
            Node::StringNode { .. } => {
                let n = cast!(as_string_node);
                let opening = n.opening_loc().map(|l| slice(&l).to_vec());
                if opening.as_deref().is_some_and(|o| o.starts_with(b"<<")) {
                    let opening = opening.expect("opening");
                    let parts = self.heredoc_parts(node);
                    let children = self.heredoc(&opening, parts)?;
                    self.string_compose(true, children)
                } else if opening.as_deref() == Some(b"?") {
                    self.str(n.unescaped())
                } else if opening.as_deref().is_some_and(|o| o.starts_with(b"%"))
                    && n.unescaped().is_empty()
                {
                    self.string_compose(true, Vec::new())
                } else {
                    let content = slice(&n.content_loc());
                    let parts = self.string_part(n.unescaped(), content, opening.as_deref());
                    self.string_compose(
                        n.opening_loc().is_some() || n.closing_loc().is_some(),
                        parts,
                    )
                }
            }
            Node::SuperNode { .. } => {
                let n = cast!(as_super_node);
                let mut args = self.arguments(n.arguments())?;
                let mut block = n.block();
                if let Some(b) = &block {
                    if b.as_block_argument_node().is_some() {
                        args.extend(self.visit(b)?);
                        block = None;
                    }
                }
                let call = self.keyword_cmd("super", args);
                return self.visit_block(call, block).map(Some);
            }
            Node::SymbolNode { .. } => {
                let n = cast!(as_symbol_node);
                if n.closing_loc().is_none() {
                    self.named("sym", n.unescaped())
                } else {
                    let value = slice(&n.content_loc()).to_vec();
                    let opening = n.opening_loc().map(|l| slice(&l).to_vec());
                    let parts = if value.is_empty() {
                        Vec::new()
                    } else {
                        self.string_part(n.unescaped(), &value, opening.as_deref())
                    };
                    self.symbol_compose(parts)
                }
            }
            Node::UndefNode { .. } => {
                let n = cast!(as_undef_node);
                let names = self.visit_all(&n.names())?;
                Tree::new("undef", names.into_iter().map(kid).collect())
            }
            Node::UntilNode { .. } | Node::WhileNode { .. } => {
                let (kind, predicate, statements, modifier) = if let Some(u) = node.as_until_node()
                {
                    (
                        "until",
                        u.predicate(),
                        u.statements(),
                        u.location().start() != u.until_keyword_loc().start(),
                    )
                } else {
                    let w = cast!(as_while_node);
                    (
                        "while",
                        w.predicate(),
                        w.statements(),
                        w.location().start() != w.while_keyword_loc().start(),
                    )
                };
                let predicate = self.must(&predicate)?;
                let body = self.statements(statements)?;
                let kind = if modifier && body.as_ref().is_some_and(|b| b.kind == "kwbegin") {
                    if kind == "until" {
                        "until_post"
                    } else {
                        "while_post"
                    }
                } else {
                    kind
                };
                Tree::new(kind, vec![kid(self.check_condition(predicate)), opt(body)])
            }
            Node::WhenNode { .. } => {
                let n = cast!(as_when_node);
                let mut children: Vec<Child> = self
                    .visit_all(&n.conditions())?
                    .into_iter()
                    .map(kid)
                    .collect();
                children.push(opt(self.statements(n.statements())?));
                Tree::new("when", children)
            }
            Node::XStringNode { .. } => {
                let n = cast!(as_x_string_node);
                let opening = slice(&n.opening_loc()).to_vec();
                let parts = if opening.starts_with(b"<<") {
                    let parts = self.heredoc_parts(node);
                    self.heredoc(&opening, parts)?
                } else {
                    let content = slice(&n.content_loc());
                    if content.is_empty() {
                        Vec::new()
                    } else {
                        self.string_part(n.unescaped(), content, Some(&opening))
                    }
                };
                Tree::new("xstr", parts.into_iter().map(kid).collect())
            }
            Node::YieldNode { .. } => {
                let n = cast!(as_yield_node);
                let args = self.arguments(n.arguments())?;
                self.keyword_cmd("yield", args)
            }
            _ => return Err("unsupported node".to_string()),
        };
        Ok(Some(tree))
    }

    fn arguments(&mut self, arguments: Option<ruby_prism::ArgumentsNode<'_>>) -> Res<Vec<Tree>> {
        match arguments {
            Some(a) => self.visit_all(&a.arguments()),
            None => Ok(Vec::new()),
        }
    }

    fn match_rest(&self, name: Option<Vec<u8>>) -> Tree {
        match name {
            None => Tree::new("match_rest", Vec::new()),
            Some(name) => Tree::new("match_rest", vec![kid(self.match_var(&name))]),
        }
    }

    fn match_var_from_str(&self, strings: Vec<Tree>) -> Res<Tree> {
        let first = strings.into_iter().next().ok_or("empty pattern key")?;
        match first.kind {
            "str" => match first.children.first() {
                Some(Child::Str(name)) => Ok(self.match_var(name)),
                _ => Err("pattern key".to_string()),
            },
            "begin" => {
                let inner: Vec<Tree> = first
                    .children
                    .into_iter()
                    .filter_map(|c| match c {
                        Child::Node(t) => Some(t),
                        _ => None,
                    })
                    .collect();
                self.match_var_from_str(inner)
            }
            _ => Err("pattern key".to_string()),
        }
    }

    fn call(&mut self, node: &Node<'_>) -> Res<Tree> {
        let n = node.as_call_node().expect("call");
        let name = n.name().as_slice();
        let mut arguments: Vec<Node<'_>> = n
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        let mut block = n.block();
        if block
            .as_ref()
            .is_some_and(|b| b.as_block_argument_node().is_some())
        {
            arguments.push(block.take().expect("block"));
        }
        if n.call_operator_loc().is_none() {
            match name {
                b"-@" => {
                    if let Some(receiver) = n.receiver() {
                        if receiver.as_integer_node().is_some()
                            || receiver.as_float_node().is_some()
                            || receiver.as_rational_node().is_some()
                            || receiver.as_imaginary_node().is_some()
                        {
                            return self.numeric(&receiver, true);
                        }
                    }
                }
                b"!" => {
                    let receiver = self.visit_opt(n.receiver())?;
                    let call = match receiver {
                        None => Tree::new(
                            "send",
                            vec![node_of(Tree::new("begin", Vec::new())), sym(b"!")],
                        ),
                        Some(r) => {
                            Tree::new("send", vec![node_of(self.check_condition(r)), sym(b"!")])
                        }
                    };
                    return self.visit_block(call, block);
                }
                b"=~" => {
                    if let Some(receiver) = n.receiver() {
                        if receiver.as_regular_expression_node().is_some() {
                            let regexp = self.visit(&receiver)?;
                            let arg = self.visit_opt(
                                n.arguments().and_then(|a| a.arguments().iter().next()),
                            )?;
                            return Ok(Tree::new("match_with_lvasgn", vec![opt(regexp), opt(arg)]));
                        }
                    }
                }
                b"[]" => {
                    let receiver = self.visit_opt(n.receiver())?;
                    let args = self.visit_nodes(&arguments)?;
                    let call = self.index(receiver, args, false);
                    return self.visit_block(call, block);
                }
                b"[]=" => {
                    let message = n
                        .message_loc()
                        .map(|l| slice(&l).to_vec())
                        .unwrap_or_default();
                    if message != b"[]="
                        && n.arguments().is_some()
                        && block.is_none()
                        && !n.is_safe_navigation()
                    {
                        let mut index_args: Vec<Node<'_>> = n
                            .arguments()
                            .expect("arguments")
                            .arguments()
                            .iter()
                            .collect();
                        let last = index_args.pop().expect("value");
                        index_args.extend(n.block());
                        let receiver = self.visit_opt(n.receiver())?;
                        let args = self.visit_nodes(&index_args)?;
                        let target = self.index(receiver, args, true);
                        let value = self.visit(&last)?;
                        let assigned = self.assign(target, value);
                        return self.visit_block(assigned, None);
                    }
                }
                _ => {}
            }
        }
        let message = n.message_loc();
        let dot = Self::dot(n.call_operator_loc());
        let receiver = self.visit_opt(n.receiver())?;
        let call = if name.ends_with(b"=")
            && !message.as_ref().is_some_and(|m| slice(m).ends_with(b"="))
            && n.arguments().is_some()
            && block.is_none()
        {
            let message = message.ok_or("attribute write without a name")?;
            let target = self.attr_asgn(receiver, dot.as_deref(), slice(&message));
            let last = n
                .arguments()
                .expect("arguments")
                .arguments()
                .iter()
                .last()
                .ok_or("value")?;
            let value = self.visit(&last)?;
            self.assign(target, value)
        } else {
            let args = self.visit_nodes(&arguments)?;
            self.call_method(receiver, dot.as_deref(), message.map(|_| name), args)
        };
        self.visit_block(call, block)
    }
}

fn node_of(tree: Tree) -> Child {
    Child::Node(tree)
}

pub enum HeredocPart<'p> {
    Text {
        unescaped: Vec<u8>,
        content: Vec<u8>,
    },
    Node(Node<'p>),
}

fn procarg0(parameters: &ruby_prism::ParametersNode<'_>) -> bool {
    parameters.requireds().iter().count() == 1
        && parameters.optionals().iter().count() == 0
        && parameters.rest().is_none()
        && parameters.posts().iter().count() == 0
        && parameters.keywords().iter().count() == 0
        && parameters.keyword_rest().is_none()
        && parameters.block().is_none()
}

fn local_name(node: &Node<'_>) -> Option<Vec<u8>> {
    if let Some(n) = node.as_local_variable_read_node() {
        return Some(n.name().as_slice().to_vec());
    }
    None
}

/// `escaped_line.scan(/(\\*)n/).count { |(b)| b.length.odd? }`: the `\n`
/// escapes in a line.
fn escaped_newlines(line: &[u8]) -> usize {
    let mut count = 0;
    for (index, &byte) in line.iter().enumerate() {
        if byte == b'n' {
            let backslashes = line[..index]
                .iter()
                .rev()
                .take_while(|&&b| b == b'\\')
                .count();
            if backslashes % 2 == 1 {
                count += 1;
            }
        }
    }
    count
}

fn decimal(digits: &[u32]) -> String {
    let mut words: Vec<u32> = digits.to_vec();
    if words.iter().all(|&w| w == 0) {
        return "0".to_string();
    }
    let mut out = Vec::new();
    while words.iter().any(|&w| w != 0) {
        let mut remainder: u64 = 0;
        for word in words.iter_mut().rev() {
            let value = (remainder << 32) | u64::from(*word);
            *word = (value / 10) as u32;
            remainder = value % 10;
        }
        out.push(b'0' + remainder as u8);
    }
    out.reverse();
    String::from_utf8(out).expect("digits")
}

fn to_u128(digits: &[u32]) -> u128 {
    digits
        .iter()
        .rev()
        .fold(0u128, |acc, &w| (acc << 32) | u128::from(w))
}

fn reduce(numerator: u128, denominator: u128) -> (u128, u128) {
    let (mut a, mut b) = (numerator, denominator);
    while b != 0 {
        (a, b) = (b, a % b);
    }
    if a == 0 {
        return (numerator, denominator);
    }
    (numerator / a, denominator / a)
}

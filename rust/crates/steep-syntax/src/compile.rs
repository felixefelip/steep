//! `Prism::Translation::Parser::Compiler`: each Prism node handed to the
//! builder with the tokens the Ruby compiler hands it.

use ruby_prism::{Location, Node, NodeList};

use crate::builder::{Builder, Range, Tok, Token};
use crate::tree::{Child, Tree};

type Res<T> = Result<T, String>;

pub struct Compiler<'a> {
    b: Builder<'a>,
    source: &'a [u8],
    forwarding: Vec<&'static str>,
    in_destructure: bool,
    in_pattern: bool,
}

fn slice<'p>(location: &Location<'p>) -> &'p [u8] {
    location.as_slice()
}

fn srange(location: &Location<'_>) -> Range {
    Range::new(location.start(), location.end())
}

/// `token(location)`.
fn token(location: Option<Location<'_>>) -> Tok {
    location.map(|l| Token {
        value: slice(&l).to_vec(),
        range: srange(&l),
    })
}

fn tok(value: &[u8], range: Range) -> Tok {
    Some(Token {
        value: value.to_vec(),
        range,
    })
}

/// `[location.slice.chomp("="), srange(location)]`.
fn chomp_eq(location: &Location<'_>) -> Tok {
    let text = slice(location);
    tok(text.strip_suffix(b"=").unwrap_or(text), srange(location))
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

/// The backslashes right before a line's trailing `\r?\n` (`\n` alone when
/// `allow_cr` is false), or `None` for a line without one.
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

/// The `\n` escapes in a line: `line.scan(/(\\*)n/)` with an odd run.
fn escaped_newlines(line: &[u8]) -> usize {
    let mut count = 0;
    let mut index = 0;
    while index < line.len() {
        let start = index;
        while index < line.len() && line[index] == b'\\' {
            index += 1;
        }
        if index < line.len() && line[index] == b'n' {
            if (index - start) % 2 == 1 {
                count += 1;
            }
            index += 1;
        } else if index == start {
            index += 1;
        }
    }
    count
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

/// A heredoc's part: text the compiler splits into lines itself, or a node
/// it visits.
enum Part<'p> {
    Text {
        unescaped: Vec<u8>,
        content: Vec<u8>,
        start: u32,
    },
    Node(Node<'p>),
}

#[derive(Clone, Copy)]
enum Composed {
    Str,
    XStr,
}

impl<'a> Compiler<'a> {
    pub fn new(source: &'a [u8], path: &'a str) -> Compiler<'a> {
        Compiler {
            b: Builder { path, source },
            source,
            forwarding: Vec::new(),
            in_destructure: false,
            in_pattern: false,
        }
    }

    /// `copy_compiler`: `body` run with some of the compiler's state replaced.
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

    /// `srange_semicolon`: the `;` between `start` and `end`, after blanks.
    fn semicolon(&self, start: u32, end: u32) -> Tok {
        let text = self.source.get(start as usize..end as usize)?;
        let blanks = text.iter().take_while(|b| b.is_ascii_whitespace()).count();
        if text.get(blanks) != Some(&b';') {
            return None;
        }
        let last = start + blanks as u32 + 1;
        tok(b";", Range::new(last - 1, last))
    }

    pub fn visit_opt(&mut self, node: Option<Node<'_>>) -> Res<Option<Tree>> {
        match node {
            Some(node) => self.visit(&node),
            None => Ok(None),
        }
    }

    fn visit_all(&mut self, list: &NodeList<'_>) -> Res<Vec<Tree>> {
        let mut out = Vec::new();
        for n in list.iter() {
            out.extend(self.visit(&n)?);
        }
        Ok(out)
    }

    fn visit_nodes(&mut self, list: &[Node<'_>]) -> Res<Vec<Tree>> {
        let mut out = Vec::new();
        for n in list {
            out.extend(self.visit(n)?);
        }
        Ok(out)
    }

    fn must(&mut self, node: &Node<'_>) -> Res<Tree> {
        self.visit(node)?
            .ok_or_else(|| "expected a node".to_string())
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

    fn arguments(&mut self, arguments: Option<ruby_prism::ArgumentsNode<'_>>) -> Res<Vec<Tree>> {
        match arguments {
            Some(a) => self.visit_all(&a.arguments()),
            None => Ok(Vec::new()),
        }
    }

    fn visit_block(&mut self, call: Tree, block: Option<Node<'_>>) -> Res<Tree> {
        let b = self.b;
        let Some(block) = block else {
            return Ok(call);
        };
        let block = block.as_block_node().ok_or("expected a block")?;
        let args = match block.parameters() {
            None => b.args(&None, Vec::new(), &None),
            Some(p)
                if p.as_numbered_parameters_node().is_some()
                    || p.as_it_parameters_node().is_some() =>
            {
                self.must(&p)?
            }
            Some(p) => {
                let p = p.as_block_parameters_node().ok_or("block parameters")?;
                let mut list = Vec::new();
                match p.parameters() {
                    Some(params) if procarg0(&params) => {
                        let parameter = params.requireds().iter().next().expect("required");
                        let visited = if parameter.as_required_parameter_node().is_some() {
                            self.must(&parameter)?
                        } else {
                            self.with(None, Some(true), None, |c| c.must(&parameter))?
                        };
                        list.push(b.procarg0(visited));
                    }
                    Some(params) => list.extend(self.parameters(&params)?),
                    None => {}
                }
                list.extend(self.visit_all(&p.locals())?);
                b.args(&token(p.opening_loc()), list, &token(p.closing_loc()))
            }
        };
        let body = self.visit_opt(block.body())?;
        Ok(b.block(
            call,
            &token(Some(block.opening_loc())),
            args,
            body,
            &token(Some(block.closing_loc())),
        ))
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
        if node
            .rest()
            .and_then(|r| r.as_rest_parameter_node())
            .is_some_and(|r| r.name().is_none())
        {
            forwarding.push("*");
        }
        if node
            .keyword_rest()
            .and_then(|r| r.as_keyword_rest_parameter_node())
            .is_some_and(|r| r.name().is_none())
        {
            forwarding.push("**");
        }
        if node
            .block()
            .and_then(|b| b.as_block_parameter_node())
            .is_some_and(|b| b.name().is_none())
        {
            forwarding.push("&");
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

    fn numeric_value(&self, node: &Node<'_>, negate: bool) -> Res<(&'static str, Child)> {
        if let Some(n) = node.as_integer_node() {
            let value = n.value();
            let (negative, digits) = value.to_u32_digits();
            let mut text = decimal(digits);
            if (negative ^ negate) && text != "0" {
                text.insert(0, '-');
            }
            return Ok(("int", Child::Int(text)));
        }
        if let Some(n) = node.as_float_node() {
            return Ok((
                "float",
                Child::Float(if negate { -n.value() } else { n.value() }),
            ));
        }
        if let Some(n) = node.as_rational_node() {
            let (numerator, denominator) = (n.numerator(), n.denominator());
            let (nneg, num) = numerator.to_u32_digits();
            let (_, den) = denominator.to_u32_digits();
            let (num, den) = reduce(to_u128(num), to_u128(den));
            let negative = (nneg ^ negate) && num != 0;
            return Ok((
                "rational",
                Child::Rational(format!("{}{num}/{den}", if negative { "-" } else { "" })),
            ));
        }
        if let Some(n) = node.as_imaginary_node() {
            let (_, inner) = self.numeric_value(&n.numeric(), negate)?;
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
            return Ok(("complex", Child::Complex(format!("0{sign}{magnitude}i"))));
        }
        Err("not a number".to_string())
    }

    /// `visit_numeric`, over a literal `-` may have negated (`numeric_negate`,
    /// whose location starts at the `-`).
    fn numeric(&self, node: &Node<'_>, negated_from: Option<Location<'_>>) -> Res<Tree> {
        let (kind, value) = self.numeric_value(node, negated_from.is_some())?;
        let range = match &negated_from {
            Some(minus) => Range::new(minus.start(), node.location().end()),
            None => srange(&node.location()),
        };
        let numeric = self.b.numeric(kind, value, &tok(b"", range));
        match self.source.get(range.begin as usize).copied() {
            Some(sign @ (b'+' | b'-')) => Ok(self.b.unary_num(
                &tok(&[sign], Range::new(range.begin, range.begin + 1)),
                numeric,
            )),
            _ => Ok(numeric),
        }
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
                    out.extend(self.line_continuations(
                        s.unescaped(),
                        content,
                        s.content_loc().start(),
                        opening,
                    ));
                    continue;
                }
            }
            out.extend(self.visit(&part)?);
        }
        Ok(out)
    }

    /// `string_nodes_from_line_continuations`.
    fn line_continuations(
        &self,
        unescaped: &[u8],
        escaped: &[u8],
        start: u32,
        opening: Option<&[u8]>,
    ) -> Vec<Tree> {
        let unescaped = lines(unescaped);
        let escaped = lines(escaped);
        let starts = |p: &[u8]| opening.is_some_and(|o| o.starts_with(p));
        let percent_array = starts(b"%w") || starts(b"%W") || starts(b"%i") || starts(b"%I");
        let regex = opening == Some(b"/") || starts(b"%r");
        let mut out = Vec::new();
        let mut start = start;
        if opening.is_some_and(|o| o.ends_with(b"'"))
            || starts(b"%q")
            || starts(b"%s")
            || starts(b"%w")
            || starts(b"%i")
        {
            let mut length = 0u32;
            let mut current: Vec<u8> = Vec::new();
            for (index, line) in escaped.iter().enumerate() {
                length += line.len() as u32;
                current.extend_from_slice(unescaped.get(index).copied().unwrap_or(b""));
                if percent_array
                    && trailing_backslashes(line, false).is_some_and(|n| n > 0)
                    && index != escaped.len() - 1
                {
                    continue;
                }
                out.push(
                    self.b
                        .string_internal(&tok(&current, Range::new(start, start + length))),
                );
                start += line.len() as u32;
                current.clear();
                length = 0;
            }
            return out;
        }
        let mut escaped_lengths: Vec<u32> = Vec::new();
        let mut normalized: Vec<u32> = Vec::new();
        let mut do_next: Vec<bool> = Vec::new();
        let mut chunks: Vec<Vec<&[u8]>> = Vec::new();
        let mut chunk: Vec<&[u8]> = Vec::new();
        for (index, line) in escaped.iter().enumerate() {
            chunk.push(line);
            let continues = trailing_backslashes(line, true).is_some_and(|n| n % 2 == 1);
            if !continues || index == escaped.len() - 1 {
                chunks.push(std::mem::take(&mut chunk));
            }
        }
        for group in chunks {
            let bytes: u32 = group.iter().map(|l| l.len() as u32).sum();
            escaped_lengths.push(bytes);
            let count: usize = if regex {
                0
            } else {
                group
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
            let extra = if percent_array { group.len() } else { 1 };
            let total = count + extra;
            normalized.extend(std::iter::repeat_n(0, total));
            *normalized.last_mut().expect("length") = bytes;
            do_next.extend(std::iter::repeat_n(false, total));
            *do_next.last_mut().expect("token") = true;
        }
        let mut current: Vec<u8> = Vec::new();
        let mut current_length = 0u32;
        let mut emitted = 0usize;
        for (index, line) in unescaped.iter().enumerate() {
            current.extend_from_slice(line);
            current_length += normalized.get(index).copied().unwrap_or(0);
            if do_next.get(index).copied().unwrap_or(false) {
                out.push(
                    self.b
                        .string_internal(&tok(&current, Range::new(start, start + current_length))),
                );
                start += escaped_lengths.get(emitted).copied().unwrap_or(0);
                current.clear();
                current_length = 0;
                emitted += 1;
            }
        }
        out
    }

    fn string_part(
        &self,
        unescaped: &[u8],
        content: &Location<'_>,
        opening: Option<&[u8]>,
    ) -> Vec<Tree> {
        let text = slice(content);
        if text.contains(&b'\n') {
            self.line_continuations(unescaped, text, content.start(), opening)
        } else {
            vec![self.b.string_internal(&tok(unescaped, srange(content)))]
        }
    }

    fn heredoc_parts<'p>(node: &Node<'p>) -> Vec<Part<'p>> {
        let text = |unescaped: &[u8], content: &Location<'_>, start: u32| Part::Text {
            unescaped: unescaped.to_vec(),
            content: slice(content).to_vec(),
            start,
        };
        if let Some(s) = node.as_string_node() {
            let content = s.content_loc();
            return vec![if slice(&content).contains(&b'\n') {
                text(s.unescaped(), &content, content.start())
            } else {
                Part::Node(s.as_node())
            }];
        }
        if let Some(x) = node.as_x_string_node() {
            let content = x.content_loc();
            return vec![if slice(&content).contains(&b'\n') {
                text(x.unescaped(), &content, content.start())
            } else {
                Part::Node(x.as_node())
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
                Some(s) if slice(&s.content_loc()).contains(&b'\n') => {
                    text(s.unescaped(), &s.content_loc(), s.location().start())
                }
                _ => Part::Node(p),
            })
            .collect()
    }

    /// `visit_heredoc`, composing with `string_compose` or `xstring_compose`.
    fn heredoc(
        &mut self,
        node: &Node<'_>,
        opening: Location<'_>,
        closing: Location<'_>,
        composed: Composed,
    ) -> Res<Tree> {
        let b = self.b;
        let opening_text = slice(&opening).to_vec();
        let parts = Self::heredoc_parts(node);
        let interpolated = node.as_interpolated_string_node().is_some()
            || node.as_interpolated_x_string_node().is_some();
        let mut children: Vec<Tree> = Vec::new();
        let indented = opening_text.starts_with(b"<<~")
            && interpolated
            && matches!(parts.first(), Some(Part::Node(n)) if n.as_string_node().is_none());
        if let (true, Some(Part::Node(first))) = (indented, parts.first()) {
            let location = first.location();
            let line_start = self.source[..location.start() as usize]
                .iter()
                .rposition(|&b| b == b'\n')
                .map_or(0, |i| i + 1) as u32;
            let range = Range::new(line_start, location.end());
            let text = self.source[range.begin as usize..range.end as usize].to_vec();
            children.push(b.string_internal(&tok(&text, range)));
        }
        for part in parts {
            let pushing = match part {
                Part::Text {
                    unescaped,
                    content,
                    start,
                } => self.line_continuations(&unescaped, &content, start, Some(&opening_text)),
                Part::Node(n) => {
                    if let Some(s) = n.as_string_node().filter(|s| {
                        s.opening_loc()
                            .is_some_and(|o| slice(&o).starts_with(b"<<"))
                    }) {
                        vec![b.string_internal(&tok(s.unescaped(), srange(&s.content_loc())))]
                    } else if let Some(x) = n
                        .as_x_string_node()
                        .filter(|x| slice(&x.opening_loc()).starts_with(b"<<"))
                    {
                        vec![b.string_internal(&tok(x.unescaped(), srange(&x.content_loc())))]
                    } else {
                        self.visit(&n)?.into_iter().collect()
                    }
                }
            };
            for child in pushing {
                let text = |t: &Tree| match t.children.first() {
                    Some(Child::Str(s)) => Some(s.clone()),
                    _ => None,
                };
                if child.kind == "str"
                    && matches!(child.children.last(), Some(Child::Str(s)) if s.is_empty())
                {
                    continue;
                }
                let appendable = children.last().is_some_and(|last| {
                    last.kind == "str" && text(last).is_some_and(|s| !s.ends_with(b"\n"))
                });
                if child.kind == "str" && appendable {
                    let appendee = children.pop().expect("last");
                    let mut joined = text(&appendee).unwrap_or_default();
                    joined.extend(text(&child).unwrap_or_default());
                    children.push(b.heredoc_join(appendee, &child, joined));
                } else {
                    children.push(child);
                }
            }
        }
        let closing_text = slice(&closing);
        let trailing = closing_text
            .iter()
            .rev()
            .take_while(|b| b.is_ascii_whitespace())
            .count();
        let mut chomped = closing_text.to_vec();
        if chomped.ends_with(b"\r\n") {
            chomped.truncate(chomped.len() - 2);
        } else if chomped.ends_with(b"\n") || chomped.ends_with(b"\r") {
            chomped.pop();
        }
        let closing_t = tok(
            &chomped,
            Range::new(closing.start(), closing.end() - trailing as u32),
        );
        let opening_t = token(Some(opening));
        let mut tree = match composed {
            Composed::Str => b.string_compose(&opening_t, children, &closing_t),
            Composed::XStr => b.xstring_compose(&opening_t, children, &closing_t),
        };
        if indented && !tree.children.is_empty() {
            tree.children.remove(0);
        }
        Ok(tree)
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

    fn assign_var(
        &mut self,
        kind: &'static str,
        name_loc: Location<'_>,
        operator: Location<'_>,
        value: Node<'_>,
    ) -> Res<Tree> {
        let lhs = self
            .b
            .assignable(self.b.variable(kind, &token(Some(name_loc))));
        let value = self.must(&value)?;
        Ok(self.b.assign(lhs, &token(Some(operator)), value))
    }

    fn op_assign_var(
        &mut self,
        kind: &'static str,
        name_loc: Location<'_>,
        operator: Location<'_>,
        value: Node<'_>,
    ) -> Res<Tree> {
        let lhs = self
            .b
            .assignable(self.b.variable(kind, &token(Some(name_loc))));
        let value = self.must(&value)?;
        Ok(self.b.op_assign(lhs, &chomp_eq(&operator), value))
    }

    fn regexp(&self, opening: &Location<'_>, parts: Vec<Tree>, closing: &Location<'_>) -> Tree {
        let close = slice(closing);
        let start = closing.start();
        let end_t = tok(&close[..1], Range::new(start, start + 1));
        let options = self
            .b
            .regexp_options(&tok(&close[1..], Range::new(start + 1, closing.end())));
        self.b.regexp_compose(
            &tok(slice(opening), srange(opening)),
            parts,
            &end_t,
            options,
        )
    }

    /// `visit_*`: the tree a Prism node becomes; `None` for nothing (empty
    /// statements, an empty `else`).
    pub fn visit(&mut self, node: &Node<'_>) -> Res<Option<Tree>> {
        macro_rules! cast {
            ($method:ident) => {
                node.$method().expect("node kind")
            };
        }
        let b = self.b;
        let here = || token(Some(node.location()));
        let tree = match node {
            Node::AliasMethodNode { .. } => {
                let n = cast!(as_alias_method_node);
                let (to, from) = (self.must(&n.new_name())?, self.must(&n.old_name())?);
                b.alias(&token(Some(n.keyword_loc())), to, from)
            }
            Node::AliasGlobalVariableNode { .. } => {
                let n = cast!(as_alias_global_variable_node);
                let (to, from) = (self.must(&n.new_name())?, self.must(&n.old_name())?);
                b.alias(&token(Some(n.keyword_loc())), to, from)
            }
            Node::AlternationPatternNode { .. } => {
                let n = cast!(as_alternation_pattern_node);
                let (l, r) = (self.must(&n.left())?, self.must(&n.right())?);
                b.binary("match_alt", l, &token(Some(n.operator_loc())), r)
            }
            Node::AndNode { .. } => {
                let n = cast!(as_and_node);
                let (l, r) = (self.must(&n.left())?, self.must(&n.right())?);
                b.logical_op("and", l, &token(Some(n.operator_loc())), r)
            }
            Node::OrNode { .. } => {
                let n = cast!(as_or_node);
                let (l, r) = (self.must(&n.left())?, self.must(&n.right())?);
                b.logical_op("or", l, &token(Some(n.operator_loc())), r)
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
                            elements.extend(self.string_part(
                                s.unescaped(),
                                &s.content_loc(),
                                opening.as_deref(),
                            ));
                        } else if let Some(i) = element.as_interpolated_string_node() {
                            let parts = self
                                .string_nodes_from_interpolation(&i.parts(), opening.as_deref())?;
                            elements.push(b.string_compose(
                                &token(i.opening_loc()),
                                parts,
                                &token(i.closing_loc()),
                            ));
                        } else {
                            elements.extend(self.visit(&element)?);
                        }
                    }
                    elements
                } else {
                    self.visit_all(&n.elements())?
                };
                b.array(&token(n.opening_loc()), elements, &token(n.closing_loc()))
            }
            Node::ArrayPatternNode { .. } => {
                let n = cast!(as_array_pattern_node);
                let mut elements: Vec<Node<'_>> = n.requireds().iter().collect();
                let implicit = n.rest().and_then(|r| r.as_implicit_rest_node());
                if let Some(rest) = n.rest() {
                    if implicit.is_none() {
                        elements.push(rest);
                    }
                }
                elements.extend(n.posts().iter());
                let mut visited = self.visit_nodes(&elements)?;
                if let Some(implicit) = implicit {
                    if let Some(last) = visited.pop() {
                        visited.push(
                            b.match_with_trailing_comma(last, &token(Some(implicit.location()))),
                        );
                    }
                }
                let (open, close) = (token(n.opening_loc()), token(n.closing_loc()));
                match n.constant() {
                    Some(constant) => {
                        let constant = self.must(&constant)?;
                        let pattern = if visited.is_empty() {
                            b.array_pattern(&open, visited, &close)
                        } else {
                            b.array_pattern(&None, visited, &None)
                        };
                        b.const_pattern(constant, &open, pattern, &close)
                    }
                    None => b.array_pattern(&open, visited, &close),
                }
            }
            Node::ArgumentsNode { .. } => {
                return Err("arguments are read by their parent".to_string())
            }
            Node::AssocNode { .. } => {
                let n = cast!(as_assoc_node);
                let key = n.key();
                let value = n.value();
                if let Some(implicit) = value.as_implicit_node() {
                    if self.in_pattern {
                        if let Some(s) = key.as_symbol_node() {
                            if s.opening_loc().is_none() {
                                b.match_hash_var(&tok(s.unescaped(), srange(&s.location())))
                            } else {
                                let content = b
                                    .string_internal(&tok(s.unescaped(), srange(&s.content_loc())));
                                b.match_hash_var_from_str(
                                    &token(s.opening_loc()),
                                    vec![content],
                                    &token(s.closing_loc()),
                                )
                            }
                        } else {
                            let i = key.as_interpolated_symbol_node().ok_or("pattern key")?;
                            let parts = self.visit_all(&i.parts())?;
                            b.match_hash_var_from_str(
                                &token(i.opening_loc()),
                                parts,
                                &token(i.closing_loc()),
                            )
                        }
                    } else {
                        let s = key.as_symbol_node().ok_or("implicit key")?;
                        let value_loc = srange(&s.content_loc());
                        let inner = implicit.value();
                        let implicit_value = if let Some(call) = inner.as_call_node() {
                            let message = call.message_loc().ok_or("implicit call")?;
                            b.call_method(
                                None,
                                &None,
                                &tok(call.name().as_slice(), srange(&message)),
                                &None,
                                Vec::new(),
                                &None,
                            )
                        } else if let Some(c) = inner.as_constant_read_node() {
                            b.const_(&tok(c.name().as_slice(), value_loc))
                        } else {
                            let name = inner
                                .as_local_variable_read_node()
                                .map(|l| l.name().as_slice().to_vec())
                                .ok_or("implicit value")?;
                            b.ident_lvar(&name, value_loc)
                        };
                        b.pair_keyword(&tok(s.unescaped(), srange(&s.location())), implicit_value)
                    }
                } else if let Some(op) = n.operator_loc() {
                    let (k, v) = (self.must(&key)?, self.must(&value)?);
                    b.pair(k, &token(Some(op)), v)
                } else if let Some(s) = key.as_symbol_node().filter(|s| s.opening_loc().is_none()) {
                    let v = self.must(&value)?;
                    b.pair_keyword(&tok(s.unescaped(), srange(&s.location())), v)
                } else {
                    let (parts, opening, closing) = if let Some(s) = key.as_symbol_node() {
                        (
                            vec![b.string_internal(&tok(s.unescaped(), srange(&s.content_loc())))],
                            s.opening_loc(),
                            s.closing_loc(),
                        )
                    } else {
                        let i = key.as_interpolated_symbol_node().ok_or("quoted key")?;
                        (
                            self.visit_all(&i.parts())?,
                            i.opening_loc(),
                            i.closing_loc(),
                        )
                    };
                    let v = self.must(&value)?;
                    b.pair_quoted(&token(opening), parts, &token(closing), v)
                }
            }
            Node::AssocSplatNode { .. } => {
                let n = cast!(as_assoc_splat_node);
                let op = token(Some(n.operator_loc()));
                if self.in_pattern {
                    b.match_rest(&op, &token(n.value().map(|v| v.location())))
                } else if n.value().is_none() && self.forwarding.contains(&"**") {
                    b.token_node("forwarded_kwrestarg", &op)
                } else {
                    let v = self.must(&n.value().ok_or("kwsplat value")?)?;
                    b.kwsplat(&op, v)
                }
            }
            Node::BackReferenceReadNode { .. } => b.ref_(
                "back_ref",
                Child::Sym(slice(&node.location()).to_vec()),
                &here(),
            ),
            Node::NumberedReferenceReadNode { .. } => {
                let n = cast!(as_numbered_reference_read_node);
                b.ref_("nth_ref", Child::Int(n.number().to_string()), &here())
            }
            Node::BeginNode { .. } => {
                let n = cast!(as_begin_node);
                let mut rescues = Vec::new();
                let mut clause = n.rescue_clause();
                while let Some(rescue) = clause {
                    let find_start = rescue
                        .reference()
                        .map(|r| r.location())
                        .or_else(|| rescue.exceptions().iter().last().map(|e| e.location()))
                        .unwrap_or(rescue.keyword_loc())
                        .end();
                    let find_end = rescue
                        .statements()
                        .map(|s| s.location().start())
                        .or_else(|| rescue.subsequent().map(|s| s.location().start()))
                        .or_else(|| n.else_clause().map(|e| e.location().start()))
                        .or_else(|| n.ensure_clause().map(|e| e.location().start()))
                        .or_else(|| n.end_keyword_loc().map(|e| e.start()))
                        .unwrap_or(find_start + 1);
                    let exceptions = self.visit_all(&rescue.exceptions())?;
                    let list = (!exceptions.is_empty()).then(|| b.array(&None, exceptions, &None));
                    let reference = self.visit_opt(rescue.reference())?;
                    let statements = self.statements(rescue.statements())?;
                    let then_t = self.semicolon(find_start, find_end);
                    rescues.push(b.rescue_body(
                        &token(Some(rescue.keyword_loc())),
                        list,
                        &token(rescue.operator_loc()),
                        reference,
                        &then_t,
                        statements,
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
                let begin_body = b.begin_body(
                    body,
                    rescues,
                    &token(n.else_clause().map(|e| e.else_keyword_loc())),
                    else_body,
                    &token(n.ensure_clause().map(|e| e.ensure_keyword_loc())),
                    ensure_body,
                );
                match n.begin_keyword_loc() {
                    Some(begin) => b.begin_keyword(
                        &token(Some(begin)),
                        begin_body,
                        &token(n.end_keyword_loc()),
                    ),
                    None => return Ok(begin_body),
                }
            }
            Node::BlockArgumentNode { .. } => {
                let n = cast!(as_block_argument_node);
                let arg = self.visit_opt(n.expression())?;
                b.block_pass(&token(Some(n.operator_loc())), arg)
            }
            Node::BlockLocalVariableNode { .. } => b.arg("shadowarg", &here()),
            Node::BlockNode { .. } => return Err("Cannot directly compile block nodes".to_string()),
            Node::BlockParameterNode { .. } => {
                let n = cast!(as_block_parameter_node);
                b.prefixed_arg(
                    "blockarg",
                    &token(Some(n.operator_loc())),
                    &token(n.name_loc()),
                    true,
                )
            }
            Node::BlockParametersNode { .. } => {
                return Err("block parameters outside a block".to_string())
            }
            Node::BreakNode { .. } => {
                let n = cast!(as_break_node);
                let args = self.arguments(n.arguments())?;
                b.keyword_cmd("break", &token(Some(n.keyword_loc())), &None, args, &None)
            }
            Node::NextNode { .. } => {
                let n = cast!(as_next_node);
                let args = self.arguments(n.arguments())?;
                b.keyword_cmd("next", &token(Some(n.keyword_loc())), &None, args, &None)
            }
            Node::ReturnNode { .. } => {
                let n = cast!(as_return_node);
                let args = self.arguments(n.arguments())?;
                b.keyword_cmd("return", &token(Some(n.keyword_loc())), &None, args, &None)
            }
            Node::CallNode { .. } => return self.call(node).map(Some),
            Node::CallOperatorWriteNode { .. }
            | Node::CallAndWriteNode { .. }
            | Node::CallOrWriteNode { .. } => {
                let (receiver, call_op, message, read_name, operator, value) =
                    if let Some(n) = node.as_call_operator_write_node() {
                        (
                            n.receiver(),
                            n.call_operator_loc(),
                            n.message_loc(),
                            n.read_name(),
                            n.binary_operator_loc(),
                            n.value(),
                        )
                    } else if let Some(n) = node.as_call_and_write_node() {
                        (
                            n.receiver(),
                            n.call_operator_loc(),
                            n.message_loc(),
                            n.read_name(),
                            n.operator_loc(),
                            n.value(),
                        )
                    } else {
                        let n = cast!(as_call_or_write_node);
                        (
                            n.receiver(),
                            n.call_operator_loc(),
                            n.message_loc(),
                            n.read_name(),
                            n.operator_loc(),
                            n.value(),
                        )
                    };
                let receiver = self.visit_opt(receiver)?;
                let selector = message.map(|m| Token {
                    value: read_name.as_slice().to_vec(),
                    range: srange(&m),
                });
                let call = b.call_method(
                    receiver,
                    &token(call_op),
                    &selector,
                    &None,
                    Vec::new(),
                    &None,
                );
                let value = self.must(&value)?;
                b.op_assign(call, &chomp_eq(&operator), value)
            }
            Node::CallTargetNode { .. } => {
                let n = cast!(as_call_target_node);
                let receiver = self.visit(&n.receiver())?;
                b.attr_asgn(
                    receiver,
                    &token(Some(n.call_operator_loc())),
                    &token(Some(n.message_loc())),
                )
            }
            Node::CapturePatternNode { .. } => {
                let n = cast!(as_capture_pattern_node);
                let value = self.must(&n.value())?;
                let target = self.must(&n.target().as_node())?;
                b.binary("match_as", value, &token(Some(n.operator_loc())), target)
            }
            Node::CaseNode { .. } | Node::CaseMatchNode { .. } => {
                let (kind, case_loc, predicate, conditions, else_clause, end_loc) =
                    if let Some(n) = node.as_case_node() {
                        (
                            "case",
                            n.case_keyword_loc(),
                            n.predicate(),
                            n.conditions(),
                            n.else_clause(),
                            n.end_keyword_loc(),
                        )
                    } else {
                        let n = cast!(as_case_match_node);
                        (
                            "case_match",
                            n.case_keyword_loc(),
                            n.predicate(),
                            n.conditions(),
                            n.else_clause(),
                            n.end_keyword_loc(),
                        )
                    };
                let predicate = self.visit_opt(predicate)?;
                let conditions = self.visit_all(&conditions)?;
                let else_body = match &else_clause {
                    Some(e) => self.statements(e.statements())?,
                    None => None,
                };
                let else_t = token(else_clause.map(|e| e.else_keyword_loc()));
                b.case(
                    kind,
                    &token(Some(case_loc)),
                    predicate,
                    conditions,
                    &else_t,
                    else_body,
                    &token(Some(end_loc)),
                )
            }
            Node::ClassNode { .. } => {
                let n = cast!(as_class_node);
                let name = self.must(&n.constant_path())?;
                let superclass = self.visit_opt(n.superclass())?;
                let body = self.with(Some(Vec::new()), None, None, |c| c.visit_opt(n.body()))?;
                b.def_class(
                    &token(Some(n.class_keyword_loc())),
                    name,
                    &token(n.inheritance_operator_loc()),
                    superclass,
                    body,
                    &token(Some(n.end_keyword_loc())),
                )
            }
            Node::ModuleNode { .. } => {
                let n = cast!(as_module_node);
                let name = self.must(&n.constant_path())?;
                let body = self.with(Some(Vec::new()), None, None, |c| c.visit_opt(n.body()))?;
                b.def_module(
                    &token(Some(n.module_keyword_loc())),
                    name,
                    body,
                    &token(Some(n.end_keyword_loc())),
                )
            }
            Node::SingletonClassNode { .. } => {
                let n = cast!(as_singleton_class_node);
                let expr = self.must(&n.expression())?;
                let body = self.with(Some(Vec::new()), None, None, |c| c.visit_opt(n.body()))?;
                b.def_sclass(
                    &token(Some(n.class_keyword_loc())),
                    &token(Some(n.operator_loc())),
                    expr,
                    body,
                    &token(Some(n.end_keyword_loc())),
                )
            }
            Node::ClassVariableReadNode { .. } => b.variable("cvar", &here()),
            Node::InstanceVariableReadNode { .. } => b.variable("ivar", &here()),
            Node::GlobalVariableReadNode { .. } => b.variable("gvar", &here()),
            Node::ClassVariableTargetNode { .. } => b.assignable(b.variable("cvar", &here())),
            Node::InstanceVariableTargetNode { .. } => b.assignable(b.variable("ivar", &here())),
            Node::GlobalVariableTargetNode { .. } => b.assignable(b.variable("gvar", &here())),
            Node::ClassVariableWriteNode { .. } => {
                let n = cast!(as_class_variable_write_node);
                self.assign_var("cvar", n.name_loc(), n.operator_loc(), n.value())?
            }
            Node::InstanceVariableWriteNode { .. } => {
                let n = cast!(as_instance_variable_write_node);
                self.assign_var("ivar", n.name_loc(), n.operator_loc(), n.value())?
            }
            Node::GlobalVariableWriteNode { .. } => {
                let n = cast!(as_global_variable_write_node);
                self.assign_var("gvar", n.name_loc(), n.operator_loc(), n.value())?
            }
            Node::LocalVariableWriteNode { .. } => {
                let n = cast!(as_local_variable_write_node);
                self.assign_var("ident", n.name_loc(), n.operator_loc(), n.value())?
            }
            Node::ClassVariableOperatorWriteNode { .. } => {
                let n = cast!(as_class_variable_operator_write_node);
                self.op_assign_var("cvar", n.name_loc(), n.binary_operator_loc(), n.value())?
            }
            Node::ClassVariableAndWriteNode { .. } => {
                let n = cast!(as_class_variable_and_write_node);
                self.op_assign_var("cvar", n.name_loc(), n.operator_loc(), n.value())?
            }
            Node::ClassVariableOrWriteNode { .. } => {
                let n = cast!(as_class_variable_or_write_node);
                self.op_assign_var("cvar", n.name_loc(), n.operator_loc(), n.value())?
            }
            Node::InstanceVariableOperatorWriteNode { .. } => {
                let n = cast!(as_instance_variable_operator_write_node);
                self.op_assign_var("ivar", n.name_loc(), n.binary_operator_loc(), n.value())?
            }
            Node::InstanceVariableAndWriteNode { .. } => {
                let n = cast!(as_instance_variable_and_write_node);
                self.op_assign_var("ivar", n.name_loc(), n.operator_loc(), n.value())?
            }
            Node::InstanceVariableOrWriteNode { .. } => {
                let n = cast!(as_instance_variable_or_write_node);
                self.op_assign_var("ivar", n.name_loc(), n.operator_loc(), n.value())?
            }
            Node::GlobalVariableOperatorWriteNode { .. } => {
                let n = cast!(as_global_variable_operator_write_node);
                self.op_assign_var("gvar", n.name_loc(), n.binary_operator_loc(), n.value())?
            }
            Node::GlobalVariableAndWriteNode { .. } => {
                let n = cast!(as_global_variable_and_write_node);
                self.op_assign_var("gvar", n.name_loc(), n.operator_loc(), n.value())?
            }
            Node::GlobalVariableOrWriteNode { .. } => {
                let n = cast!(as_global_variable_or_write_node);
                self.op_assign_var("gvar", n.name_loc(), n.operator_loc(), n.value())?
            }
            Node::LocalVariableOperatorWriteNode { .. } => {
                let n = cast!(as_local_variable_operator_write_node);
                self.op_assign_var("ident", n.name_loc(), n.binary_operator_loc(), n.value())?
            }
            Node::LocalVariableAndWriteNode { .. } => {
                let n = cast!(as_local_variable_and_write_node);
                self.op_assign_var("ident", n.name_loc(), n.operator_loc(), n.value())?
            }
            Node::LocalVariableOrWriteNode { .. } => {
                let n = cast!(as_local_variable_or_write_node);
                self.op_assign_var("ident", n.name_loc(), n.operator_loc(), n.value())?
            }
            Node::LocalVariableReadNode { .. } => {
                let n = cast!(as_local_variable_read_node);
                b.ident_lvar(n.name().as_slice(), srange(&node.location()))
            }
            Node::ItLocalVariableReadNode { .. } => b.ident_lvar(b"it", srange(&node.location())),
            Node::LocalVariableTargetNode { .. } => {
                let n = cast!(as_local_variable_target_node);
                if self.in_pattern {
                    b.assignable(b.match_var(&tok(n.name().as_slice(), srange(&node.location()))))
                } else {
                    b.assignable(b.variable("ident", &here()))
                }
            }
            Node::ConstantReadNode { .. } => {
                let n = cast!(as_constant_read_node);
                b.const_(&tok(n.name().as_slice(), srange(&node.location())))
            }
            Node::ConstantTargetNode { .. } => {
                let n = cast!(as_constant_target_node);
                b.assignable(b.const_(&tok(n.name().as_slice(), srange(&node.location()))))
            }
            Node::ConstantWriteNode { .. } => {
                let n = cast!(as_constant_write_node);
                let lhs = b.assignable(b.const_(&tok(n.name().as_slice(), srange(&n.name_loc()))));
                let value = self.must(&n.value())?;
                b.assign(lhs, &token(Some(n.operator_loc())), value)
            }
            Node::ConstantOperatorWriteNode { .. }
            | Node::ConstantAndWriteNode { .. }
            | Node::ConstantOrWriteNode { .. } => {
                let (name, name_loc, operator, value) =
                    if let Some(n) = node.as_constant_operator_write_node() {
                        (n.name(), n.name_loc(), n.binary_operator_loc(), n.value())
                    } else if let Some(n) = node.as_constant_and_write_node() {
                        (n.name(), n.name_loc(), n.operator_loc(), n.value())
                    } else {
                        let n = cast!(as_constant_or_write_node);
                        (n.name(), n.name_loc(), n.operator_loc(), n.value())
                    };
                let lhs = b.assignable(b.const_(&tok(name.as_slice(), srange(&name_loc))));
                let value = self.must(&value)?;
                b.op_assign(lhs, &chomp_eq(&operator), value)
            }
            Node::ConstantPathNode { .. } | Node::ConstantPathTargetNode { .. } => {
                let (parent, name, name_loc, delimiter) =
                    if let Some(n) = node.as_constant_path_node() {
                        (n.parent(), n.name(), n.name_loc(), n.delimiter_loc())
                    } else {
                        let n = cast!(as_constant_path_target_node);
                        (n.parent(), n.name(), n.name_loc(), n.delimiter_loc())
                    };
                let name_t = tok(
                    &name.map(|c| c.as_slice().to_vec()).unwrap_or_default(),
                    srange(&name_loc),
                );
                let tree = match parent {
                    None => b.const_global(&token(Some(delimiter)), &name_t),
                    Some(parent) => {
                        let scope = self.must(&parent)?;
                        b.const_fetch(scope, &token(Some(delimiter)), &name_t)
                    }
                };
                if node.as_constant_path_target_node().is_some() {
                    b.assignable(tree)
                } else {
                    tree
                }
            }
            Node::ConstantPathWriteNode { .. } => {
                let n = cast!(as_constant_path_write_node);
                let target = b.assignable(self.must(&n.target().as_node())?);
                let value = self.must(&n.value())?;
                b.assign(target, &token(Some(n.operator_loc())), value)
            }
            Node::ConstantPathOperatorWriteNode { .. }
            | Node::ConstantPathAndWriteNode { .. }
            | Node::ConstantPathOrWriteNode { .. } => {
                let (target, operator, value) =
                    if let Some(n) = node.as_constant_path_operator_write_node() {
                        (n.target(), n.binary_operator_loc(), n.value())
                    } else if let Some(n) = node.as_constant_path_and_write_node() {
                        (n.target(), n.operator_loc(), n.value())
                    } else {
                        let n = cast!(as_constant_path_or_write_node);
                        (n.target(), n.operator_loc(), n.value())
                    };
                let target = b.assignable(self.must(&target.as_node())?);
                let value = self.must(&value)?;
                b.op_assign(target, &chomp_eq(&operator), value)
            }
            Node::DefNode { .. } => {
                let n = cast!(as_def_node);
                let params = match n.parameters() {
                    Some(p) => self.parameters(&p)?,
                    None => Vec::new(),
                };
                let args = b.args(&token(n.lparen_loc()), params, &token(n.rparen_loc()));
                let forwarding = Self::find_forwarding(n.parameters().as_ref());
                let body = self.with(Some(forwarding), None, None, |c| c.visit_opt(n.body()))?;
                let definee = match n.receiver() {
                    Some(receiver) => match receiver.as_parentheses_node() {
                        Some(p) => self.visit_opt(p.body())?,
                        None => self.visit(&receiver)?,
                    },
                    None => None,
                };
                b.def(
                    &token(Some(n.def_keyword_loc())),
                    definee,
                    &token(n.operator_loc()),
                    &token(Some(n.name_loc())),
                    args,
                    &token(n.equal_loc()),
                    body,
                    &token(n.end_keyword_loc()),
                )
            }
            Node::DefinedNode { .. } => {
                let n = cast!(as_defined_node);
                let value = self.must(&n.value())?;
                let keyword = token(Some(n.keyword_loc()));
                let newline = n.lparen_loc().is_some_and(|lparen| {
                    self.source[n.keyword_loc().start() as usize..lparen.end() as usize]
                        .contains(&b'\n')
                });
                if newline {
                    let begun =
                        b.begin(&token(n.lparen_loc()), Some(value), &token(n.rparen_loc()));
                    b.keyword_cmd("defined?", &keyword, &None, vec![begun], &None)
                } else {
                    b.keyword_cmd(
                        "defined?",
                        &keyword,
                        &token(n.lparen_loc()),
                        vec![value],
                        &token(n.rparen_loc()),
                    )
                }
            }
            Node::ElseNode { .. } => {
                let n = cast!(as_else_node);
                return self.statements(n.statements());
            }
            Node::EmbeddedStatementsNode { .. } => {
                let n = cast!(as_embedded_statements_node);
                let body = self.statements(n.statements())?;
                b.begin(
                    &token(Some(n.opening_loc())),
                    body,
                    &token(Some(n.closing_loc())),
                )
            }
            Node::EmbeddedVariableNode { .. } => {
                let n = cast!(as_embedded_variable_node);
                return self.visit(&n.variable());
            }
            Node::EnsureNode { .. } => {
                return Err("Cannot directly compile ensure nodes".to_string())
            }
            Node::FalseNode { .. } => b.false_(&here()),
            Node::TrueNode { .. } => b.true_(&here()),
            Node::NilNode { .. } => b.nil(&here()),
            Node::SelfNode { .. } => b.self_(&here()),
            Node::FindPatternNode { .. } => {
                let n = cast!(as_find_pattern_node);
                let mut elements = vec![n.left().as_node()];
                elements.extend(n.requireds().iter());
                elements.push(n.right().as_node());
                let visited = self.visit_nodes(&elements)?;
                let (open, close) = (token(n.opening_loc()), token(n.closing_loc()));
                match n.constant() {
                    Some(constant) => {
                        let constant = self.must(&constant)?;
                        let pattern = b.collection("find_pattern", &None, visited, &None);
                        b.const_pattern(constant, &open, pattern, &close)
                    }
                    None => b.collection("find_pattern", &open, visited, &close),
                }
            }
            Node::FloatNode { .. }
            | Node::IntegerNode { .. }
            | Node::RationalNode { .. }
            | Node::ImaginaryNode { .. } => self.numeric(node, None)?,
            Node::ForNode { .. } => {
                let n = cast!(as_for_node);
                let index = self.must(&n.index())?;
                let collection = self.must(&n.collection())?;
                let do_t = match n.do_keyword_loc() {
                    Some(d) => token(Some(d)),
                    None => {
                        let end = n
                            .statements()
                            .map(|s| s.location().start())
                            .unwrap_or(n.end_keyword_loc().start());
                        self.semicolon(n.collection().location().end(), end)
                    }
                };
                let body = self.statements(n.statements())?;
                b.for_(
                    &token(Some(n.for_keyword_loc())),
                    index,
                    &token(Some(n.in_keyword_loc())),
                    collection,
                    &do_t,
                    body,
                    &token(Some(n.end_keyword_loc())),
                )
            }
            Node::ForwardingArgumentsNode { .. } => b.token_node("forwarded_args", &here()),
            Node::ForwardingParameterNode { .. } => b.token_node("forward_arg", &here()),
            Node::ForwardingSuperNode { .. } => {
                let n = cast!(as_forwarding_super_node);
                let start = node.location().start();
                let call = b.keyword_cmd(
                    "zsuper",
                    &tok(b"super", Range::new(start, start + 5)),
                    &None,
                    Vec::new(),
                    &None,
                );
                return self
                    .visit_block(call, n.block().map(|b| b.as_node()))
                    .map(Some);
            }
            Node::HashNode { .. } => {
                let n = cast!(as_hash_node);
                let pairs = self.visit_all(&n.elements())?;
                b.associate(
                    &token(Some(n.opening_loc())),
                    pairs,
                    &token(Some(n.closing_loc())),
                )
            }
            Node::KeywordHashNode { .. } => {
                let n = cast!(as_keyword_hash_node);
                let pairs = self.visit_all(&n.elements())?;
                b.associate(&None, pairs, &None)
            }
            Node::HashPatternNode { .. } => {
                let n = cast!(as_hash_pattern_node);
                let mut elements: Vec<Node<'_>> = n.elements().iter().collect();
                elements.extend(n.rest());
                let visited = self.visit_nodes(&elements)?;
                let (open, close) = (token(n.opening_loc()), token(n.closing_loc()));
                match n.constant() {
                    Some(constant) => {
                        let constant = self.must(&constant)?;
                        let pattern = b.collection("hash_pattern", &None, visited, &None);
                        b.const_pattern(constant, &open, pattern, &close)
                    }
                    None => b.collection("hash_pattern", &open, visited, &close),
                }
            }
            Node::IfNode { .. } => {
                let n = cast!(as_if_node);
                let predicate = self.must(&n.predicate())?;
                let statements = self.statements(n.statements())?;
                let subsequent = self.visit_opt(n.subsequent())?;
                match n.if_keyword_loc() {
                    None => {
                        let colon = n
                            .subsequent()
                            .and_then(|s| s.as_else_node())
                            .map(|e| e.else_keyword_loc());
                        b.ternary(
                            predicate,
                            &token(n.then_keyword_loc()),
                            statements,
                            &token(colon),
                            subsequent,
                        )
                    }
                    Some(keyword) if keyword.start() == node.location().start() => {
                        let then_t = match n.then_keyword_loc() {
                            Some(t) => token(Some(t)),
                            None => {
                                let end = n
                                    .statements()
                                    .map(|s| s.location().start())
                                    .or_else(|| n.subsequent().map(|s| s.location().start()))
                                    .or_else(|| n.end_keyword_loc().map(|e| e.start()))
                                    .unwrap_or(n.predicate().location().end());
                                self.semicolon(n.predicate().location().end(), end)
                            }
                        };
                        let else_t = match n.subsequent() {
                            Some(s) => match s.as_if_node() {
                                Some(i) => token(i.if_keyword_loc()),
                                None => token(s.as_else_node().map(|e| e.else_keyword_loc())),
                            },
                            None => None,
                        };
                        let end_t = if slice(&keyword) != b"elsif" {
                            token(n.end_keyword_loc())
                        } else {
                            None
                        };
                        b.condition(
                            &token(Some(keyword)),
                            predicate,
                            &then_t,
                            statements,
                            &else_t,
                            subsequent,
                            &end_t,
                        )
                    }
                    Some(keyword) => {
                        b.condition_mod(statements, subsequent, &token(Some(keyword)), predicate)
                    }
                }
            }
            Node::UnlessNode { .. } => {
                let n = cast!(as_unless_node);
                let predicate = self.must(&n.predicate())?;
                let statements = self.statements(n.statements())?;
                let else_body = match n.else_clause() {
                    Some(e) => self.statements(e.statements())?,
                    None => None,
                };
                if n.unless_keyword_loc().start() == node.location().start() {
                    let then_t = match n.then_keyword_loc() {
                        Some(t) => token(Some(t)),
                        None => {
                            let end = n
                                .statements()
                                .map(|s| s.location().start())
                                .or_else(|| n.else_clause().map(|e| e.location().start()))
                                .or_else(|| n.end_keyword_loc().map(|e| e.start()))
                                .unwrap_or(n.predicate().location().end());
                            self.semicolon(n.predicate().location().end(), end)
                        }
                    };
                    b.condition(
                        &token(Some(n.unless_keyword_loc())),
                        predicate,
                        &then_t,
                        else_body,
                        &token(n.else_clause().map(|e| e.else_keyword_loc())),
                        statements,
                        &token(n.end_keyword_loc()),
                    )
                } else {
                    b.condition_mod(
                        else_body,
                        statements,
                        &token(Some(n.unless_keyword_loc())),
                        predicate,
                    )
                }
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
                    let predicate = self.must(&i.predicate())?;
                    (
                        pattern,
                        Some(b.guard("if_guard", &token(i.if_keyword_loc()), predicate)),
                    )
                } else if let Some(u) = pattern_node.as_unless_node() {
                    let pattern =
                        self.with(None, None, Some(true), |c| c.statements(u.statements()))?;
                    let predicate = self.must(&u.predicate())?;
                    (
                        pattern,
                        Some(b.guard(
                            "unless_guard",
                            &token(Some(u.unless_keyword_loc())),
                            predicate,
                        )),
                    )
                } else {
                    (self.within_pattern(&pattern_node)?, None)
                };
                let then_t = match n.then_keyword_loc() {
                    Some(t) => token(Some(t)),
                    None => match n.statements() {
                        Some(s) => {
                            self.semicolon(pattern_node.location().end(), s.location().start())
                        }
                        None => None,
                    },
                };
                let body = self.statements(n.statements())?;
                b.in_pattern(
                    &token(Some(n.in_keyword_loc())),
                    pattern,
                    guard,
                    &then_t,
                    body,
                )
            }
            Node::IndexOperatorWriteNode { .. }
            | Node::IndexAndWriteNode { .. }
            | Node::IndexOrWriteNode { .. } => {
                let (receiver, opening, arguments, closing, block, operator, value) =
                    if let Some(n) = node.as_index_operator_write_node() {
                        (
                            n.receiver(),
                            n.opening_loc(),
                            n.arguments(),
                            n.closing_loc(),
                            n.block(),
                            n.binary_operator_loc(),
                            n.value(),
                        )
                    } else if let Some(n) = node.as_index_and_write_node() {
                        (
                            n.receiver(),
                            n.opening_loc(),
                            n.arguments(),
                            n.closing_loc(),
                            n.block(),
                            n.operator_loc(),
                            n.value(),
                        )
                    } else {
                        let n = cast!(as_index_or_write_node);
                        (
                            n.receiver(),
                            n.opening_loc(),
                            n.arguments(),
                            n.closing_loc(),
                            n.block(),
                            n.operator_loc(),
                            n.value(),
                        )
                    };
                let receiver = self.must(&receiver.ok_or("index receiver")?)?;
                let mut args = self.arguments(arguments)?;
                args.extend(self.visit_opt(block.map(|b| b.as_node()))?);
                let lhs = b.index(
                    receiver,
                    &token(Some(opening)),
                    args,
                    &token(Some(closing)),
                    false,
                );
                let value = self.must(&value)?;
                b.op_assign(lhs, &chomp_eq(&operator), value)
            }
            Node::IndexTargetNode { .. } => {
                let n = cast!(as_index_target_node);
                let receiver = self.must(&n.receiver())?;
                let args = self.arguments(n.arguments())?;
                b.index(
                    receiver,
                    &token(Some(n.opening_loc())),
                    args,
                    &token(Some(n.closing_loc())),
                    true,
                )
            }
            Node::InterpolatedRegularExpressionNode { .. }
            | Node::InterpolatedMatchLastLineNode { .. } => {
                let (opening, parts, closing) =
                    if let Some(n) = node.as_interpolated_regular_expression_node() {
                        (n.opening_loc(), n.parts(), n.closing_loc())
                    } else {
                        let n = cast!(as_interpolated_match_last_line_node);
                        (n.opening_loc(), n.parts(), n.closing_loc())
                    };
                let opening_text = slice(&opening).to_vec();
                let parts = self.string_nodes_from_interpolation(&parts, Some(&opening_text))?;
                self.regexp(&opening, parts, &closing)
            }
            Node::InterpolatedStringNode { .. } => {
                let n = cast!(as_interpolated_string_node);
                match n.opening_loc() {
                    Some(opening) if slice(&opening).starts_with(b"<<") => self.heredoc(
                        node,
                        opening,
                        n.closing_loc().ok_or("heredoc end")?,
                        Composed::Str,
                    )?,
                    opening => {
                        let opening_text = opening.as_ref().map(|l| slice(l).to_vec());
                        let parts = self
                            .string_nodes_from_interpolation(&n.parts(), opening_text.as_deref())?;
                        b.string_compose(&token(opening), parts, &token(n.closing_loc()))
                    }
                }
            }
            Node::InterpolatedSymbolNode { .. } => {
                let n = cast!(as_interpolated_symbol_node);
                let opening_text = n.opening_loc().map(|l| slice(&l).to_vec());
                let parts =
                    self.string_nodes_from_interpolation(&n.parts(), opening_text.as_deref())?;
                b.symbol_compose(&token(n.opening_loc()), parts, &token(n.closing_loc()))
            }
            Node::InterpolatedXStringNode { .. } => {
                let n = cast!(as_interpolated_x_string_node);
                if slice(&n.opening_loc()).starts_with(b"<<") {
                    self.heredoc(node, n.opening_loc(), n.closing_loc(), Composed::XStr)?
                } else {
                    let opening_text = slice(&n.opening_loc()).to_vec();
                    let parts =
                        self.string_nodes_from_interpolation(&n.parts(), Some(&opening_text))?;
                    b.xstring_compose(
                        &token(Some(n.opening_loc())),
                        parts,
                        &token(Some(n.closing_loc())),
                    )
                }
            }
            Node::ItParametersNode { .. } => b.itarg(),
            Node::NumberedParametersNode { .. } => {
                let n = cast!(as_numbered_parameters_node);
                b.numargs(n.maximum())
            }
            Node::KeywordRestParameterNode { .. } => {
                let n = cast!(as_keyword_rest_parameter_node);
                b.prefixed_arg(
                    "kwrestarg",
                    &token(Some(n.operator_loc())),
                    &token(n.name_loc()),
                    false,
                )
            }
            Node::LambdaNode { .. } => {
                let n = cast!(as_lambda_node);
                let args = match n.parameters() {
                    None => b.args(&None, Vec::new(), &None),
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
                        b.args(&token(p.opening_loc()), list, &token(p.closing_loc()))
                    }
                };
                let body = self.visit_opt(n.body())?;
                let lambda = b.lambda(&token(Some(n.operator_loc())));
                b.block(
                    lambda,
                    &token(Some(n.opening_loc())),
                    args,
                    body,
                    &token(Some(n.closing_loc())),
                )
            }
            Node::MatchPredicateNode { .. } => {
                let n = cast!(as_match_predicate_node);
                let value = self.must(&n.value())?;
                let pattern = self.within_pattern(&n.pattern())?.ok_or("pattern")?;
                b.binary(
                    "match_pattern_p",
                    value,
                    &token(Some(n.keyword_loc())),
                    pattern,
                )
            }
            Node::MatchRequiredNode { .. } => {
                let n = cast!(as_match_required_node);
                let value = self.must(&n.value())?;
                let pattern = self.within_pattern(&n.pattern())?.ok_or("pattern")?;
                b.binary(
                    "match_pattern",
                    value,
                    &token(Some(n.operator_loc())),
                    pattern,
                )
            }
            Node::MatchWriteNode { .. } => {
                let n = cast!(as_match_write_node);
                let call = n.call();
                let receiver = self.must(&call.receiver().ok_or("match receiver")?)?;
                let arg = self.must(
                    &call
                        .arguments()
                        .and_then(|a| a.arguments().iter().next())
                        .ok_or("match argument")?,
                )?;
                b.match_op(receiver, &token(call.message_loc()), arg)
            }
            Node::MultiTargetNode { .. } => {
                let n = cast!(as_multi_target_node);
                let elements = Self::multi_target_elements(n.lefts(), n.rest(), n.rights());
                let visited = self.visit_nodes(&elements)?;
                b.multi_lhs(&token(n.lparen_loc()), visited, &token(n.rparen_loc()))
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
                let lhs = b.multi_lhs(&token(n.lparen_loc()), visited, &token(n.rparen_loc()));
                let value = self.must(&n.value())?;
                b.multi_assign(lhs, &token(Some(n.operator_loc())), value)
            }
            Node::NoKeywordsParameterNode { .. } => {
                let n = cast!(as_no_keywords_parameter_node);
                let (op, keyword) = (token(Some(n.operator_loc())), token(Some(n.keyword_loc())));
                if self.in_pattern {
                    b.match_nil_pattern(&op, &keyword)
                } else {
                    b.kwnilarg(&op, &keyword)
                }
            }
            Node::OptionalKeywordParameterNode { .. } => {
                let n = cast!(as_optional_keyword_parameter_node);
                let value = self.must(&n.value())?;
                b.kwoptarg(&tok(n.name().as_slice(), srange(&n.name_loc())), value)
            }
            Node::OptionalParameterNode { .. } => {
                let n = cast!(as_optional_parameter_node);
                let value = self.must(&n.value())?;
                b.optarg(
                    &token(Some(n.name_loc())),
                    &token(Some(n.operator_loc())),
                    value,
                )
            }
            Node::ParametersNode { .. } => {
                return Err("parameters outside a definition".to_string())
            }
            Node::ParenthesesNode { .. } => {
                let n = cast!(as_parentheses_node);
                let body = self.visit_opt(n.body())?;
                b.begin(
                    &token(Some(n.opening_loc())),
                    body,
                    &token(Some(n.closing_loc())),
                )
            }
            Node::PinnedExpressionNode { .. } => {
                let n = cast!(as_pinned_expression_node);
                let parts = self.with(None, None, Some(false), |c| c.visit(&n.expression()))?;
                let expression = b.begin(
                    &token(Some(n.lparen_loc())),
                    parts,
                    &token(Some(n.rparen_loc())),
                );
                b.pin(&token(Some(n.operator_loc())), expression)
            }
            Node::PinnedVariableNode { .. } => {
                let n = cast!(as_pinned_variable_node);
                let var = self.must(&n.variable())?;
                b.pin(&token(Some(n.operator_loc())), var)
            }
            Node::PostExecutionNode { .. } | Node::PreExecutionNode { .. } => {
                let (kind, keyword, opening, statements, closing) =
                    if let Some(n) = node.as_post_execution_node() {
                        (
                            "postexe",
                            n.keyword_loc(),
                            n.opening_loc(),
                            n.statements(),
                            n.closing_loc(),
                        )
                    } else {
                        let n = cast!(as_pre_execution_node);
                        (
                            "preexe",
                            n.keyword_loc(),
                            n.opening_loc(),
                            n.statements(),
                            n.closing_loc(),
                        )
                    };
                let body = self.statements(statements)?;
                b.exe(
                    kind,
                    &token(Some(keyword)),
                    &token(Some(opening)),
                    body,
                    &token(Some(closing)),
                )
            }
            Node::ProgramNode { .. } => {
                let n = cast!(as_program_node);
                return self.visit(&n.statements().as_node());
            }
            Node::RangeNode { .. } | Node::FlipFlopNode { .. } => {
                let (left, right, operator, exclusive) = if let Some(r) = node.as_range_node() {
                    (r.left(), r.right(), r.operator_loc(), r.is_exclude_end())
                } else {
                    let f = cast!(as_flip_flop_node);
                    (f.left(), f.right(), f.operator_loc(), f.is_exclude_end())
                };
                let left = self.visit_opt(left)?;
                let right = self.visit_opt(right)?;
                b.range(
                    if exclusive { "erange" } else { "irange" },
                    left,
                    &token(Some(operator)),
                    right,
                )
            }
            Node::RedoNode { .. } => b.keyword_cmd("redo", &here(), &None, Vec::new(), &None),
            Node::RetryNode { .. } => b.keyword_cmd("retry", &here(), &None, Vec::new(), &None),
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
                let parts = if slice(&content).is_empty() {
                    Vec::new()
                } else {
                    self.string_part(&unescaped, &content, Some(slice(&opening)))
                };
                self.regexp(&opening, parts, &closing)
            }
            Node::RequiredKeywordParameterNode { .. } => {
                let n = cast!(as_required_keyword_parameter_node);
                b.kwarg(&tok(n.name().as_slice(), srange(&n.name_loc())))
            }
            Node::RequiredParameterNode { .. } => b.arg("arg", &here()),
            Node::RescueModifierNode { .. } => {
                let n = cast!(as_rescue_modifier_node);
                let expression = self.visit(&n.expression())?;
                let rescue = self.visit(&n.rescue_expression())?;
                let resbody = b.rescue_body(
                    &token(Some(n.keyword_loc())),
                    None,
                    &None,
                    None,
                    &None,
                    rescue,
                );
                return Ok(b.begin_body(expression, vec![resbody], &None, None, &None, None));
            }
            Node::RescueNode { .. } => {
                return Err("Cannot directly compile rescue nodes".to_string())
            }
            Node::RestParameterNode { .. } => {
                let n = cast!(as_rest_parameter_node);
                b.prefixed_arg(
                    "restarg",
                    &token(Some(n.operator_loc())),
                    &token(n.name_loc()),
                    false,
                )
            }
            Node::ShareableConstantNode { .. } => {
                let n = cast!(as_shareable_constant_node);
                return self.visit(&n.write());
            }
            Node::SourceEncodingNode { .. } => b.encoding(&here()),
            Node::SourceFileNode { .. } => b.file(&here()),
            Node::SourceLineNode { .. } => b.line(&here()),
            Node::SplatNode { .. } => {
                let n = cast!(as_splat_node);
                let op = token(Some(n.operator_loc()));
                if n.expression().is_none() && self.forwarding.contains(&"*") {
                    b.token_node("forwarded_restarg", &op)
                } else if self.in_destructure {
                    b.prefixed_arg(
                        "restarg",
                        &op,
                        &token(n.expression().map(|e| e.location())),
                        false,
                    )
                } else if self.in_pattern {
                    b.match_rest(&op, &token(n.expression().map(|e| e.location())))
                } else {
                    let arg = self.visit_opt(n.expression())?;
                    b.splat(&op, arg)
                }
            }
            Node::StatementsNode { .. } => {
                let n = cast!(as_statements_node);
                let body = self.visit_all(&n.body())?;
                return Ok(b.compstmt(body));
            }
            Node::StringNode { .. } => {
                let n = cast!(as_string_node);
                let opening = n.opening_loc();
                let opening_text = opening.as_ref().map(|l| slice(l).to_vec());
                if opening_text
                    .as_deref()
                    .is_some_and(|o| o.starts_with(b"<<"))
                {
                    self.heredoc(
                        node,
                        opening.expect("opening"),
                        n.closing_loc().ok_or("heredoc end")?,
                        Composed::Str,
                    )?
                } else if opening_text.as_deref() == Some(b"?") {
                    b.character(&tok(n.unescaped(), srange(&node.location())))
                } else if opening_text.as_deref().is_some_and(|o| o.starts_with(b"%"))
                    && n.unescaped().is_empty()
                {
                    b.string_compose(&token(opening), Vec::new(), &token(n.closing_loc()))
                } else {
                    let parts =
                        self.string_part(n.unescaped(), &n.content_loc(), opening_text.as_deref());
                    b.string_compose(&token(opening), parts, &token(n.closing_loc()))
                }
            }
            Node::SuperNode { .. } => {
                let n = cast!(as_super_node);
                let mut args = self.arguments(n.arguments())?;
                let mut block = n.block();
                if block
                    .as_ref()
                    .is_some_and(|b| b.as_block_argument_node().is_some())
                {
                    args.extend(self.visit(&block.take().expect("block"))?);
                }
                let call = b.keyword_cmd(
                    "super",
                    &token(Some(n.keyword_loc())),
                    &token(n.lparen_loc()),
                    args,
                    &token(n.rparen_loc()),
                );
                return self.visit_block(call, block).map(Some);
            }
            Node::SymbolNode { .. } => {
                let n = cast!(as_symbol_node);
                if n.closing_loc().is_none() {
                    let t = tok(n.unescaped(), srange(&node.location()));
                    if n.opening_loc().is_none() {
                        b.symbol_internal(&t)
                    } else {
                        b.symbol(&t)
                    }
                } else {
                    let opening_text = n.opening_loc().map(|l| slice(&l).to_vec());
                    let parts = if slice(&n.content_loc()).is_empty() {
                        Vec::new()
                    } else {
                        self.string_part(n.unescaped(), &n.content_loc(), opening_text.as_deref())
                    };
                    b.symbol_compose(&token(n.opening_loc()), parts, &token(n.closing_loc()))
                }
            }
            Node::UndefNode { .. } => {
                let n = cast!(as_undef_node);
                let names = self.visit_all(&n.names())?;
                b.undef_method(&token(Some(n.keyword_loc())), names)
            }
            Node::UntilNode { .. } | Node::WhileNode { .. } => {
                let (kind, keyword, predicate, statements, do_loc, closing) =
                    if let Some(u) = node.as_until_node() {
                        (
                            "until",
                            u.until_keyword_loc(),
                            u.predicate(),
                            u.statements(),
                            u.do_keyword_loc(),
                            u.end_keyword_loc(),
                        )
                    } else {
                        let w = cast!(as_while_node);
                        (
                            "while",
                            w.while_keyword_loc(),
                            w.predicate(),
                            w.statements(),
                            w.do_keyword_loc(),
                            w.end_keyword_loc(),
                        )
                    };
                let predicate_end = predicate.location().end();
                let cond = self.must(&predicate)?;
                if node.location().start() == keyword.start() {
                    let do_t = match do_loc {
                        Some(d) => token(Some(d)),
                        None => {
                            let end = statements
                                .as_ref()
                                .map(|s| s.location().start())
                                .or_else(|| closing.as_ref().map(|c| c.start()))
                                .unwrap_or(predicate_end);
                            self.semicolon(predicate_end, end)
                        }
                    };
                    let body = self.statements(statements)?;
                    b.loop_(
                        kind,
                        &token(Some(keyword)),
                        cond,
                        &do_t,
                        body,
                        &token(closing),
                    )
                } else {
                    let body = self.statements(statements)?.ok_or("loop body")?;
                    b.loop_mod(kind, body, &token(Some(keyword)), cond)
                }
            }
            Node::WhenNode { .. } => {
                let n = cast!(as_when_node);
                let conditions = self.visit_all(&n.conditions())?;
                let then_t = match n.then_keyword_loc() {
                    Some(t) => token(Some(t)),
                    None => {
                        let last_end = n
                            .conditions()
                            .iter()
                            .last()
                            .map(|c| c.location().end())
                            .unwrap_or(n.when_keyword_loc().end());
                        match n.statements() {
                            Some(s) => self.semicolon(last_end, s.location().start()),
                            None => None,
                        }
                    }
                };
                let body = self.statements(n.statements())?;
                b.when(
                    &token(Some(n.when_keyword_loc())),
                    conditions,
                    &then_t,
                    body,
                )
            }
            Node::XStringNode { .. } => {
                let n = cast!(as_x_string_node);
                if slice(&n.opening_loc()).starts_with(b"<<") {
                    self.heredoc(node, n.opening_loc(), n.closing_loc(), Composed::XStr)?
                } else {
                    let opening_text = slice(&n.opening_loc()).to_vec();
                    let parts = if slice(&n.content_loc()).is_empty() {
                        Vec::new()
                    } else {
                        self.string_part(n.unescaped(), &n.content_loc(), Some(&opening_text))
                    };
                    b.xstring_compose(
                        &token(Some(n.opening_loc())),
                        parts,
                        &token(Some(n.closing_loc())),
                    )
                }
            }
            Node::YieldNode { .. } => {
                let n = cast!(as_yield_node);
                let args = self.arguments(n.arguments())?;
                b.keyword_cmd(
                    "yield",
                    &token(Some(n.keyword_loc())),
                    &token(n.lparen_loc()),
                    args,
                    &token(n.rparen_loc()),
                )
            }
            _ => return Err("unsupported node".to_string()),
        };
        Ok(Some(tree))
    }

    fn call(&mut self, node: &Node<'_>) -> Res<Tree> {
        let b = self.b;
        let n = node.as_call_node().expect("call");
        let name = n.name().as_slice().to_vec();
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
            match name.as_slice() {
                b"-@" => {
                    if let Some(receiver) = n.receiver() {
                        if receiver.as_integer_node().is_some()
                            || receiver.as_float_node().is_some()
                            || receiver.as_rational_node().is_some()
                            || receiver.as_imaginary_node().is_some()
                        {
                            return self.numeric(&receiver, n.message_loc());
                        }
                    }
                }
                b"!" => {
                    let receiver = self.visit_opt(n.receiver())?;
                    let call = b.not_op(
                        &token(n.message_loc()),
                        &token(n.opening_loc()),
                        receiver,
                        &token(n.closing_loc()),
                    );
                    return self.visit_block(call, block);
                }
                b"=~" => {
                    if let Some(receiver) = n.receiver() {
                        if receiver.as_regular_expression_node().is_some() {
                            let regexp = self.must(&receiver)?;
                            let arg = self.must(
                                &n.arguments()
                                    .and_then(|a| a.arguments().iter().next())
                                    .ok_or("match argument")?,
                            )?;
                            return Ok(b.match_op(regexp, &token(n.message_loc()), arg));
                        }
                    }
                }
                b"[]" => {
                    let receiver = self.must(&n.receiver().ok_or("index receiver")?)?;
                    let args = self.visit_nodes(&arguments)?;
                    let call = b.index(
                        receiver,
                        &token(n.opening_loc()),
                        args,
                        &token(n.closing_loc()),
                        false,
                    );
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
                        let receiver = self.must(&n.receiver().ok_or("index receiver")?)?;
                        let args = self.visit_nodes(&index_args)?;
                        let target = b.index(
                            receiver,
                            &token(n.opening_loc()),
                            args,
                            &token(n.closing_loc()),
                            true,
                        );
                        let value = self.must(&last)?;
                        return Ok(b.assign(target, &token(n.equal_loc()), value));
                    }
                }
                _ => {}
            }
        }
        let message = n.message_loc();
        let dot = token(n.call_operator_loc());
        let receiver = self.visit_opt(n.receiver())?;
        let call = if name.ends_with(b"=")
            && !message.as_ref().is_some_and(|m| slice(m).ends_with(b"="))
            && n.arguments().is_some()
            && block.is_none()
        {
            let target = b.attr_asgn(receiver, &dot, &token(message));
            let last = n
                .arguments()
                .expect("arguments")
                .arguments()
                .iter()
                .last()
                .ok_or("value")?;
            let value = self.must(&last)?;
            b.assign(target, &token(n.equal_loc()), value)
        } else {
            let args = self.visit_nodes(&arguments)?;
            let selector = message.map(|m| Token {
                value: name.clone(),
                range: srange(&m),
            });
            b.call_method(
                receiver,
                &dot,
                &selector,
                &token(n.opening_loc()),
                args,
                &token(n.closing_loc()),
            )
        };
        self.visit_block(call, block)
    }
}

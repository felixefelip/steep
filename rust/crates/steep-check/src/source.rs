//! `Steep::Source.parse` for a plain Ruby file: the tree with `#:` and `#$`
//! comments turned into `:assertion` and `:tapp` nodes, the annotations
//! mapped to the node whose lines hold them, and the `steep:ignore`
//! comments.

use std::collections::BTreeMap;
use steep_types::collections::HashMap;

use steep_syntax::builder::{Map, Range};
use steep_syntax::{Child, Comment, Tree};

use crate::annotation::{self, strip, Annotation};
use crate::factory::Factory;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum TypeComment {
    Assertion(Range),
    Application(Range),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Located {
    pub annotation: Annotation,
    pub range: Range,
    pub line: usize,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Ignore {
    Start(Range),
    End(Range),
    /// The keyword through the last diagnostic, and each diagnostic's name
    /// with the comma that follows it.
    Line(Range, Vec<(Range, Option<Range>)>),
}

pub struct Source {
    pub node: Option<Tree>,
    /// The annotations of each node, by its preorder index in `node`; `None`
    /// holds the annotations of a file with no tree.
    pub mapping: BTreeMap<Option<usize>, Vec<Located>>,
    pub comments: Vec<Comment>,
    /// Each ignore comment's whole range, and what it says.
    pub ignores: Vec<(Range, Ignore)>,
}

/// The line of each byte offset, as the parser gem and RBS count them.
pub struct Lines(Vec<usize>);

impl Lines {
    pub fn new(source: &[u8]) -> Lines {
        let mut starts = vec![0];
        starts.extend(
            source
                .iter()
                .enumerate()
                .filter(|(_, b)| **b == b'\n')
                .map(|(i, _)| i + 1),
        );
        Lines(starts)
    }

    pub fn line(&self, pos: u32) -> usize {
        self.0.partition_point(|&start| start <= pos as usize)
    }
}

type Comments = BTreeMap<usize, TypeComment>;

struct Ctx<'s> {
    source: &'s [u8],
    lines: Lines,
}

impl Ctx<'_> {
    fn first_line(&self, range: Range) -> usize {
        self.lines.line(range.begin)
    }

    fn last_line(&self, range: Range) -> usize {
        self.lines.line(range.end)
    }

    fn text(&self, range: Range) -> &[u8] {
        &self.source[range.begin as usize..range.end as usize]
    }
}

fn expression(node: &Tree) -> Option<Range> {
    node.loc.as_ref().and_then(|map| map.expression)
}

fn part(node: &Tree, name: &str) -> Option<Range> {
    node.loc.as_ref().and_then(|map| map.get(name))
}

fn child_nodes(node: &Tree) -> impl Iterator<Item = &Tree> {
    node.children.iter().filter_map(|child| match child {
        Child::Node(tree) => Some(tree),
        _ => None,
    })
}

/// Why `Source.parse` raises: a syntax error, or an annotation it cannot
/// read, with the byte range of the annotation's text.
#[derive(Clone, Debug, PartialEq)]
pub enum ParseError {
    Syntax(String),
    Annotation { message: String, range: Range },
}

impl std::fmt::Display for ParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ParseError::Syntax(message) | ParseError::Annotation { message, .. } => {
                f.write_str(message)
            }
        }
    }
}

impl From<ParseError> for String {
    fn from(error: ParseError) -> String {
        error.to_string()
    }
}

/// `Source.parse`: `Err` where Steep raises, for a syntax error or an
/// annotation it cannot read.
pub fn parse(source: &[u8], path: &str, factory: &mut Factory) -> Result<Source, ParseError> {
    let (node, comments) =
        steep_syntax::parse_with_comments(source, path).map_err(ParseError::Syntax)?;
    let ctx = Ctx {
        source,
        lines: Lines::new(source),
    };

    let mut annotations = Vec::new();
    let mut type_comments = Comments::new();
    for comment in comments.iter().filter(|c| c.inline) {
        let text = std::str::from_utf8(ctx.text(comment.range))
            .map_err(|e| ParseError::Syntax(e.to_string()))?;
        let content = text.strip_prefix('#').unwrap_or(text);
        let content = content.trim_start_matches(annotation::is_strip_space);
        let prefix = text.len() - content.len();
        let content = content.trim_end_matches(annotation::is_strip_space);
        let suffix = text.len() - content.len() - prefix;
        let range = Range::new(
            comment.range.begin + prefix as u32,
            comment.range.end - suffix as u32,
        );
        let line = ctx.first_line(range);

        let parsed = annotation::parse(content, factory).map_err(|error| {
            let at = range.begin as usize;
            ParseError::Annotation {
                message: error.message,
                range: Range::new((at + error.range.0) as u32, (at + error.range.1) as u32),
            }
        })?;
        if let Some(annotation) = parsed {
            annotations.push(Located {
                annotation,
                range,
                line,
            });
        } else if let Some(assertion) = type_assertion(content, range, factory) {
            type_comments.insert(line, assertion);
        } else if let Some(application) = type_application(content, range) {
            type_comments.insert(line, application);
        }
    }

    let node = node.map(|node| insert_type_node(node, &mut type_comments, &ctx));
    let mapping = map_annotations(node.as_ref(), annotations, &ctx);

    let ignores = comments
        .iter()
        .filter(|c| c.inline)
        .filter_map(|c| Some((c.range, ignore(ctx.text(c.range), c.range.begin)?)))
        .collect();

    Ok(Source {
        node,
        mapping,
        comments,
        ignores,
    })
}

impl Source {
    /// `Source#without_unrelated_defs`: the source without the methods `at`
    /// is not in, its annotations mapped to the nodes left.
    pub fn without_unrelated_defs(self, code: &[u8], at: u32) -> Source {
        let Some(mut node) = self.node else {
            return self;
        };
        crate::cursor::delete_unrelated_defs(&mut node, at);
        let ctx = Ctx {
            source: code,
            lines: Lines::new(code),
        };
        let annotations = self.mapping.into_values().flatten().collect();
        Source {
            mapping: map_annotations(Some(&node), annotations, &ctx),
            node: Some(node),
            comments: self.comments,
            ignores: self.ignores,
        }
    }
}

/// The annotations of each node of `node`; those of none of them, the
/// root's.
fn map_annotations(
    node: Option<&Tree>,
    mut annotations: Vec<Located>,
    ctx: &Ctx,
) -> BTreeMap<Option<usize>, Vec<Located>> {
    let mut mapping = BTreeMap::new();
    if let Some(node) = node {
        let mut index = HashMap::default();
        preorder(node, &mut index);
        let mut cm = Mapping {
            ctx,
            index: &index,
            mapping: &mut mapping,
        };
        cm.construct(node, &mut annotations, None);
    }
    if !annotations.is_empty() {
        mapping
            .entry(node.map(|_| 0))
            .or_insert_with(Vec::new)
            .extend(annotations);
    }
    mapping
}

/// `TypeAssertion.parse`: `: T`, where the rest of the comment is one type.
fn type_assertion(content: &str, range: Range, factory: &mut Factory) -> Option<TypeComment> {
    let rest = strip(content).strip_prefix(':')?;
    if rest.trim_start_matches(is_ruby_space).is_empty() {
        return None;
    }
    let type_str = content
        .strip_prefix(':')?
        .trim_start_matches(annotation::is_strip_space);
    steep_rbs::fragment::parse_type(type_str, true, factory.builder.types_mut())
        .ok()
        .flatten()
        .map(|_| TypeComment::Assertion(range))
}

/// `TypeApplication.parse`: `$ T, …`, read later.
fn type_application(content: &str, range: Range) -> Option<TypeComment> {
    let rest = content.strip_prefix('$')?;
    let rest = rest.trim_start_matches(is_ruby_space);
    (!rest.is_empty() && !rest.starts_with('\n')).then_some(TypeComment::Application(range))
}

/// Ruby's `\s`.
fn is_ruby_space(c: char) -> bool {
    matches!(c, '\t' | '\n' | '\x0B' | '\x0C' | '\r' | ' ')
}

/// `Source.attach_scope_annotations`: the sidecar's module-wide
/// annotations on the nodes their anchors name, where the node carries no
/// annotation of the same kind already. Each is located at its node's start.
pub fn attach_scope_annotations(
    source: &mut Source,
    code: &[u8],
    entry: &crate::postconditions::Raw,
    factory: &mut Factory,
) -> Result<(), ParseError> {
    let Some(node) = &source.node else {
        return Ok(());
    };
    let mut index = HashMap::default();
    preorder(node, &mut index);
    let lines = Lines::new(code);
    for (anchor, texts) in crate::module_self_types::scope_annotations(entry) {
        for target in crate::module_self_types::scope_nodes(node, code, &anchor) {
            let begin = expression(target).map_or(0, |r| r.begin);
            let key = Some(index[&(target as *const Tree)]);
            let had = source.mapping.contains_key(&key);
            let mut existing: Vec<std::mem::Discriminant<Annotation>> = source
                .mapping
                .get(&key)
                .map(|list| {
                    list.iter()
                        .map(|l| std::mem::discriminant(&l.annotation))
                        .collect()
                })
                .unwrap_or_default();
            for text in &texts {
                let content = text.strip_prefix('#').unwrap_or(text);
                let content = content.trim_matches(annotation::is_strip_space);
                let parsed = annotation::parse(content, factory).map_err(|error| {
                    ParseError::Annotation {
                        message: error.message,
                        range: Range::new(begin, begin),
                    }
                })?;
                let Some(annotation) = parsed else {
                    continue;
                };
                let kind = std::mem::discriminant(&annotation);
                if existing.contains(&kind) {
                    continue;
                }
                if had {
                    existing.push(kind);
                }
                source.mapping.entry(key).or_default().push(Located {
                    annotation,
                    range: Range::new(begin, begin),
                    line: lines.line(begin),
                });
            }
        }
    }
    Ok(())
}

fn preorder(node: &Tree, index: &mut HashMap<*const Tree, usize>) {
    let next = index.len();
    index.insert(node as *const Tree, next);
    for child in child_nodes(node) {
        preorder(child, index);
    }
}

fn map_child_node(node: Tree, mut f: impl FnMut(Tree) -> Tree) -> Tree {
    let Tree {
        kind,
        children,
        loc,
    } = node;
    let children = children
        .into_iter()
        .map(|child| match child {
            Child::Node(tree) => Child::Node(f(tree)),
            other => other,
        })
        .collect();
    Tree {
        kind,
        children,
        loc,
    }
}

/// `Source.adjust_location`: an expression stretched to its last child's
/// end.
fn adjust_location(mut node: Tree) -> Tree {
    let Some(end) = expression(&node).map(|e| e.end) else {
        return node;
    };
    let last = child_nodes(&node)
        .filter_map(|c| expression(c).map(|e| e.end))
        .max();
    if let Some(last) = last {
        if last > end {
            let map = node.loc.take().expect("location");
            let mut expression = map.expression.expect("expression");
            expression.end = last;
            node.loc = Some(map.with_expression(Some(expression)));
        }
    }
    node
}

fn assertion_node(node: Tree, comment: Range) -> Tree {
    let expression = expression(&node).expect("expression");
    let map = Map::new("", Some(Range::new(expression.begin, comment.end)), &[]);
    Tree {
        kind: "assertion",
        children: vec![Child::Node(node), Child::Comment(comment)],
        loc: Some(map),
    }
}

fn type_application_node(node: Tree, comment: Range) -> Tree {
    let expression = expression(&node).expect("expression");
    let end = if expression.end > comment.end {
        expression.end
    } else {
        comment.end
    };
    let map = Map::new("", Some(Range::new(expression.begin, end)), &[]);
    Tree {
        kind: "tapp",
        children: vec![Child::Node(node), Child::Comment(comment)],
        loc: Some(map),
    }
}

fn except(comments: &Comments, line: usize) -> Comments {
    let mut copy = comments.clone();
    copy.remove(&line);
    copy
}

fn is_attr(node: &Tree) -> bool {
    matches!(node.kind, "send" | "csend")
        && matches!(node.children.first(), Some(Child::Nil))
        && matches!(
            node.children.get(1),
            Some(Child::Sym(name)) if name == b"attr_reader" || name == b"attr_writer" || name == b"attr_accessor"
        )
}

/// `Source.sendish_node?`: the line of the selector of a call, or of the
/// call a block is given to.
fn sendish_line(node: &Tree, ctx: &Ctx) -> Option<usize> {
    let send = match node.kind {
        "send" | "csend" => node,
        "block" | "numblock" | "itblock" => {
            let send = node.node(0)?;
            if !matches!(send.kind, "send" | "csend") {
                return None;
            }
            send
        }
        _ => return None,
    };
    let selector = part(send, "selector");
    if send.node(0).is_some() {
        part(send, "dot")?;
    }
    selector.map(|s| ctx.first_line(s))
}

/// `Source.skip_arg_assertions`: `Data.define(…)` and `Struct.new(…)`.
fn skip_arg_assertions(node: &Tree) -> bool {
    if node.kind != "send" {
        return false;
    }
    let Some(receiver) = node.node(0) else {
        return false;
    };
    if receiver.kind != "const" {
        return false;
    }
    let top_level = match receiver.children.first() {
        Some(Child::Nil) => true,
        Some(Child::Node(parent)) => parent.kind == "cbase",
        _ => false,
    };
    let (Some(Child::Sym(name)), Some(Child::Sym(method))) =
        (receiver.children.get(1), node.children.get(1))
    else {
        return false;
    };
    top_level
        && ((name == b"Data" && method == b"define") || (name == b"Struct" && method == b"new"))
}

/// `Source.insert_type_node`. `comments` is shared, as Ruby shares the hash:
/// `skip_arg_assertions` deletes from it in place.
fn insert_type_node(node: Tree, comments: &mut Comments, ctx: &Ctx) -> Tree {
    if let Some(expr) = expression(&node) {
        let first_line = ctx.first_line(expr);
        let last_line = ctx.last_line(expr);
        if comments.range(first_line..=last_line).next().is_none() {
            return node;
        }
        match comments.get(&last_line).copied() {
            Some(TypeComment::Assertion(assertion)) => match node.kind {
                "lvasgn" | "ivasgn" | "gvasgn" | "cvasgn" | "casgn" | "return" | "break"
                | "next" | "def" | "defs" | "kwargs" | "when" => {}
                "pair" => {
                    let mut children = node.children.clone().into_iter();
                    let key = children.next();
                    let value = children.next();
                    let mut key_comments = except(comments, last_line);
                    let key = key.map(|k| insert_child(k, &mut key_comments, ctx));
                    let value = value.map(|v| insert_child(v, comments, ctx));
                    let node = Tree {
                        children: key.into_iter().chain(value).collect(),
                        ..node
                    };
                    return adjust_location(node);
                }
                "masgn" => {
                    let mut children = node.children.clone().into_iter();
                    let lhs = children.next();
                    let rhs = children.next().map(|r| insert_child(r, comments, ctx));
                    let node = Tree {
                        children: lhs.into_iter().chain(rhs).collect(),
                        ..node
                    };
                    return adjust_location(node);
                }
                "begin" if part(&node, "begin").is_some() => {
                    let mut child_assertions = except(comments, last_line);
                    let node =
                        map_child_node(node, |c| insert_type_node(c, &mut child_assertions, ctx));
                    return assertion_node(adjust_location(node), assertion);
                }
                "begin" => {}
                _ => {
                    let mut child_assertions = except(comments, last_line);
                    let attr = is_attr(&node);
                    let node =
                        map_child_node(node, |c| insert_type_node(c, &mut child_assertions, ctx));
                    let node = adjust_location(node);
                    return if attr {
                        node
                    } else {
                        assertion_node(node, assertion)
                    };
                }
            },
            _ => {
                if let Some(selector_line) = sendish_line(&node, ctx) {
                    if let Some(TypeComment::Application(application)) =
                        comments.get(&selector_line).copied()
                    {
                        let mut child_assertions = except(comments, selector_line);
                        let node = match node.kind {
                            "block" => {
                                let Tree {
                                    kind,
                                    children,
                                    loc,
                                } = node;
                                let mut children = children.into_iter();
                                let send = match children.next() {
                                    Some(Child::Node(send)) => {
                                        Child::Node(map_child_node(send, |c| {
                                            insert_type_node(c, &mut child_assertions, ctx)
                                        }))
                                    }
                                    other => other.expect("block call"),
                                };
                                let rest: Vec<Child> = children
                                    .map(|c| insert_child(c, &mut child_assertions, ctx))
                                    .collect();
                                Tree {
                                    kind,
                                    children: std::iter::once(send).chain(rest).collect(),
                                    loc,
                                }
                            }
                            "numblock" | "itblock" => {
                                let Tree {
                                    kind,
                                    children,
                                    loc,
                                } = node;
                                let mut children = children.into_iter();
                                let send = match children.next() {
                                    Some(Child::Node(send)) => {
                                        Child::Node(map_child_node(send, |c| {
                                            insert_type_node(c, &mut child_assertions, ctx)
                                        }))
                                    }
                                    other => other.expect("block call"),
                                };
                                let arg = children.next().expect("block parameter");
                                let body = children
                                    .next()
                                    .map(|c| insert_child(c, &mut child_assertions, ctx));
                                Tree {
                                    kind,
                                    children: [send, arg].into_iter().chain(body).collect(),
                                    loc,
                                }
                            }
                            _ => map_child_node(node, |c| {
                                insert_type_node(c, &mut child_assertions, ctx)
                            }),
                        };
                        return type_application_node(adjust_location(node), application);
                    }
                }
            }
        }
    }

    match node.kind {
        "class" | "module" => {
            let body_index = node.children.len() - 1;
            let Tree {
                kind,
                children,
                loc,
            } = node;
            let children = children
                .into_iter()
                .enumerate()
                .map(|(i, c)| {
                    if i == body_index {
                        insert_child(c, comments, ctx)
                    } else {
                        c
                    }
                })
                .collect();
            adjust_location(Tree {
                kind,
                children,
                loc,
            })
        }
        "def" | "defs" => {
            let args_index = if node.kind == "def" { 1 } else { 2 };
            let assertion_location = node
                .node(args_index)
                .and_then(expression)
                .or_else(|| part(&node, "name"))
                .expect("def location");
            let mut no_assertion = except(comments, ctx.last_line(assertion_location));
            let Tree {
                kind,
                children,
                loc,
            } = node;
            let body_index = children.len() - 1;
            let children = children
                .into_iter()
                .enumerate()
                .map(|(i, c)| {
                    if i == body_index {
                        insert_child(c, comments, ctx)
                    } else if kind == "defs" && i == 0 || i == args_index {
                        insert_child(c, &mut no_assertion, ctx)
                    } else {
                        c
                    }
                })
                .collect();
            adjust_location(Tree {
                kind,
                children,
                loc,
            })
        }
        _ => {
            if skip_arg_assertions(&node) {
                if let Some(expr) = expression(&node) {
                    let (first_line, last_line) = (ctx.first_line(expr), ctx.last_line(expr));
                    comments.retain(|&line, _| !(first_line < line && line < last_line));
                }
            }
            adjust_location(map_child_node(node, |c| insert_type_node(c, comments, ctx)))
        }
    }
}

fn insert_child(child: Child, comments: &mut Comments, ctx: &Ctx) -> Child {
    match child {
        Child::Node(tree) => Child::Node(insert_type_node(tree, comments, ctx)),
        other => other,
    }
}

struct Mapping<'a, 's> {
    ctx: &'a Ctx<'s>,
    index: &'a HashMap<*const Tree, usize>,
    mapping: &'a mut BTreeMap<Option<usize>, Vec<Located>>,
}

impl Mapping<'_, '_> {
    fn first_line(&self, range: Option<Range>) -> usize {
        self.ctx.first_line(range.expect("location"))
    }

    fn last_line(&self, range: Option<Range>) -> usize {
        self.ctx.last_line(range.expect("location"))
    }

    fn children(&mut self, node: &Tree, annotations: &mut Vec<Located>) {
        for child in child_nodes(node) {
            self.construct(child, annotations, None);
        }
    }

    fn ranged(
        &mut self,
        node: Option<&Tree>,
        annotations: &mut Vec<Located>,
        range: (usize, usize),
    ) {
        if let Some(node) = node {
            self.construct(node, annotations, Some(range));
        }
    }

    /// `Source.construct_mapping`.
    fn construct(
        &mut self,
        node: &Tree,
        annotations: &mut Vec<Located>,
        line_range: Option<(usize, usize)>,
    ) {
        let expr = expression(node);
        match node.kind {
            "if" => {
                let ternary = node.loc.as_ref().is_some_and(|m| m.class == "Ternary");
                let keyword = part(node, "keyword");
                let prefix = !ternary
                    && keyword.is_some()
                    && expr.map(|e| e.begin) == keyword.map(|k| k.begin);
                if !prefix {
                    self.children(node, annotations);
                } else {
                    let cond = node.node(0).expect("condition");
                    self.construct(cond, annotations, None);
                    let is_if = matches!(self.ctx.text(keyword.unwrap()), b"if" | b"elsif");
                    let begin = part(node, "begin");
                    let else_ = part(node, "else");
                    let after_cond = || {
                        begin
                            .map(|b| self.ctx.last_line(b))
                            .unwrap_or_else(|| self.last_line(expression(cond)))
                    };
                    let before_else = || {
                        else_
                            .map(|e| self.ctx.first_line(e))
                            .unwrap_or_else(|| self.last_line(expr))
                    };
                    let from_else = || (self.last_line(else_), self.last_line(expr));
                    let (then_range, else_range) = if is_if {
                        let then_range = (after_cond(), before_else());
                        let else_range = node.node(2).map(|_| from_else());
                        (Some(then_range), else_range)
                    } else {
                        let then_range = node.node(1).map(|_| from_else());
                        (then_range, Some((after_cond(), before_else())))
                    };
                    if let (Some(truthy), Some(range)) = (node.node(1), then_range) {
                        self.construct(truthy, annotations, Some(range));
                    }
                    if let (Some(falsy), Some(range)) = (node.node(2), else_range) {
                        self.construct(falsy, annotations, Some(range));
                    }
                }
            }
            "while" | "until" => {
                let keyword = part(node, "keyword");
                if expr.map(|e| e.begin) == keyword.map(|k| k.begin) {
                    let cond = node.node(0).expect("condition");
                    self.construct(cond, annotations, None);
                    if let Some(body) = node.node(1) {
                        let range = (
                            self.last_line(expression(cond)),
                            self.first_line(part(node, "end")),
                        );
                        self.construct(body, annotations, Some(range));
                    }
                } else {
                    self.children(node, annotations);
                }
            }
            "while_post" | "until_post" => {
                if let Some(cond) = node.node(0) {
                    self.construct(cond, annotations, None);
                }
                if let Some(body) = node.node(1) {
                    let range = (
                        self.first_line(expr),
                        self.first_line(part(node, "keyword")),
                    );
                    self.construct(body, annotations, Some(range));
                }
            }
            "case" => {
                if let Some(cond) = node.node(0) {
                    self.construct(cond, annotations, None);
                }
                let last = node.children.len() - 1;
                if let Some(else_node) = node.node(last) {
                    let range = (
                        self.last_line(part(node, "else")),
                        self.first_line(part(node, "end")),
                    );
                    self.construct(else_node, annotations, Some(range));
                }
                for when in node.children[1..last].iter().filter_map(|c| match c {
                    Child::Node(t) if t.kind == "when" => Some(t),
                    _ => None,
                }) {
                    self.construct(when, annotations, None);
                }
            }
            "when" => {
                let last = node.children.len() - 1;
                let mut last_cond = None;
                for operand in node.children[..last].iter().filter_map(|c| match c {
                    Child::Node(t) => Some(t),
                    _ => None,
                }) {
                    self.construct(operand, annotations, None);
                    last_cond = Some(operand);
                }
                if let Some(body) = node.node(last) {
                    let cond_end = part(node, "begin")
                        .map(|b| self.ctx.last_line(b))
                        .unwrap_or_else(|| {
                            self.last_line(expression(last_cond.expect("condition"))) + 1
                        });
                    let range = (cond_end, self.last_line(expression(body)));
                    self.construct(body, annotations, Some(range));
                }
            }
            "rescue" => {
                let last = node.children.len() - 1;
                let else_node = node.node(last);
                let range =
                    else_node.map(|_| (self.last_line(part(node, "else")), self.last_line(expr)));
                if let Some(range) = range {
                    self.ranged(else_node, annotations, range);
                }
                self.children(node, annotations);
            }
            _ => self.children(node, annotations),
        }

        let block_like = matches!(
            node.kind,
            "def"
                | "module"
                | "class"
                | "block"
                | "numblock"
                | "itblock"
                | "ensure"
                | "defs"
                | "resbody"
        );
        let (first, last) = if block_like {
            (self.first_line(expr), self.last_line(expr))
        } else {
            (0, 0)
        };
        let (associated, others): (Vec<Located>, Vec<Located>) = std::mem::take(annotations)
            .into_iter()
            .partition(|annotation| {
                if block_like {
                    first <= annotation.line && annotation.line < last
                } else {
                    line_range.is_some_and(|(b, e)| b <= annotation.line && annotation.line < e)
                }
            });
        *annotations = others;
        if !associated.is_empty() {
            let key = Some(self.index[&(node as *const Tree)]);
            self.mapping.entry(key).or_default().extend(associated);
        }
    }
}

const RUBY_SPACE: &[u8] = b"\t\n\x0B\x0C\r ";

fn is_word(text: &str, at: usize) -> bool {
    text[at..]
        .chars()
        .next()
        .is_some_and(|c| c.is_alphanumeric() || c == '_')
}

/// `AST::Ignore.parse`: a comment that is `steep:ignore:start`,
/// `steep:ignore:end`, or `steep:ignore` with the diagnostics it names.
fn ignore(text: &[u8], offset: u32) -> Option<Ignore> {
    let text = std::str::from_utf8(text).ok()?;
    let skip = |at: usize| {
        at + text[at..]
            .bytes()
            .take_while(|b| RUBY_SPACE.contains(b))
            .count()
    };
    let range = |begin: usize, end: usize| Range::new(offset + begin as u32, offset + end as u32);
    let keyword = |at: usize, word: &str| -> Option<usize> {
        let end = at + word.len();
        (text[at..].starts_with(word) && !is_word(text, end)).then_some(end)
    };
    let start = skip(text.strip_prefix('#').map(|_| 1)?);
    for (word, start_kind) in [("steep:ignore:start", true), ("steep:ignore:end", false)] {
        if let Some(end) = keyword(start, word) {
            if skip(end) != text.len() {
                return None;
            }
            let location = range(start, end);
            return Some(if start_kind {
                Ignore::Start(location)
            } else {
                Ignore::End(location)
            });
        }
    }
    let keyword_end = keyword(start, "steep:ignore")?;
    let mut at = skip(keyword_end);
    let mut diagnostics = Vec::new();
    loop {
        let bytes = text.as_bytes();
        if !bytes.get(at).is_some_and(|b| b.is_ascii_uppercase()) {
            break;
        }
        let name_end = at
            + 1
            + bytes[at + 1..]
                .iter()
                .take_while(|b| b.is_ascii_alphanumeric() || **b == b'_')
                .count();
        let name = range(at, name_end);
        at = skip(name_end);
        let comma = (bytes.get(at) == Some(&b',')).then(|| {
            at += 1;
            range(at - 1, at)
        });
        at = skip(at);
        diagnostics.push((name, comma));
        if comma.is_none() {
            break;
        }
    }
    if at != text.len() {
        return None;
    }
    let end = diagnostics
        .last()
        .map(|(name, comma)| comma.unwrap_or(*name).end)
        .unwrap_or(offset + keyword_end as u32);
    Some(Ignore::Line(
        Range::new(offset + start as u32, end),
        diagnostics,
    ))
}

impl Source {
    /// The canonical text `rust/scripts/steep_sources.rb` writes, in
    /// character offsets.
    pub fn render(&self, source: &[u8], factory: &Factory) -> String {
        let chars = steep_syntax::tree::char_offsets(source);
        let span = |r: Range| format!("{}-{}", chars[r.begin as usize], chars[r.end as usize]);
        let mut out = String::new();
        match &self.node {
            Some(node) => {
                let mut text = Vec::new();
                node.render_with(&mut text, Some(&chars));
                out.push_str(&String::from_utf8_lossy(&text));
            }
            None => out.push_str("nil"),
        }
        out.push('\n');
        for comment in &self.comments {
            out.push_str(&format!(
                "C {} {}\n",
                span(comment.range),
                if comment.inline { "inline" } else { "document" }
            ));
        }
        for (node, annotations) in &self.mapping {
            for located in annotations {
                let key = node.map_or("-".to_string(), |n| n.to_string());
                out.push_str(&format!("A {key} {} ", span(located.range)));
                located.annotation.render(factory, &mut out);
                out.push('\n');
            }
        }
        for (_, ignore) in &self.ignores {
            match ignore {
                Ignore::Start(r) => out.push_str(&format!("I start {}\n", span(*r))),
                Ignore::End(r) => out.push_str(&format!("I end {}\n", span(*r))),
                Ignore::Line(r, diagnostics) => {
                    out.push_str(&format!("I line {}", span(*r)));
                    for (name, comma) in diagnostics {
                        out.push_str(&format!(" {}", span(*name)));
                        if let Some(comma) = comma {
                            out.push_str(&format!(",{}", span(*comma)));
                        }
                    }
                    out.push('\n');
                }
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::annotation::tests::entries;
    use steep_rbs::definition::Builder;
    use steep_types::Types;

    fn read(code: &str) -> String {
        let mut types = Types::new();
        let entries = entries(&mut types);
        let mut factory = Factory::new(Builder::new(&entries, types));
        let source = parse(code.as_bytes(), "x.rb", &mut factory).expect("source");
        let mut out = source.render(code.as_bytes(), &factory);
        out.retain(|c| c != '\r');
        out.lines()
            .filter(|line| !line.starts_with("C "))
            .map(strip_maps)
            .collect::<Vec<_>>()
            .join("\n")
    }

    fn strip_maps(line: &str) -> String {
        let mut out = String::new();
        let mut depth = 0;
        for c in line.chars() {
            match c {
                '{' => depth += 1,
                '}' => depth -= 1,
                _ if depth == 0 => out.push(c),
                _ => {}
            }
        }
        out
    }

    #[test]
    fn an_assertion_wraps_the_value_its_line_ends_with() {
        assert_eq!(
            read("x = foo(1) #: Integer\n"),
            "(lvasgn :x (assertion (send nil :foo (int 1)) #12-21))"
        );
        assert_eq!(
            read("attr_reader :a #: Integer\n"),
            "(send nil :attr_reader (sym :a))"
        );
    }

    #[test]
    fn a_type_application_wraps_the_call_on_its_selector_line() {
        assert_eq!(
            read("foo.bar(1) #$ String\n"),
            "(tapp (send (send nil :foo) :bar (int 1)) #12-20)"
        );
    }

    #[test]
    fn an_annotation_belongs_to_the_innermost_body_holding_its_line() {
        assert_eq!(
            read("def m\n  # @type var x: Integer\n  x = 1\nend\n# @type var y: Integer\n"),
            "(def :m (args) (lvasgn :x (int 1)))\nA 0 10-30 VarType x (Name::Instance Integer)\nA 0 45-65 VarType y (Name::Instance Integer)"
        );
        assert_eq!(
            read("if a\n  # @type var x: Integer\n  x\nelse\n  y\nend\n"),
            "(if (send nil :a) (send nil :x) (send nil :y))\nA 2 9-29 VarType x (Name::Instance Integer)"
        );
    }

    #[test]
    fn reads_steep_ignore_comments() {
        assert_eq!(
            read("a # steep:ignore NoMethod, UnresolvedOverloading\n# steep:ignore:start\n# steep:ignore:startx\n"),
            "(send nil :a)\nI line 4-48 17-25,25-26 27-48\nI start 51-69"
        );
    }
}

//! Ruby source read with Prism into the tree the `parser` gem builds, with
//! each node's source map, as `Steep::Source.new_parser` reads it
//! (felixefelip/steep#818, Phase 2).

pub mod builder;
pub mod compile;
pub mod legacy;
pub mod tree;

use ruby_prism::{parse_with_options, Options, Version};

pub use tree::{Child, Tree};

/// `Steep::Source.new_parser.parse`: the tree of `source`, `None` for one
/// with no statements, or the first error Prism reports (Steep makes every
/// error fatal).
pub fn parse(source: &[u8], path: &str) -> Result<Option<Tree>, String> {
    parse_with_comments(source, path).map(|(tree, _)| tree)
}

/// A comment, by its byte range: `#` to the end of its line, or an
/// `=begin`/`=end` document.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Comment {
    pub range: builder::Range,
    pub inline: bool,
}

/// The first error Prism reports for `source`, and where, as
/// `Prism::Translation::Parser` raises it: `None` where it parses.
pub fn syntax_error(source: &[u8], path: &str) -> Option<(String, builder::Range)> {
    let options = Options::default()
        .filepath(path)
        .version(Version::CRuby3_4)
        .partial_script(true)
        .build();
    let result = parse_with_options(source, &options);
    let error = result.errors().next()?;
    let location = error.location();
    Some((
        String::from_utf8_lossy(error.message()).into_owned(),
        builder::Range::new(location.start(), location.end()),
    ))
}

/// `parse_with_comments`: the tree and every comment, in source order.
pub fn parse_with_comments(
    source: &[u8],
    path: &str,
) -> Result<(Option<Tree>, Vec<Comment>), String> {
    let options = Options::default()
        .filepath(path)
        .version(Version::CRuby3_4)
        .partial_script(true)
        .build();
    let result = parse_with_options(source, &options);
    if let Some(error) = result.errors().next() {
        return Err(String::from_utf8_lossy(error.message()).into_owned());
    }
    let comments = result
        .comments()
        .map(|comment| {
            let location = comment.location();
            Comment {
                range: builder::Range::new(location.start(), location.end()),
                inline: matches!(comment.type_(), ruby_prism::CommentType::InlineComment),
            }
        })
        .collect();
    let tree = compile::Compiler::new(source, path).visit(&result.node())?;
    Ok((tree, comments))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tree(source: &str) -> String {
        let mut out = Vec::new();
        parse(source.as_bytes(), "x.rb")
            .expect("parse")
            .expect("tree")
            .render(&mut out);
        String::from_utf8(out).expect("utf-8")
    }

    #[test]
    fn steeps_builder_flags_shape_the_tree() {
        assert_eq!(
            tree("foo(k: 1, &b)"),
            "(send nil :foo (kwargs (pair (sym :k) (int 1))) (block_pass (send nil :b)))"
        );
        assert_eq!(
            tree("-> (y) { y }"),
            "(block (lambda) (args (arg :y)) (lvar :y))"
        );
        assert_eq!(
            tree("[1].each { |z| z }"),
            "(block (send (array (int 1)) :each) (args (procarg0 :z)) (lvar :z))"
        );
        assert_eq!(
            tree("x[1] ||= 2"),
            "(or_asgn (send (send nil :x) :[] (int 1)) (int 2))"
        );
    }

    #[test]
    fn literals_conditions_and_heredocs_read_as_the_parser_gem_writes_them() {
        assert_eq!(tree("__FILE__"), "(str \"x.rb\")");
        assert_eq!(tree("\n__LINE__"), "(int 2)");
        assert_eq!(tree("-3.5e20"), "(float -3.5e+20)");
        assert_eq!(tree("-2i"), "(complex c:0-2i)");
        assert_eq!(
            tree("if /x/ then 1 end"),
            "(if (match_current_line (regexp (str \"x\") (regopt))) (int 1) nil)"
        );
        assert_eq!(
            tree("p(<<~E)\n  hi\n    #{a}\nE\n"),
            "(send nil :p (dstr (str \"hi\\n\") (str \"\\s\\s\") (begin (send nil :a)) (str \"\\n\")))"
        );
    }

    fn located(source: &str) -> String {
        let mut out = Vec::new();
        let chars = tree::char_offsets(source.as_bytes());
        parse(source.as_bytes(), "x.rb")
            .expect("parse")
            .expect("tree")
            .render_with(&mut out, Some(&chars));
        String::from_utf8(out).expect("utf-8")
    }

    #[test]
    fn source_maps_carry_every_component_in_character_offsets() {
        assert_eq!(
            located("x.y ||= 2"),
            "(or_asgn{Send|dot=1-2,expression=0-9,operator=4-7,selector=2-3} (send{Send|dot=1-2,expression=0-3,selector=2-3} (send{Send|expression=0-1,selector=0-1} nil :x) :y) (int{Operator|expression=8-9} 2))"
        );
        assert_eq!(
            located("\"é#{a}\""),
            "(dstr{Collection|begin=0-1,end=6-7,expression=0-7} (str{Collection|expression=1-2} \"é\") (begin{Collection|begin=2-4,end=5-6,expression=2-6} (send{Send|expression=4-5,selector=4-5} nil :a)))"
        );
        assert_eq!(
            located("def m(a, *r) = a"),
            "(def{MethodDefinition|assignment=13-14,expression=0-16,keyword=0-3,name=4-5} :m (args{Collection|begin=5-6,end=11-12,expression=5-12} (arg{Variable|expression=6-7,name=6-7} :a) (restarg{Variable|expression=9-11,name=10-11} :r)) (lvar{Variable|expression=15-16,name=15-16} :a))"
        );
    }

    #[test]
    fn a_syntax_error_is_an_error() {
        assert!(parse(b"def (", "x.rb").is_err());
    }
}

//! The canonical text of a parsed signature file, byte for byte what
//! `rust/scripts/canon.rb` renders from RBS's own AST.

pub fn signature(source: &str) -> Result<String, String> {
    let mut types = steep_types::Types::new();
    let signature = crate::ast::read(source, &mut types)?;
    Ok(crate::render::signature(&signature, &types))
}

#[cfg(test)]
mod tests {
    use super::signature;

    #[test]
    fn renders_declarations_members_and_types() {
        let text = signature(
            "# resolve-type-names: false\nuse Foo::Bar as B, Baz::*\nclass A[T] < Object\n  attr_reader x(@y): T\n  def f: [U] (Integer n, ?String, *Symbol, k: 1, ?o: \"s\") { (T) -> void } -> { a: :x, 'b' => bool? }\nend\n",
        )
        .unwrap();

        assert_eq!(
            text,
            "resolve_type_names false\n\
             use Foo::Bar as B, Baz::*\n\
             class A [(TypeParam T|invariant|0|000)] < Object[]\n  \
             attr_reader instance x @y - (Variable T)\n  \
             def instance f - 0\n    \
             | (MethodType U|1 (TypeParam U|invariant|0|000) (Function 1|1|1|0|k|o|0|n,~,~,~,~ (ClassInstance Integer) (ClassInstance String) (ClassInstance Symbol) (Literal i:1) (Literal s:s) (Record y:a,s:b (Literal y:x) (Optional  (Bool )))) (Block 10 (Function 1|0|0|0|||0|~ (Variable T) (Void ))))\n\
             end\n"
        );
    }

    #[test]
    fn a_bound_naming_a_later_parameter_reads_it_as_that_variable() {
        let text = signature("class C\n  def f: [A < Array[U], U] (A) -> A\nend\n").unwrap();

        assert!(
            text.contains("(TypeParam A|invariant|0|100 (ClassInstance Array (Variable U)))"),
            "{text}"
        );
    }
}

require_relative "test_helper"

# What the Ruby checker reads off a `Source`.
class SourceAnalysesTest < Minitest::Test
  include TestHelper
  include FactoryHelper

  # One analysis for the file, not one per method. A `TypeConstruction` is
  # built anew for every method body, so memoising it there charged the whole
  # file's AST once per method.
  def test_accumulators_are_analyzed_once_per_source
    source = Steep::Source.parse(<<~RUBY, path: Pathname("a.rb"), factory: RBS::Factory.new)
      class Scans
        def a
          parts = []
          parts << "a"
          parts.join(";")
        end

        def b
          parts = []
          parts << "b"
          parts.join(";")
        end
      end
    RUBY

    assert_equal 2, source.accumulators.at_reads.size
    assert_same source.accumulators, source.accumulators
  end

  def test_constants_are_analyzed_once_per_source
    source = Steep::Source.parse(<<~RUBY, path: Pathname("b.rb"), factory: RBS::Factory.new)
      class Reads
        KEPT = ["a"]
        GONE = ["b"]
        GONE = ["c"]

        def a = KEPT.include?("a")
        def b = KEPT.include?("b")
        def c = GONE.include?("c")
      end
    RUBY

    assert_equal 2, source.constants.size
    assert_same source.constants, source.constants
  end

  def test_only_defs_keeps_the_defs_given_and_the_ones_enclosing_them
    with_factory do |factory|
      source = Steep::Source.parse(<<~RUBY, path: Pathname("foo.rb"), factory: factory)
        module Macro
          def self.included(base)
            base.class_eval do
              def written = 1
            end
          end

          def other = 2
        end
      RUBY

      written = dig(source.node, 1, 0, 3, 2)
      assert_equal :written, written.children[0]

      assert_equal parse_ruby(<<~RUBY).node, Steep::Source::OnlyDefs.new(source, [written]).node
        module Macro
          def self.included(base)
            base.class_eval do
              def written = 1
            end
          end

          nil
        end
      RUBY
    end
  end

  def test_only_defs_drops_the_annotations_of_the_defs_it_removes
    with_factory do |factory|
      source = Steep::Source.parse(<<~RUBY, path: Pathname("foo.rb"), factory: factory)
        class Foo
          def kept
            # @type var x: Integer
            x = 1
          end

          def removed
            # @type var y: String
            y = ""
          end
        end
      RUBY

      kept = dig(source.node, 2, 0)
      pruned = Steep::Source::OnlyDefs.new(source, [kept])

      class_annotations = pruned.annotations(block: pruned.node, factory: factory, context: nil)
      assert_nil class_annotations.var_type(lvar: :y)
      method_annotations = pruned.annotations(block: dig(pruned.node, 2, 0), factory: factory, context: nil)
      refute_nil method_annotations.var_type(lvar: :x)
    end
  end

  def test_only_defs_keeps_the_analyses_of_the_whole_file
    source = Steep::Source.parse(<<~RUBY, path: Pathname("c.rb"), factory: RBS::Factory.new)
      class Reads
        KEPT = ["a"]
        GROWN = ["b"]

        def read = KEPT.include?("a") || GROWN.include?("b")
        def grow = GROWN << "c"
      end
    RUBY

    read = dig(source.node, 2, 2)
    pruned = Steep::Source::OnlyDefs.new(source, [read])

    assert_same source.constants, pruned.constants
    assert_equal 1, pruned.constants.size
  end
end

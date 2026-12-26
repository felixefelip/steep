require_relative "test_helper"
require_relative "specializations_project_helper"

# A `super` called with a block calls the method above the enclosing one, as a
# `super` without one does.
class SuperWithBlockTest < Minitest::Test
  include TestHelper
  include ShellHelper
  include SpecializationsProjectHelper

  PARENT = <<~RBS
    class Parent
      def required: (Integer) { (String) -> Symbol } -> String
      def keyword: (key: Integer) { (String) -> Symbol } -> String
      def overloaded: (Integer) { (Integer) -> Integer } -> Integer
                    | (String) { (String) -> String } -> String
    end
  RBS

  # The type of the `super` `definition` calls with a block, and the errors
  # reported, where the child declares a block and a return of its own.
  def check_child(parameters, definition)
    in_tmpdir do
      name = definition[/def (\w+)/, 1]
      write("sig/app.rbs", "#{PARENT}\nclass Child < Parent\n  def #{name}: #{parameters} ?{ (Integer) -> Integer } -> untyped\nend\n")
      typing = checked(setup_project, write("app/child.rb", "class Child < Parent\n  #{definition}\nend\n"))
      typed = typing.each_typing.filter_map { |node, type| type.to_s if %i[block numblock itblock].include?(node.type) }
      [typed.last, typing.errors.map { |error| [error.class.name.split("::").last, error.location.source] }]
    end
  end

  def test_a_bare_super_passes_the_arguments_on
    assert_equal ["::String", []], check_child("(Integer)", "def required(count) = super { |name| name.to_sym }")
    assert_equal ["::String", []], check_child("(Integer)", "def required(count) = super { _1.to_sym }")
    assert_equal ["::String", []], check_child("(Integer)", "def required(count) = super { it.to_sym }")
    assert_equal ["::String", []], check_child("(key: Integer)", "def keyword(key:) = super { |name| name.to_sym }")
  end

  def test_the_written_block_replaces_the_method_s
    assert_equal ["::String", []], check_child("(Integer)", "def required(count, &block) = super { |name| name.to_sym }")
  end

  def test_an_explicit_super_is_checked_against_the_method_above
    assert_equal ["::String", []], check_child("(Integer)", "def required(count) = super(1) { |name| name.to_sym }")
    assert_equal ["::Integer", []], check_child("(Integer)", "def overloaded(value) = super(1) { |count| count + 1 }")
    assert_equal(
      ["::String", [["BlockBodyTypeMismatch", "{ |name| name.size }"]]],
      check_child("(Integer)", "def required(count) = super(1) { |name| name.size }")
    )
    assert_equal [["UnexpectedPositionalArgument", "2"]], check_child("(Integer)", "def required(count) = super(1, 2) { |name| name.to_sym }")[1]
  end

  def test_a_bare_super_with_an_unnamed_parameter_checks_the_block_alone
    assert_equal ["::String", []], check_child("(*Integer)", "def required(*) = super { |name| name.to_sym }")
    assert_equal(
      ["::String", [["BlockBodyTypeMismatch", "{ |name| name.size }"]]],
      check_child("(*Integer)", "def required(*) = super { |name| name.size }")
    )
    assert_equal ["(::Integer | ::String)", []], check_child("(*Integer)", "def overloaded(*) = super { |value| value.anything }")
  end

  def test_a_super_with_nothing_above_is_reported
    assert_equal [["UnexpectedSuper", "super"]], check_child("()", "def missing = super { |count| count }")[1]
    assert_equal [["UnexpectedSuper", "super()"]], check_child("()", "def missing = nil\n  super() { |count| count }")[1]
  end

  def test_the_call_runs_the_parent_s_body
    in_tmpdir do
      write("sig/app.rbs", <<~RBS)
        class Store
          @name: Symbol?
          def keep: (untyped name) { () -> untyped } -> untyped
          def fetch: (untyped key) { (untyped) -> untyped } -> untyped
        end

        class NamedStore < Store
          def keep: (untyped name) { () -> untyped } -> untyped
          def fetch: (untyped key) { (untyped) -> untyped } -> untyped
          def first: () -> untyped
        end
      RBS
      write("app/app.rb", <<~RUBY)
        class Store
          def keep(name)
            @name = name
            yield
          end

          def fetch(key)
            yield key
          end
        end

        class NamedStore < Store
          def keep(name)
            super(:given) { 1 }
            @name
          end

          def fetch(key)
            super { |found| found }
          end

          def first = fetch(:id) { |x| x }
        end
      RUBY
      recorded = Steep::Specializations::Runner.run(setup_project)

      assert_equal ["(:given)"], arguments_of(recorded, "Store#keep")
      assert_equal ["(:id)"], arguments_of(recorded, "Store#fetch")
      assert_equal ["(:id)"], arguments_of(recorded, "NamedStore#fetch")
      refute recorded.key?("NamedStore#keep")
    end
  end

  def test_the_class_states_a_call_carries_are_read_off_the_arguments_it_passes
    in_tmpdir do
      write("sig/app.rbs", "#{PARENT}\nclass Child < Parent\n  def required: (Integer) { (String) -> Symbol } -> String\nend\n")
      typing = checked(setup_project, write("app/child.rb", <<~RUBY))
        class Child < Parent
          def required(count)
            super(1) { |name| name.to_sym }
            super { |name| name.to_sym }
          end
        end
      RUBY
      passed = typing.each_typing.filter_map do |node, _|
        Steep::ObjectStates::ClassStates.call_arguments(typing, node).map { |argument| argument.to_a } if node.type == :block
      end

      assert_equal [[[1]], [[:count]]], passed
    end
  end

  # The arguments `key` was checked under, without the block each came with.
  def arguments_of(recorded, key) = recorded.fetch(key).keys.map { |arguments| arguments.sub(/ &\{\h+\}\z/, "") }
end

require_relative "test_helper"
require_relative "specializations_project_helper"

class ClassNewAnswersASubclassTest < Minitest::Test
  include TestHelper
  include ShellHelper
  include SpecializationsProjectHelper

  RBS = <<~RBS
    class Relation
      def initialize: (Symbol model) -> void
      def model: () -> Symbol
    end
    module Mixin
    end
    class P
      def subclass: () -> untyped
      def built: () -> untyped
      def with_block: () -> untyped
      def through_a_local: () -> untyped
      def of_object: () -> untyped
      def of_a_module: () -> untyped
      def its_name: () -> untyped
      def same_as_its_superclass: () -> untyped
    end
  RBS

  def types(extra = "")
    in_tmpdir do
      write("sig/p.rbs", RBS)
      write("app/p.rb", <<~RUBY)
        class P
          def subclass = Class.new(Relation)
          def built = Class.new(Relation).new(:m)
          def with_block = Class.new(Relation) { include Mixin }.new(:m).model
          def through_a_local = (klass = Relation; Class.new(klass).new(:m))
          def of_object = Class.new
          def of_a_module = Class.new(Mixin)
          def its_name = Class.new(Relation).name
          def same_as_its_superclass = Class.new(Relation).equal?(Relation)
        end
        #{extra}
      RUBY
      return body_types(setup_project, current_dir + "app/p.rb")
    end
  end

  def test_class_new_answers_a_class_object_of_its_superclass
    found = types

    assert_equal "anonymous_class(::Relation)", found.fetch("subclass")
    assert_equal "::Relation", found.fetch("built")
    assert_equal "::Symbol", found.fetch("with_block")
    assert_equal "::Relation", found.fetch("through_a_local")
    assert_equal "anonymous_class(::Object)", found.fetch("of_object")
  end

  def test_reflections_do_not_take_it_for_its_superclass
    found = types

    assert_equal "::String", found.fetch("its_name")
    assert_equal "bool", found.fetch("same_as_its_superclass")
  end

  def test_a_module_is_no_superclass
    assert_equal "::Class", types.fetch("of_a_module")
  end

  def test_a_new_the_project_writes_on_class_declines
    assert_equal "::Class", types("class Class\n  def self.new(*) = super\nend").fetch("subclass")
  end
end

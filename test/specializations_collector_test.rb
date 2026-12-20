require_relative "test_helper"
require_relative "specializations_project_helper"

class SpecializationsCollectorTest < Minitest::Test
  include TestHelper
  include ShellHelper
  include SpecializationsProjectHelper

  def test_a_call_the_checker_synthesizes_is_in_no_definition
    source = Steep::Source.parse("class A\n  def self.a = 1\nend\n", path: Pathname("a.rb"), factory: nil)
    definitions = Steep::Specializations::Collector.definitions(source).to_a
    synthesized = Parser::AST::Node.new(:send, [nil, :inherited])

    assert_nil Steep::Specializations::Collector.enclosing(definitions, synthesized)
  end

  SUPERS = <<~'RUBY'
    class Base
      def first(key) = key
      def second(key) = key
    end

    class Child < Base
      def first(key)
        super
      end

      def second(key)
        super
      end
    end
  RUBY

  def test_an_explicit_super_is_written_as_its_own_zsuper_among_supers_alike
    in_tmpdir do
      write("sig/app.rbs", <<~RBS)
        class Base
          def first: (Integer key) -> Integer
          def second: (Integer key) -> Integer
        end

        class Child < Base
        end
      RBS
      typing = checked(setup_project, write("app/child.rb", SUPERS))

      refute_empty typing.explicit_supers
      typing.explicit_supers.each do |zsuper, explicit|
        assert_same zsuper, Steep::Specializations::Collector.written_super(typing, explicit)
      end
    end
  end
end

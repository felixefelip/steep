require_relative "test_helper"
require_relative "specializations_project_helper"

class ExitKeepsAssignedIvarsTest < Minitest::Test
  include TestHelper
  include ShellHelper
  include SpecializationsProjectHelper

  RBS = <<~RBS
    class Model
      self.@memo: Object?
      self.@cache: Hash[Symbol, Symbol]?
      def self.memo: () -> Object
      def self.fill: () -> void
      def self.read: () -> Symbol
      def self.build: () -> Symbol
    end
    class Post < Model
    end
    module Helper
      def self.change: (Hash[Symbol, Symbol] h) -> void
    end
  RBS

  def built(fill)
    in_tmpdir do
      write("sig/app.rbs", RBS)
      write("app/app.rb", <<~RUBY)
        module Helper
          def self.change(h)
            h[:a] = :changed
          end
        end

        class Model
          def self.memo = @memo ||= Object.new

          def self.fill
            #{fill}
          end

          def self.read = @cache[:a]

          def self.build
            fill
            name = read
            memo
            name
          end
        end

        class Post < Model
          build
        end
      RUBY
      postconditions = Steep::Postconditions::Runner.new(setup_project)
      postconditions.write(postconditions.run)
      return Steep::Specializations::Runner.new(setup_project).run.fetch("Model.build", {})["() on singleton(::Post) with {@memo: nil}"]
    end
  end

  def test_an_ivar_assigned_on_every_path_is_left_whatever_the_body_was_entered_with
    assert_equal ":filled", built("@cache = { a: :filled }")
  end

  def test_an_ivar_assigned_on_some_paths_is_left_unknown
    assert_nil built("@cache = { a: :filled } if rand > 0.5")
  end

  def test_an_ivar_assigned_after_a_return_is_left_unknown
    assert_nil built("return if rand > 0.5\n@cache = { a: :filled }")
  end

  def test_an_assigned_hash_is_left_as_the_body_wrote_into_it
    assert_equal ":filled", built("@cache = { a: :other }\n@cache[:a] = :filled")
  end

  def test_an_assigned_hash_handed_to_a_call_is_left_unknown
    assert_nil built("@cache = { a: :filled }\nHelper.change(@cache)")
  end
end

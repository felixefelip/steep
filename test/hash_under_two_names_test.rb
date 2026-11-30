require_relative "test_helper"
require_relative "specializations_project_helper"

class HashUnderTwoNamesTest < Minitest::Test
  include TestHelper
  include ShellHelper
  include SpecializationsProjectHelper

  RBS = <<~RBS
    module Cache : Class
      @cache: Hash[untyped, Symbol]?
      def build_cache: () -> void
      def overwrite: () -> void
      def names: () -> Array[Symbol]
      def proxy_name: () -> Symbol
    end
    class Base
      extend Cache
      self.@memo: Object?
      def self.memo: () -> Object
      def self.build: () -> void
    end
    class Comment < Base
    end
  RBS

  def chunks(build_cache)
    in_tmpdir do
      write("sig/app.rbs", RBS)
      write("app/app.rb", <<~RUBY)
        module Cache
          def build_cache
            #{build_cache}
            nil
          end

          def overwrite
            @cache[:proxy] = :overwritten
          end

          def proxy_name = @cache[:proxy]

          def names = [:first, :proxy].reverse
        end

        class Base
          extend Cache
          @memo = nil

          def self.memo = @memo ||= Object.new

          def self.build
            build_cache
            name = proxy_name
            memo
            class_eval "def \#{name}; end"
          end
        end

        class Comment < Base
          build
        end
      RUBY
      postconditions = Steep::Postconditions::Runner.new(setup_project)
      postconditions.write(postconditions.run)
      runner = Steep::Specializations::Runner.new(setup_project)
      runner.run
      return runner.evals.values.flat_map { |found| found.map { |chunk| chunk&.source } }
    end
  end

  def test_a_write_through_the_local_reaches_the_ivar_assigned_with_it
    assert_equal ["def proxy; end"], chunks("@cache = cache = {}\ncache[:proxy] = :proxy")
  end

  def test_a_write_through_the_ivar_reaches_the_local_assigned_with_it
    assert_equal ["def first_second; end"], chunks("@cache = cache = {}\n@cache[:proxy] = :first\nfirst = cache[:proxy]\ncache[:proxy] = :\"\#{first}_second\"")
  end

  def test_the_ivar_holds_what_the_local_held_at_its_last_mention
    assert_equal ["def proxy; end"], chunks("cache = {}\ncache[:proxy] = :proxy\n@cache = cache")
  end

  def test_a_local_mentioned_after_the_ivar_takes_it_is_not_followed
    assert_equal [nil], chunks("cache = {}\n@cache = cache\ncache[:proxy] = :late")
  end

  def test_a_call_that_moves_the_ivar_leaves_both_unknown
    assert_equal [nil], chunks("@cache = cache = {}\ncache[:proxy] = :proxy\noverwrite\ncache[:proxy] = :proxy")
  end

  def test_an_ivar_assigned_again_is_not_linked
    assert_equal ["def other; end"], chunks("@cache = cache = {}\n@cache = { proxy: :other }\ncache[:proxy] = :proxy")
  end

  def test_a_write_through_the_local_in_each_pass_reaches_the_ivar
    assert_equal ["def proxy; end"], chunks("@cache = cache = {}\n[:first, :proxy].each { |key| cache[key] = key }")
  end

  def test_a_write_through_the_local_in_passes_that_are_not_known_leaves_both_unknown
    assert_equal [nil], chunks("@cache = cache = { proxy: :before }\nnames.each { |key| cache[key] = :after }")
  end
end

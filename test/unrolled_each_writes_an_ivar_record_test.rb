require_relative "test_helper"
require_relative "specializations_project_helper"

class UnrolledEachWritesAnIvarRecordTest < Minitest::Test
  include TestHelper
  include ShellHelper
  include SpecializationsProjectHelper

  RBS = <<~RBS
    module Cache : Class
      @cache: Hash[untyped, Symbol]?
      def build_cache: () -> void
      def proxy_name: () -> Symbol
    end
    class Base
      extend Cache
      self.@memo: Object?
      def self.memo: () -> Object
      def self.names: () -> Array[Symbol]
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
          end

          def proxy_name = @cache[:proxy]
        end

        class Base
          extend Cache
          @memo = nil

          def self.memo = @memo ||= Object.new
          def self.names = [:relation, :proxy].reverse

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

  def test_each_pass_writes_under_its_own_key
    assert_equal ["def proxy_class; end"], chunks("@cache = {}\n[:relation, :proxy].each { |key| @cache[key] = :\"\#{key}_class\" }")
  end

  def test_a_later_pass_overwrites_an_earlier_one
    assert_equal ["def second; end"], chunks("@cache = {}\n[:first, :second].each { |value| @cache[:proxy] = value }")
  end

  def test_passes_that_are_not_known_leave_it_unknown
    assert_equal [nil], chunks("@cache = { proxy: :before }\nBase.names.each { |key| @cache[key] = :after }")
  end
end

require_relative "test_helper"
require_relative "specializations_project_helper"

class ClassObjectRecordKeyTest < Minitest::Test
  include TestHelper
  include ShellHelper
  include SpecializationsProjectHelper

  RBS = <<~RBS
    class Relation
    end
    class CollectionProxy < Relation
    end
    module Cache : Class
      @cache: Hash[untyped, untyped]?
      def build_cache: () -> void
      def proxy_name: () -> untyped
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

  def chunks(build_cache, read)
    in_tmpdir do
      write("sig/app.rbs", RBS)
      write("app/app.rb", <<~RUBY)
        class Relation
        end

        class CollectionProxy < Relation
        end

        module Cache
          def build_cache
            #{build_cache}
            nil
          end

          def proxy_name = #{read}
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

  STORES = "@cache = {}\n@cache[Relation] = :relation\n@cache[CollectionProxy] = :proxy"

  def test_a_read_by_a_class_answers_what_was_stored_under_it
    assert_equal ["def proxy; end"], chunks(STORES, "@cache[CollectionProxy]")
  end

  def test_a_subclass_is_a_key_of_its_own
    assert_equal ["def false; end"], chunks("@cache = {}\n@cache[Relation] = :relation", "@cache.key?(CollectionProxy)")
  end

  def test_a_delete_by_a_class_removes_its_entry
    assert_equal ["def false; end"], chunks("#{STORES}\n@cache.delete(Relation)", "@cache.key?(Relation)")
  end

  def test_each_pass_over_classes_stores_under_the_class_it_runs_for
    assert_equal ["def collectionproxy; end"], chunks("@cache = {}\n[Relation, CollectionProxy].each { |klass| @cache[klass] = :\"\#{klass.name.downcase}\" }", "@cache[CollectionProxy]")
  end
end

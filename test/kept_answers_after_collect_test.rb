require_relative "test_helper"
require_relative "specializations_project_helper"

class KeptAnswersAfterCollectTest < Minitest::Test
  include TestHelper
  include ShellHelper
  include SpecializationsProjectHelper

  THREAD = <<~'RUBY'
    class Thread
      def self.current
        @__rbs_infer__main ||= allocate
      end

      def [](key)
        locals = @__rbs_infer__locals
        return nil unless locals

        case key
        when Symbol then locals[key]
        else locals[key.to_str.to_sym]
        end
      end

      def []=(key, value)
        id = case key
             when Symbol then key
             else key.to_str.to_sym
             end
        if value.nil?
          @__rbs_infer__locals&.delete(id)
          return nil
        end

        (@__rbs_infer__locals ||= Hash.new)[id] = value
      end
    end
  RUBY

  SETTINGS = <<~'RUBY'
    class Table
      def initialize
        @rows = {}
      end

      def put(key, value)
        @rows[key] ||= []
        @rows[key] << value
        nil
      end
    end

    module Settings
      @@table = nil

      def self.table
        @@table ||= Table.new
        Thread.current[:settings] || @@table
      end

      def self.table=(table)
        @@table = table
        Thread.current[:settings] = @@table
      end
    end

    Settings.table.put(:a, 1)
  RUBY

  RBS = <<~RBS
    class Thread
      self.@__rbs_infer__main: Thread?
      @__rbs_infer__locals: Hash[untyped, untyped]?

      def []: (:settings key) -> untyped | ...
      def []=: (:settings key, untyped value) -> untyped | ...
    end

    class Table
      @rows: Hash[Symbol, Array[Integer]]
      def initialize: () -> void
      def put: (Symbol key, Integer value) -> nil
    end

    module Settings
      def self.table: () -> Table
      def self.table=: (Table table) -> Table
    end
  RBS

  POSTCONDITIONS = <<~YAML
    ---
    version: 1
    postconditions:
    - class: Thread
      method: "[]="
      effects:
        may_write:
        - "@__rbs_infer__locals"
    - class: Thread
      method: current
      effects:
        may_write:
        - "@__rbs_infer__main"
  YAML

  def thread_reads_per_check
    reads = [] #: Array[Array[String]]
    in_tmpdir do
      write("sig/app.rbs", RBS)
      write("app/settings.rb", SETTINGS)
      write("app/thread.rb", THREAD)
      write("sig/generated/.steep_postconditions.yml", POSTCONDITIONS)
      runner = Steep::Specializations::Runner.new(setup_project)
      runner.singleton_class.prepend(recording_thread_reads(reads))
      runner.run
    end
    reads
  end

  def recording_thread_reads(reads)
    Module.new do
      define_method(:type_check) do |*args|
        super(*args).tap do |typing|
          next unless typing && args[2].path.basename.to_s == "settings.rb"

          unread = @sites&.instance_variable_get(:@unread) || Set[]
          sites = Steep::Specializations::Collector.call_sites(typing, overrides: @overrides, unread: ->(key) { unread.include?(key) })
          reads << sites.fetch("Thread#[]", []).map(&:key)
        end
      end
    end
  end

  def test_a_check_after_collect_reads_the_state_a_receiver_recorded_there_leaves
    first, *later = thread_reads_per_check

    assert_equal ["(:settings)"], first
    refute_empty later.flatten
    assert(later.flatten.all? { |key| key.include?("@__rbs_infer__locals: nil") }, later.inspect)
  end
end

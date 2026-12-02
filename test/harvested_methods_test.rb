require_relative "test_helper"
require_relative "specializations_project_helper"

class HarvestedMethodsTest < Minitest::Test
  include TestHelper
  include ShellHelper
  include SpecializationsProjectHelper

  def store_project(store_rbs:, attr_ruby:, base_ruby:, block_return: "untyped", value_rbs: "1 | 2")
    write("sig/base.rbs", <<~RBS)
      class Base
        self.@generated_methods: Module?
        def self.generated_methods: () -> Module
        def self.define_reader: (Symbol name) -> untyped
        def self.pluralize: () -> untyped
        #{store_rbs}
      end
      class Widget < Base
      end
      module Attr
        def self.redefine: (untyped owner, Symbol name, #{value_rbs} value) -> void
        def self.redefine_method: (untyped owner, Symbol | String name) { (?) -> #{block_return} } -> void
      end
    RBS
    write("app/attr.rb", attr_ruby)
    write("app/base.rb", <<~RUBY)
      class Base
        #{base_ruby}

        def self.generated_methods
          @generated_methods ||= begin
            mod = const_set(:GeneratedMethods, Module.new)
            include mod
            mod
          end
        end

        def self.define_reader(name)
          pluralize
          generated_methods.class_eval "def \#{name}; 1; end"
        end
      end

      class Widget < Base
        define_reader :size
      end
    RUBY
    setup_project
  end

  FORWARDED = <<~RUBY
    module Attr
      def self.redefine(owner, name, value)
        redefine_method(owner.singleton_class, name) { value }
      end

      def self.redefine_method(owner, name, &block)
        owner.define_method(name, &block)
      end
    end
  RUBY

  def test_a_store_defined_through_forwarded_frames_keeps_the_memo
    in_tmpdir do
      project = store_project(
        store_rbs: "def self.__store: () -> untyped",
        attr_ruby: FORWARDED,
        base_ruby: "def self.pluralize = __store\n  Attr.redefine(self, :__store, 1)"
      )
      runner = Steep::Specializations::Runner.new(project)
      runner.run

      assert_equal ["module GeneratedMethods\nend", nil], runner.evals.fetch("app/base.rb:20:2").map { |chunk| chunk&.source }
    end
  end

  def test_a_call_whose_block_does_not_fit_its_declaration_still_runs_the_method_it_names
    in_tmpdir do
      project = store_project(
        store_rbs: "def self.__store: () -> untyped",
        attr_ruby: FORWARDED,
        base_ruby: "def self.pluralize = __store\n  Attr.redefine(self, :__store, 1)",
        block_return: "String"
      )
      runner = Steep::Specializations::Runner.new(project)
      runner.run

      assert_equal ["module GeneratedMethods\nend", nil], runner.evals.fetch("app/base.rb:20:2").map { |chunk| chunk&.source }
    end
  end

  def test_a_defined_block_reads_the_local_it_closes_over_as_its_frame_has_it
    in_tmpdir do
      project = store_project(
        store_rbs: "def self.__store: () -> untyped",
        attr_ruby: FORWARDED,
        base_ruby: "def self.pluralize = __store\n  Attr.redefine(self, :__store, 1)"
      )
      methods = Steep::Specializations::Runner.new(project).run

      assert_equal ["1"], methods.fetch("Base.__store").values.uniq
    end
  end

  def test_a_local_another_block_of_the_frame_assigns_is_read_widened
    in_tmpdir do
      project = store_project(
        store_rbs: "def self.__store: () -> untyped\n  def self.__store=: (untyped) -> untyped",
        attr_ruby: <<~RUBY,
          module Attr
            def self.redefine(owner, name, value)
              redefine_method(owner.singleton_class, name) { value }
              redefine_method(owner.singleton_class, :"\#{name}=") { |new_value| value = new_value }
            end

            def self.redefine_method(owner, name, &block)
              owner.define_method(name, &block)
            end
          end
        RUBY
        base_ruby: "def self.pluralize = __store\n  Attr.redefine(self, :__store, 1)"
      )
      runner = Steep::Specializations::Runner.new(project)
      methods = runner.run

      assert_equal ["::Integer"], methods.fetch("Base.__store").values.uniq
      assert_equal ["module GeneratedMethods\nend", nil], runner.evals.fetch("app/base.rb:20:2").map { |chunk| chunk&.source }
    end
  end

  def test_one_block_defining_two_methods_closes_over_each_call_s_value
    in_tmpdir do
      project = store_project(
        store_rbs: "def self.__a: () -> untyped\n  def self.__b: () -> untyped",
        attr_ruby: FORWARDED,
        base_ruby: "def self.pluralize = [__a, __b]\n  Attr.redefine(self, :__a, 1)\n  Attr.redefine(self, :__b, 2)"
      )
      methods = Steep::Specializations::Runner.new(project).run

      assert_equal ["1"], methods.fetch("Base.__a").values.uniq
      assert_equal ["2"], methods.fetch("Base.__b").values.uniq
    end
  end

  def test_one_method_two_calls_define_closes_over_the_frame_s_declaration
    in_tmpdir do
      project = store_project(
        store_rbs: "def self.__a: () -> untyped",
        attr_ruby: FORWARDED,
        base_ruby: "def self.pluralize = __a\n  Attr.redefine(self, :__a, 1)\n  Attr.redefine(self, :__a, 2)"
      )
      methods = Steep::Specializations::Runner.new(project).run

      assert_equal ["(1 | 2)"], methods.fetch("Base.__a").values.uniq
    end
  end

  def test_a_store_no_signature_names_is_written_for_its_declaration
    in_tmpdir do
      project = store_project(
        store_rbs: "",
        attr_ruby: FORWARDED.sub("{ value }", "{ |given = nil, *rest, key:| value }"),
        base_ruby: "def self.pluralize = 1\n  Attr.redefine(self, :__store, 1)"
      )
      runner = Steep::Specializations::Runner.new(project)
      runner.write(runner.run)

      expected = { "Base.__store" => { "params" => "(?untyped given, *untyped rest, key: untyped)", "returns" => "untyped", "block" => "app/attr.rb:3:4" } }
      assert_equal expected, runner.defined_methods
      assert_equal({ "version" => 1, "methods" => expected }, YAML.safe_load((current_dir + "sig/generated/.steep_defined_methods.yml").read))
    end
  end

  def test_a_declared_store_is_written_with_what_its_calls_return
    in_tmpdir do
      project = store_project(
        store_rbs: "def self.__store: () -> untyped",
        attr_ruby: FORWARDED,
        base_ruby: "def self.pluralize = __store\n  Attr.redefine(self, :__store, 1)"
      )
      runner = Steep::Specializations::Runner.new(project)
      runner.run

      assert_equal({ "Base.__store" => { "params" => "()", "returns" => "1", "block" => "app/attr.rb:3:4" } }, runner.defined_methods)
    end
  end

  def test_only_what_a_call_site_runs_for_certain_defines_a_method
    in_tmpdir do
      project = store_project(
        store_rbs: "def self.__store: () -> untyped",
        attr_ruby: <<~'RUBY',
          module Attr
            def self.redefine(owner, name, value)
              redefine_method(owner, name) { value } if owner.frozen?
              redefine_method(owner.singleton_class, name) { value }
              redefine_method(owner.singleton_class, "#{name}=") do |new_value|
                Attr.redefine(self, name, new_value)
              end
            end

            def self.redefine_method(owner, name, &block)
              owner.define_method(name, &block)
            end
          end
        RUBY
        base_ruby: "def self.pluralize = __store\n  Attr.redefine(self, :__store, 1)"
      )
      runner = Steep::Specializations::Runner.new(project)
      runner.run

      assert_equal ["Base.__store", "Base.__store="], runner.defined_methods.keys.sort
    end
  end

  def test_a_self_handed_on_from_a_class_method_is_the_class_that_hands_it
    in_tmpdir do
      base_ruby = "def self.pluralize = __store\n  def self.setup = Attr.redefine(self, :__store, 1)\n  setup"

      assert_equal ["Base.__store"], defined_keys(base_ruby: base_ruby, store_rbs: "def self.__store: () -> untyped\n  def self.setup: () -> untyped")
    end
  end

  def test_an_ordinary_check_reads_a_found_block_as_the_method_it_defines
    in_tmpdir do
      project = store_project(
        store_rbs: "def self.__store: () -> untyped\n  def self.__store=: (untyped) -> untyped",
        attr_ruby: <<~'RUBY',
          module Attr
            def self.redefine(owner, name, value)
              redefine_method(owner.singleton_class, name) { value }
              redefine_method(owner.singleton_class, "#{name}=") do |new_value|
                Attr.redefine(self, name, new_value)
              end
            end

            def self.redefine_method(owner, name, &block)
              owner.define_method(name, &block)
            end
          end
        RUBY
        base_ruby: "def self.pluralize = __store\n  Attr.redefine(self, :__store, 1)"
      )
      runner = Steep::Specializations::Runner.new(project)
      runner.write(runner.run)
      project.reload_specializations!

      typing = checked(project, current_dir + "app/attr.rb")
      call = typing.method_calls.keys.find { |node| node.children[1] == :redefine && node.children[2]&.type == :self }
      assert_equal "singleton(::Base)", typing.self_type_of_call(node: call).to_s
    end
  end

  def test_a_found_block_reports_only_what_the_method_it_defines_finds
    in_tmpdir do
      project = store_project(
        store_rbs: "def self.__store: () -> untyped\n  def self.__store=: (untyped) -> untyped",
        attr_ruby: <<~'RUBY',
          module Attr
            def self.redefine(owner, name, value)
              redefine_method(owner.singleton_class, name) { value }
              redefine_method(owner.singleton_class, "#{name}=") do |new_value|
                pluralize
                1 + ""
                Attr.redefine(self, name, new_value)
              end
            end

            def self.redefine_method(owner, name, &block)
              owner.define_method(name, &block)
            end
          end
        RUBY
        base_ruby: "def self.pluralize = __store\n  Attr.redefine(self, :__store, 1)"
      )
      runner = Steep::Specializations::Runner.new(project)
      runner.write(runner.run)
      project.reload_specializations!

      typing = checked(project, current_dir + "app/attr.rb")
      assert_equal [[6, "1 + \"\""]], typing.errors.map { |error| [error.location.line, error.location.source] }
    end
  end

  def test_a_block_parameter_of_the_same_name_does_not_assign_the_local
    in_tmpdir do
      project = store_project(
        store_rbs: "def self.__store: () -> untyped\n  def self.__other: (untyped) -> untyped",
        attr_ruby: FORWARDED.sub("redefine_method(owner.singleton_class, name) { value }", "redefine_method(owner.singleton_class, name) { value }\n    redefine_method(owner.singleton_class, :__other) { |value| value = 2 }"),
        base_ruby: "def self.pluralize = __store\n  Attr.redefine(self, :__store, 1)"
      )
      methods = Steep::Specializations::Runner.new(project).run

      assert_equal ["1"], methods.fetch("Base.__store").values.uniq
    end
  end

  def defined_keys(attr_ruby: FORWARDED, base_ruby: "def self.pluralize = 1\n  Attr.redefine(self, :__store, 1)", store_rbs: "")
    runner = Steep::Specializations::Runner.new(store_project(store_rbs: store_rbs, attr_ruby: attr_ruby, base_ruby: base_ruby))
    runner.run
    runner.defined_methods.keys
  end

  def test_a_block_forwarded_anonymously_defines_the_method
    in_tmpdir do
      attr_ruby = FORWARDED.sub("def self.redefine_method(owner, name, &block)\n    owner.define_method(name, &block)", "def self.redefine_method(owner, name, &)\n    owner.define_method(name, &)")

      assert_equal ["Base.__store"], defined_keys(attr_ruby: attr_ruby)
    end
  end

  def test_a_proc_a_local_holds_defines_the_method
    in_tmpdir do
      attr_ruby = FORWARDED.sub("redefine_method(owner.singleton_class, name) { value }", "reader = proc { value }\n    owner.singleton_class.define_method(name, &reader)")

      assert_equal ["Base.__store"], defined_keys(attr_ruby: attr_ruby)
    end
  end

  def test_a_define_method_on_the_implicit_receiver_defines_the_method_on_self
    in_tmpdir do
      base_ruby = "def self.pluralize = 1\n  def self.def_store(name, value) = define_method(name) { value }\n  def_store(:__store, 1)"

      assert_equal ["Base#__store"], defined_keys(base_ruby: base_ruby, store_rbs: "def self.def_store: (Symbol name, untyped value) -> untyped")
    end
  end

  def test_a_define_method_reached_once_per_element_of_an_each_defines_each_method
    in_tmpdir do
      base_ruby = "def self.pluralize = 1\n  def self.stores(*names)\n    names.each { |name| Attr.redefine(self, name, 1) }\n  end\n  stores(:__store, :__other)"

      assert_equal ["Base.__other", "Base.__store"], defined_keys(base_ruby: base_ruby, store_rbs: "def self.stores: (*Symbol names) -> untyped").sort
    end
  end

  CLASS_ATTRIBUTE = <<~RUBY
    module Attr
      def self.redefine(owner, name, value)
        redefine_method(owner.singleton_class, name) { value }
        redefine_method(owner.singleton_class, :"\#{name}=") do |new_value|
          if owner.equal?(self)
            value = new_value
          else
            Attr.redefine(self, name, new_value)
          end
        end
      end

      def self.redefine_method(owner, name, &block)
        owner.define_method(name, &block)
      end
    end
  RUBY

  def test_a_store_written_on_a_subclass_defines_the_subclass_s_own
    in_tmpdir do
      write("sig/gadget.rbs", "class Gadget < Base\n  def self.read: () -> untyped\n  def self.__store: () -> untyped\nend\n")
      write("app/gadget.rb", "class Gadget < Base\n  self.__store = \"x\"\n  def self.read = __store\nend\nGadget.read\n")
      project = store_project(
        store_rbs: "def self.__store: () -> untyped\n  def self.__store=: (untyped) -> untyped",
        attr_ruby: CLASS_ATTRIBUTE,
        base_ruby: "def self.pluralize = 1\n  Attr.redefine(self, :__store, 1)"
      )
      runner = Steep::Specializations::Runner.new(project)
      methods = runner.run

      assert_equal ["Base.__store", "Base.__store=", "Gadget.__store", "Gadget.__store="], runner.defined_methods.keys.sort
      assert_equal ["::String"], methods.fetch("Gadget.read").values.uniq
    end
  end

  def test_a_store_written_on_a_subclass_through_a_method_defines_the_subclass_s_own
    in_tmpdir do
      write("sig/gadget.rbs", "class Gadget < Base\n  def self.read: () -> untyped\n  def self.__store: () -> untyped\nend\n")
      write("app/gadget.rb", "class Gadget < Base\n  self.store = \"x\"\n  def self.read = __store\nend\nGadget.read\n")
      project = store_project(
        store_rbs: "def self.__store: () -> untyped\n  def self.__store=: (untyped) -> untyped\n  def self.store=: (untyped) -> untyped",
        attr_ruby: CLASS_ATTRIBUTE,
        base_ruby: "def self.pluralize = 1\n  def self.store=(value)\n    self.__store = value\n  end\n  Attr.redefine(self, :__store, 1)"
      )
      runner = Steep::Specializations::Runner.new(project)
      runner.run

      assert_equal ["Base.__store", "Base.__store=", "Gadget.__store", "Gadget.__store="], runner.defined_methods.keys.sort
    end
  end

  def test_a_store_written_through_a_method_handed_each_subclass_defines_each_subclass_s_own
    in_tmpdir do
      write("sig/base.rbs", <<~RBS)
        module Attr
          def self.redefine: (untyped owner, Symbol name, untyped value) -> void
          def self.redefine_method: (untyped owner, Symbol | String name) { (?) -> untyped } -> void
        end
        module Registry
          def self.add: (singleton(Base) owner, Symbol name) -> untyped
        end
        class Base
          def self.store: () -> Hash[Symbol, Integer]
          def self.store=: (Hash[bot, bot]) -> untyped
          def self.__store: () -> untyped
          def self.__store=: (untyped) -> untyped
          def self.add_record: (Symbol) -> untyped
        end
        class Gadget < Base
        end
        class Gizmo < Base
        end
      RBS
      write("app/attr.rb", CLASS_ATTRIBUTE)
      write("app/base.rb", <<~RUBY)
        module Registry
          def self.add(owner, name)
            owner.store = owner.store.merge(name => 1)
          end
        end

        class Base
          def self.store = __store
          def self.store=(value)
            self.__store = value
          end
          def self.add_record(name) = Registry.add(self, name)
          Attr.redefine(self, :__store, {})
        end

        class Gadget < Base
          add_record :comments
        end

        class Gizmo < Base
          add_record :tags
        end
      RUBY
      runner = Steep::Specializations::Runner.new(setup_project)
      runner.run

      assert_equal ["Base.__store", "Base.__store=", "Gadget.__store", "Gadget.__store=", "Gizmo.__store", "Gizmo.__store="], runner.defined_methods.keys.sort
    end
  end

  def test_a_store_a_subclass_declares_but_has_not_defined_yet_runs_the_one_it_inherits
    in_tmpdir do
      write("sig/gadget.rbs", "class Gadget < Base\n  def self.read: () -> untyped\n  def self.__store: () -> untyped\n  def self.__store=: (untyped) -> untyped\nend\n")
      write("app/gadget.rb", "class Gadget < Base\n  self.store = \"x\"\n  def self.read = __store\nend\nGadget.read\n")
      project = store_project(
        store_rbs: "def self.__store: () -> untyped\n  def self.__store=: (untyped) -> untyped\n  def self.store=: (untyped) -> untyped",
        attr_ruby: CLASS_ATTRIBUTE,
        base_ruby: "def self.pluralize = 1\n  def self.store=(value)\n    self.__store = value\n  end\n  Attr.redefine(self, :__store, 1)"
      )
      runner = Steep::Specializations::Runner.new(project)
      runner.run

      assert_equal ["Base.__store", "Base.__store=", "Gadget.__store", "Gadget.__store="], runner.defined_methods.keys.sort
    end
  end

  def inherited_store_methods
    in_tmpdir do
      write("sig/gadget.rbs", "class Reflection\nend\nclass Gadget < Base\n  def self.read: () -> untyped\n  def self.__store: () -> untyped\n  def self.__store=: (untyped) -> untyped\nend\n")
      write("app/gadget.rb", "class Reflection\nend\nclass Gadget < Base\n  add :comments\n  def self.read = __store\nend\nGadget.read\n")
      project = store_project(
        store_rbs: "def self.__store: () -> untyped\n  def self.__store=: (untyped) -> untyped\n  def self.store: () -> untyped\n  def self.store=: (untyped) -> untyped\n  def self.add: (Symbol) -> untyped",
        attr_ruby: CLASS_ATTRIBUTE,
        base_ruby: <<~RUBY.gsub("\n", "\n  "),
          def self.pluralize = 1
          def self.store = __store
          def self.store=(value)
            self.__store = value
          end
          def self.add(name)
            self.store = store.except(name).merge!(name => Reflection.new)
          end
          Attr.redefine(self, :__store, {})
        RUBY
        value_rbs: "untyped"
      )
      runner = Steep::Specializations::Runner.new(project)
      [runner.run, runner.defined_methods]
    end
  end

  def test_a_subclass_s_state_stands_after_a_write_through_the_store_it_inherits
    in_tmpdir do
      write("sig/gadget.rbs", <<~RBS)
        class Store
          @backend: Hash[untyped, untyped]
          def initialize: () -> void
          def []: (untyped key) -> untyped
          def []=: (untyped key, untyped value) -> untyped
        end
        class Reflection
        end
        class Gadget < Base
          def self.__store: () -> untyped
          def self.__store=: (untyped) -> untyped
        end
        class Probe
          @owner: singleton(Gadget)
          def initialize: (singleton(Gadget) owner) -> void
          def klass: () -> untyped
        end
        class App
          def self.run: () -> untyped
        end
      RBS
      write("app/gadget.rb", <<~RUBY)
        class Store
          def initialize
            @backend = {}
          end

          def [](key) = @backend[key]

          def []=(key, value)
            @backend[key] = value
          end
        end
        class Reflection
        end
        class Gadget < Base
        end
        class Probe
          def initialize(owner)
            @owner = owner
          end

          def klass = @owner.send(:compute, "a")
        end
        class App
          def self.run
            Gadget.add(:comments)
            Probe.new(Gadget).klass
          end
        end
      RUBY
      project = store_project(
        store_rbs: <<~RBS.gsub("\n", "\n  "),
          self.@cache: Store
          def self.inherited: (untyped) -> untyped
          def self.compute: (String name) -> untyped
          def self.__store: () -> untyped
          def self.__store=: (untyped) -> untyped
          def self.store: () -> untyped
          def self.store=: (untyped) -> untyped
          def self.add: (Symbol) -> untyped
        RBS
        attr_ruby: CLASS_ATTRIBUTE,
        base_ruby: <<~RUBY.gsub("\n", "\n  "),
          def self.inherited(subclass)
            super
            subclass.instance_variable_set(:@cache, Store.new)
          end
          def self.compute(name)
            found = @cache[name]
            return found if found

            value = "X\#{name}"
            @cache[name] = value
            value
          end
          def self.pluralize = 1
          def self.store = __store
          def self.store=(value)
            self.__store = value
          end
          def self.add(name)
            self.store = store.except(name).merge!(name => Reflection.new)
          end
          Attr.redefine(self, :__store, {})
        RUBY
        value_rbs: "untyped"
      )
      postconditions = Steep::Postconditions::Runner.new(project)
      postconditions.write(postconditions.run)
      runner = Steep::Specializations::Runner.new(setup_project)
      runner.run

      assert_equal '"Xa"', runner.declarations["Probe#klass"]
    end
  end

  def test_a_subclass_s_store_holds_the_hash_written_from_the_one_it_inherits
    assert_equal ["{ :comments => ::Reflection }"], inherited_store_methods[0].fetch("Gadget.__store").values.uniq
  end

  def test_a_found_reader_returns_what_its_calls_under_the_subclass_return
    assert_equal "{ :comments => ::Reflection }", inherited_store_methods[1].fetch("Gadget.__store").fetch("returns")
  end

  def test_a_found_writer_is_checked_with_the_frame_that_defined_it
    writes = inherited_store_methods[0].fetch("Gadget.__store=")

    assert_equal ["({ :comments => ::Reflection })"], writes.keys.map { _1.sub(/ with .*/, "") }.uniq
  end

  def test_a_name_that_turns_literal_in_a_later_generation_defines_the_method
    in_tmpdir do
      base_ruby = "def self.pluralize = 1\n  def self.store_name(name) = name\n  def self.def_store(name) = define_method(store_name(name)) { 1 }\n  def_store(:__store)"
      store_rbs = "def self.store_name: (Symbol name) -> Symbol\n  def self.def_store: (Symbol name) -> untyped"

      assert_equal ["Base#__store"], defined_keys(base_ruby: base_ruby, store_rbs: store_rbs)
    end
  end
end

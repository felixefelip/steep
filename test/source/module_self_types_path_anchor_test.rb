require_relative "../test_helper"
require "tmpdir"

# A file can declare two modules with one leaf name — `Reflection::ClassMethods`
# and `Delegation::ClassMethods` — and a leaf anchor names the first of them.
class Steep::Source::ModuleSelfTypesPathAnchorTest < Minitest::Test
  include TestHelper
  include FactoryHelper

  M = Steep::Source::ModuleSelfTypes

  HOMONYMS = <<~RUBY
    module Example
      module Reflection
        module ClassMethods
          def reflect(name)
            name
          end
        end
      end

      module Delegation
        module ClassMethods
          def create(model)
            model
          end
        end
      end
    end
  RUBY

  def test_a_path_anchor_names_one_of_two_homonym_modules
    table = { "a.rb" => { "modules" => [
      { "anchor" => "Example::Reflection::ClassMethods", "annotations" => ["# @type instance: singleton(Base)"] },
      { "anchor" => "Example::Delegation::ClassMethods", "annotations" => ["# @type instance: singleton(Relation)"] }
    ] } }

    with_sidecar(table) do
      source = parse_source(HOMONYMS, path: Pathname("a.rb"))
      reflection, delegation = source.node.children[1].children.map { |mod| mod.children[1] }

      assert_equal ["singleton(Base)"], (source.mapping[reflection] || []).map { |a| a.type.to_s }
      assert_equal ["singleton(Relation)"], (source.mapping[delegation] || []).map { |a| a.type.to_s }
    end
  end

  def test_inject_places_a_path_anchor_in_the_module_it_names
    result = M.inject(HOMONYMS, annotations: ["# @type instance: singleton(Relation)"], anchor: "Example::Delegation::ClassMethods")
    lines = result.lines

    annotation = lines.index { |l| l.include?("@type instance") }
    assert_operator annotation, :>, lines.index { |l| l.include?("module Delegation") }
    assert_operator annotation, :<, lines.rindex("  end\n")
  end

  def test_inject_gives_each_homonym_its_own_copy_of_one_annotation
    code = [
      ["Example::Delegation::ClassMethods", "# @type instance: singleton(Base)"],
      ["Example::Reflection::ClassMethods", "# @type instance: singleton(Base)"]
    ].reduce(HOMONYMS) { |src, (anchor, line)| M.inject(src, annotations: [line], anchor: anchor) }

    assert_equal 2, code.scan("# @type instance: singleton(Base)").size
    assert_equal code, M.inject(code, annotations: ["# @type instance: singleton(Base)"], anchor: "Example::Reflection::ClassMethods")
  end

  def test_inject_defs_places_a_path_anchor_in_the_module_it_names
    result = M.inject_defs(HOMONYMS, defs: { "create" => "singleton(Relation)", "reflect" => "singleton(Base)" },
                                     anchor: "Example::Delegation::ClassMethods")

    assert_match(/def create\(model\).*@type self: singleton\(Relation\)/, result)
    refute_includes result, "@type self: singleton(Base)"
  end

  def test_paths_of_reads_the_module_a_path_anchor_names
    entry = { "modules" => [{ "anchor" => "Example::Foo", "paths" => { "bazinga" => [{ "when" => { "x" => "A" }, "self" => "B" }] } }] }

    refute_nil M.paths_of(entry, "::Example::Foo", :bazinga)
    assert_nil M.paths_of(entry, "::Other::Foo", :bazinga)
  end

  private

  def with_sidecar(table)
    Dir.mktmpdir do |dir|
      Dir.chdir(dir) do
        FileUtils.mkdir_p(File.dirname(M::DEFAULT_SIDECAR_PATH))
        File.write(M::DEFAULT_SIDECAR_PATH, YAML.dump(table))
        M.reset!
        yield
      end
    end
  ensure
    M.reset!
  end

  def parse_source(code, path:)
    previous = ENV["STEEP_MODULE_CONVENTION"]
    ENV["STEEP_MODULE_CONVENTION"] = "1"
    result = nil
    with_factory({}) { |factory| result = Steep::Source.parse(code, path: path, factory: factory) }
    result
  ensure
    ENV["STEEP_MODULE_CONVENTION"] = previous
  end
end

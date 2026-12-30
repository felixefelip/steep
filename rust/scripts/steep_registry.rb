# Records what `Project::LiteralMethodRegistry` blocks, for `registry_check`
# to replay: every registry `test/literal_method_registry_test.rb` builds, and
# the one `LiteralMethodRegistry.build` makes of each project named.
#
# usage: ruby steep_registry.rb <out.txt> [project dir...]
# out.txt:
#   T <table>
#   W <key>                         each key the table watches
#   O <key>                         each key of its `ENTRIES`
#   M <core class> <key>            its `method_keys_for` each of `CORE_CLASSES`
#   X <key> <dependency>            an entry's `depends_on`
#   D <name>                        `ReflectionIntrinsics.dispatched_names`
#   G <name>                        a test case, or a project's directory
#   I <hex source> | F <path>       a source ingested, inline or by its path under the project
#   Q                               `resolve_mixins` with mixins pending
#   P                               the registry copied (`dup`) at this point
#   B <key>                         after the ops: `to_set`, sorted
#   N <name>                        `blocked_names`, sorted
#   .
$LOAD_PATH.unshift File.expand_path("../../lib", __dir__)
require "steep/ruby_checker"

Registry = Steep::Project::LiteralMethodRegistry
RECORDED = []
ROOT = [nil]

Registry.prepend(Module.new do
  def ingest_source(content, path_name: "(source)")
    (@__ops ||= RECORDED.push(self).last.then { [] }) << ingest_op(content, path_name)
    super
  end

  def initialize_copy(original)
    super
    ops = original.instance_variable_get(:@__ops) || []
    @__ops = [*ops, "P"]
    RECORDED << self
  end

  private

  def ingest_op(content, path_name)
    root = ROOT[0]
    if root && path_name.start_with?("#{root}/") && File.read(path_name) == content
      "F #{path_name.delete_prefix("#{root}/")}"
    else
      "I #{content.unpack1("H*")}"
    end
  end

  def resolve_mixins
    (@__ops ||= RECORDED.push(self).last.then { [] }) << "Q" unless @mixins.empty?
    super
  end
end)

OUT = File.open(ARGV.shift, "w")
Registry::TABLES.each do |table|
  OUT.puts "T #{table.name}"
  table.watched_keys.sort.each { OUT.puts "W #{_1}" }
  table::ENTRIES.keys.sort.each { OUT.puts "O #{_1}" }
  Registry::CORE_CLASSES.sort.each { |owner| table.method_keys_for(owner).sort.each { OUT.puts "M #{owner} #{_1}" } }
  table::ENTRIES.sort.each do |key, entry|
    entry.depends_on.each { OUT.puts "X #{key} #{_1}" } if entry.respond_to?(:depends_on) && entry.depends_on
  end
end
Steep::ReflectionIntrinsics.dispatched_names.sort.each { OUT.puts "D #{_1}" }

def write(name, registry)
  ops = registry.instance_variable_get(:@__ops) || []
  OUT.puts "G #{name}"
  ops.each { OUT.puts _1 }
  set = registry.to_set
  names = registry.blocked_names
  set.sort.each { OUT.puts "B #{_1}" }
  names.map(&:to_s).sort.each { OUT.puts "N #{_1}" }
  OUT.puts "."
end

require "minitest"
Minitest.class_variable_set(:@@installed_at_exit, true)
Minitest.seed = 1
require_relative "../../test/literal_method_registry_test"
Minitest::Runnable.runnables.replace([LiteralMethodRegistryTest])
Minitest.run(["--seed", "1"]) or abort "the registry tests fail"
RECORDED.each_with_index { |registry, index| write("test #{index}", registry) }

ARGV.each do |dir|
  RECORDED.clear
  Dir.chdir(dir) do
    ROOT[0] = Dir.pwd
    project = Steep::Project.new(steepfile_path: Pathname("#{Dir.pwd}/Steepfile"))
    Steep::Project::DSL.parse(project, File.read("Steepfile"), filename: "Steepfile")
    registry = Registry.build(project)
    write(dir, registry)
  end
end
OUT.close

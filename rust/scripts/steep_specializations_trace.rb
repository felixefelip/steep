# Runs `Specializations::Runner` over a project, writes the three sidecars
# it writes into <out dir>, and traces every check it makes, in order, for
# `steep_check` to trace its own the same way.
#
# usage: ruby steep_specializations_trace.rb <project dir> <trace.txt> <out dir>
# Run with the project's own bundle and this repository's `lib` first on
# the load path, as `steep check` would run there.
#
# trace.txt:
#   C <path> <whole|pruned|nil>    a check of the file at <path>, relative
#     A <offset> <key> <argument key>   each body it substitutes
#     R <offset> <type>            what each substituted body returns
#     E <offset> <exit>            the exit each one recorded, as the sidecar spells it
#     S <key> <argument key>       each tuple its call sites supply
#     X <class> <ivar> <type>      each class exit it left
#   .
#   F <key> <argument key> <type>  each entry a generation settled on, then
#   G                              the end of the generation
#   V <key> <selves>               each method's selves `call_site_unions` records
#   D <key> <type>                 each declaration `call_site_unions` finds
# Types are written with `to_s`, keys and texts JSON-quoted.
require "steep/ruby_checker"
require "json"

Dir.chdir(ARGV[0])
class Probe; include Steep::Drivers::Utils::DriverHelper; attr_accessor :steepfile; def stdout = $stderr; end
project = Probe.new.load_config
TRACE = File.open(ARGV[1], "w")
OUT_DIR = Pathname(ARGV[2]).expand_path
OUT_DIR.mkpath

def q(text) = JSON.generate(text.to_s.gsub("#{Dir.pwd}/", ""))

Steep::Specializations::Runner.prepend(Module.new do
  private

  def type_check(context, store, source, active)
    typing = super
    path = @project.relative_path(source.path)
    checked = checked_source(source, active)
    TRACE.puts "C #{q(path)} #{typing.nil? ? "nil" : checked.equal?(source) ? "whole" : "pruned"}"
    definitions = Steep::Specializations::Collector.definitions(source)
    active.each do |node_key, arguments|
      file, offset, harvested = node_key
      next unless file == source.path.to_s

      key = harvested || definitions.find { |_, def_node| def_node.loc.expression.begin_pos == offset }&.first
      TRACE.puts "A #{offset} #{q(key)} #{q(arguments.key)}"
      next unless typing

      def_node = definitions.each_value.find { |node| node.loc.expression.begin_pos == offset } or next
      type = returned_type(typing, def_node, key)
      TRACE.puts "R #{offset} #{type ? q(type) : "-"}"
      exit = typing.exit_ivars_of(node: def_node)
      TRACE.puts "E #{offset} #{JSON.generate(Steep::Specializations.sidecar_exit(exit))}" if exit
    end
    if typing
      # What the run has memoized of `@sites.unread`, without asking for it:
      # the first ask memoizes it, so asking here would fix it before
      # `collect` has read the bodies.
      unread = @sites&.instance_variable_get(:@unread) || Set[]
      Steep::Specializations::Collector.call_sites(typing, overrides: @overrides, unread: ->(key) { unread.include?(key) }).each do |key, tuples|
        tuples.each { |arguments| TRACE.puts "S #{q(key)} #{q(arguments.key)}" }
      end
      typing.class_exits.each do |name, ivars|
        ivars.each { |ivar, type| TRACE.puts "X #{q(name)} #{q(ivar)} #{q(type)}" }
      end
    end
    TRACE.puts "."
    typing
  end

  def call_site_unions(*)
    before = @selves.dup
    super.tap do |declarations|
      @selves.each { |key, selves| TRACE.puts "V #{q(key)} #{q(selves.join(", "))}" unless before[key] == selves }
      declarations.each { |key, type| TRACE.puts "D #{q(key)} #{q(type)}" }
    end
  end

  def settle(found, discovered, baselines, widened)
    super.tap do |settled|
      settled.each { |key, entries| entries.each { |tuple, type| TRACE.puts "F #{q(key)} #{q(tuple)} #{q(type)}" } }
      TRACE.puts "G"
    end
  end
end)

runner = Steep::Specializations::Runner.new(project)
runner.define_singleton_method(:output_path) { OUT_DIR + ".steep_specializations.yml" }
runner.define_singleton_method(:evals_output_path) { OUT_DIR + ".steep_string_evals.yml" }
harvested_path = project.absolute_path(Steep::Specializations::HarvestedMethods::DEFAULT_OUTPUT_PATH)
Steep::Specializations::HarvestedMethods.singleton_class.prepend(Module.new do
  define_method(:write) { |path, methods| super(path == harvested_path ? OUT_DIR + ".steep_defined_methods.yml" : path, methods) }
end)
methods = runner.run
runner.write(methods)
TRACE.close

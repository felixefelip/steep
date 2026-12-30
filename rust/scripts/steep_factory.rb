# Converts every definition RBS's DefinitionBuilder builds with Steep's
# Factory — each method type and variable type — and writes the CRC32 and size
# of each one's canonical text (`SteepCanon`). Then, for every alias those
# types name and every declared alias applied to its own parameters: the
# alias, `expand_alias`, `deep_expand_alias`, `partition_union` and
# `unwrap_optional`. Then times the conversion.
#
# usage: ruby steep_factory.rb <project dir> <out.tsv> [passes]
#   DUMP=<kind>:<name>  also prints that one definition (kind: instance, singleton, interface)
# out.tsv lines: <kind> <name> <crc32> <bytes>, `failed <name>`, or
# `alias <canonical alias> <crc32> <bytes>`
require "steep/ruby_checker"
require "zlib"
require_relative "steep_canon"
Dir.chdir(ARGV[0])
OUT = File.open(ARGV[1], "w")
PASSES = Integer(ARGV[2] || "3")
class Probe; include Steep::Drivers::Utils::DriverHelper; attr_accessor :steepfile; def stdout = $stderr; end
project = Probe.new.load_config
target = project.targets.first
loader = Steep::Project::Target.construct_env_loader(options: target.options, project: project)
Steep::Services::FileLoader.new(base_dir: project.base_dir).each_path_in_patterns(target.signature_pattern) { |sig| loader.add(path: project.absolute_path(sig)) }
env = RBS::Environment.from_loader(loader).resolve_type_names

definitions = []
builder = RBS::DefinitionBuilder.new(env: env)
env.class_decls.each_key do |name|
  definitions << ["instance", name, builder.build_instance(name)] << ["singleton", name, builder.build_singleton(name)]
rescue RBS::BaseError, RuntimeError
  definitions << ["failed", name, nil]
end
env.interface_decls.each_key do |name|
  definitions << ["interface", name, builder.build_interface(name)]
rescue RBS::BaseError, RuntimeError
  definitions << ["failed", name, nil]
end

def convert(factory, defn, out, aliases)
  defn.methods.keys.sort.each do |name|
    out << name.to_s << ":"
    defn.methods[name].defs.each { |type_def| SteepCanon.type(factory.method_type(type_def.type), out, aliases); out << ";" }
    out << "\n"
  end
  { "IV" => defn.instance_variables, "CV" => defn.class_variables }.each do |tag, variables|
    variables.keys.sort.each do |name|
      out << tag << " " << name.to_s << ":"
      SteepCanon.type(factory.type(variables[name].type), out, aliases)
      out << "\n"
    end
  end
end

def attempt
  yield
rescue StandardError => e
  "!#{e.class}"
end

factory = Steep::AST::Types::Factory.new(builder: builder)
aliases = Set.new
definitions.each do |kind, name, defn|
  next OUT.write("failed\t#{name}\n") if kind == "failed"
  text = +""
  convert(factory, defn, text, aliases)
  OUT.write("#{kind}\t#{name}\t#{Zlib.crc32(text)}\t#{text.bytesize}\n")
  print text if ENV["DUMP"] == "#{kind}:#{name}"
end
env.type_alias_decls.each do |name, entry|
  params = entry.decl.type_params.map { RBS::Types::Variable.new(name: _1.name, location: nil) }
  aliases << factory.type(RBS::Types::Alias.new(name: name, args: params, location: nil))
end

lines = aliases.map { |type| [SteepCanon.type(type), type] }.uniq(&:first).sort_by(&:first)
lines.each do |text, type|
  results = [
    attempt { SteepCanon.type(factory.expand_alias(type)) },
    attempt { SteepCanon.optional(factory.deep_expand_alias(type)) },
    attempt { factory.partition_union(type).map { SteepCanon.optional(_1) }.join(" ") },
    attempt { SteepCanon.optional(factory.unwrap_optional(type)) }
  ].join("\n")
  OUT.write("alias\t#{text}\t#{Zlib.crc32(results)}\t#{results.bytesize}\n")
  print "#{text}\n#{results}\n" if ENV["DUMP"] == "alias:#{text}"
end
OUT.close
warn "definitions=#{definitions.size} aliases=#{lines.size}"

times = PASSES.times.map do
  t = Process.clock_gettime(Process::CLOCK_MONOTONIC)
  fresh = Steep::AST::Types::Factory.new(builder: builder)
  definitions.each { |kind, _, defn| convert(fresh, defn, +"", nil) unless kind == "failed" }
  Process.clock_gettime(Process::CLOCK_MONOTONIC) - t
end
warn "ruby factory passes(s)=#{times.map { _1.round(2) }.inspect} best=#{times.min.round(2)}"

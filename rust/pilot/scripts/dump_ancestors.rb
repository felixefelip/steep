# Dumps the dummy's resolved RBS environment (what the ancestor builder reads),
# the ancestors RBS computes for every class, module and interface (the oracle),
# and times RBS's ancestor building alone.
#
# usage: ruby dump_ancestors.rb <dummy dir> <env.tsv> <oracle.tsv> [passes]
#
# env.tsv lines (tab separated, type ids refer to T lines):
#   T  id kind atom kid-ids
#   A  alias-name normalized-name
#   C  name class|module param-names default-type-ids('-' for none)
#   D  name decl-index decl-param-names super-name|- super-arg-ids
#   M  name decl-index include|prepend|extend target-name arg-ids
#   S  name target-name arg-ids                       (a module's self type)
#   I  name param-names default-type-ids              (an interface)
#   IM name target-name arg-ids                       (an interface's include)
# oracle.tsv lines:  O kind name ancestor ancestor ...   (canonical strings)
require "steep"
Dir.chdir(ARGV[0])
ENV_OUT = File.open(ARGV[1], "w")
ORACLE_OUT = File.open(ARGV[2], "w")
PASSES = Integer(ARGV[3] || "3")
class Probe; include Steep::Drivers::Utils::DriverHelper; attr_accessor :steepfile; def stdout = $stderr; end
project = Probe.new.load_config
target = project.targets.first
loader = Steep::Project::Target.construct_env_loader(options: target.options, project: project)
Steep::Services::FileLoader.new(base_dir: project.base_dir).each_path_in_patterns(target.signature_pattern) { |sig| loader.add(path: project.absolute_path(sig)) }
env = RBS::Environment.from_loader(loader).resolve_type_names

module Canon
  Ty = RBS::Types
  module_function

  def describe(type)
    case type
    when Ty::ClassInstance then ["ClassInstance", type.name.to_s, type.args]
    when Ty::Interface then ["Interface", type.name.to_s, type.args]
    when Ty::Alias then ["Alias", type.name.to_s, type.args]
    when Ty::ClassSingleton then ["ClassSingleton", type.name.to_s, type.respond_to?(:args) ? type.args : []]
    when Ty::Variable then ["Variable", type.name.to_s, []]
    when Ty::Optional then ["Optional", "", [type.type]]
    when Ty::Union then ["Union", "", type.types]
    when Ty::Intersection then ["Intersection", "", type.types]
    when Ty::Tuple then ["Tuple", "", type.types]
    when Ty::Record
      ["Record", "#{type.all_fields.keys.inspect}#{type.optional_fields.keys.inspect}", type.all_fields.values.map(&:first)]
    when Ty::Literal then ["Literal", type.literal.inspect, []]
    when Ty::Proc then ["Proc", type.block ? "b" : "", [type.type, *(type.block ? [type.block] : []), *(type.self_type ? [type.self_type] : [])]]
    when Ty::Function
      params = [*type.required_positionals, *type.optional_positionals, *(type.rest_positionals ? [type.rest_positionals] : []), *type.trailing_positionals,
                *type.required_keywords.values, *type.optional_keywords.values, *(type.rest_keywords ? [type.rest_keywords] : [])]
      shape = [type.required_positionals.size, type.optional_positionals.size, !type.rest_positionals.nil?, type.trailing_positionals.size,
               type.required_keywords.keys, type.optional_keywords.keys, !type.rest_keywords.nil?, params.map(&:name)].inspect
      ["Function", shape, [*params.map(&:type), type.return_type]]
    when Ty::UntypedFunction then ["UntypedFunction", "", [type.return_type]]
    when Ty::Block then ["Block", type.required.to_s, [type.type, *(type.self_type ? [type.self_type] : [])]]
    when Ty::Bases::Base then [type.class.name.split("::").last, "", []]
    else ["Opaque", type.to_s, []]
    end
  end

  def string(type)
    kind, atom, kids = describe(type)
    "(#{kind} #{atom}#{kids.map { " #{string(_1)}" }.join})"
  end

  def ancestor(ancestor)
    case ancestor
    when RBS::Definition::Ancestor::Instance then "I:#{ancestor.name}[#{ancestor.args.map { string(_1) }.join(",")}]"
    else "S:#{ancestor.name}"
    end
  end
end

ids = {}.compare_by_identity
next_id = 0
type_id = lambda do |type|
  ids.fetch(type) do
    kind, atom, kids = Canon.describe(type)
    kid_ids = kids.map { type_id.(_1) }
    ids[type] = (next_id += 1)
    ENV_OUT.write("T\t#{next_id}\t#{kind}\t#{atom.to_s.tr("\t\n", "  ")}\t#{kid_ids.join(",")}\n")
    next_id
  end
end
type_ids = ->(types) { types.map { type_id.(_1) }.join(",") }
defaults = ->(params) { params.map { _1.default_type ? type_id.(_1.default_type) : "-" }.join(",") }

env.class_alias_decls.each_key { |name| ENV_OUT.write("A\t#{name}\t#{env.normalize_module_name(name)}\n") }
env.class_decls.each do |name, entry|
  kind = entry.is_a?(RBS::Environment::ClassEntry) ? "class" : "module"
  ENV_OUT.write("C\t#{name}\t#{kind}\t#{entry.type_params.map(&:name).join(",")}\t#{defaults.(entry.type_params)}\n")
  entry.each_decl.with_index do |decl, index|
    super_class = decl.respond_to?(:super_class) && decl.super_class
    ENV_OUT.write("D\t#{name}\t#{index}\t#{decl.type_params.map(&:name).join(",")}\t#{super_class ? super_class.name : "-"}\t#{super_class ? type_ids.(super_class.args) : ""}\n")
    decl.each_mixin do |member|
      op = case member
           when RBS::AST::Members::Include then "include"
           when RBS::AST::Members::Prepend then "prepend"
           else "extend"
           end
      ENV_OUT.write("M\t#{name}\t#{index}\t#{op}\t#{member.name}\t#{type_ids.(member.args)}\n")
    end
  end
  if entry.is_a?(RBS::Environment::ModuleEntry)
    entry.self_types.each { |self_type| ENV_OUT.write("S\t#{name}\t#{self_type.name}\t#{type_ids.(self_type.args)}\n") }
  end
end
env.interface_decls.each do |name, entry|
  ENV_OUT.write("I\t#{name}\t#{entry.decl.type_params.map(&:name).join(",")}\t#{defaults.(entry.decl.type_params)}\n")
  entry.decl.members.each do |member|
    ENV_OUT.write("IM\t#{name}\t#{member.name}\t#{type_ids.(member.args)}\n") if member.is_a?(RBS::AST::Members::Include)
  end
end
ENV_OUT.close

build_all = lambda do |builder, &record|
  failed = 0
  env.class_decls.each_key do |name|
    instance = builder.instance_ancestors(name).ancestors
    singleton = builder.singleton_ancestors(name).ancestors
    record&.call("instance", name, instance)
    record&.call("singleton", name, singleton)
  rescue RBS::BaseError, RuntimeError
    failed += 1
    record&.call("failed", name, [])
  end
  env.interface_decls.each_key do |name|
    record&.call("interface", name, builder.interface_ancestors(name).ancestors)
  rescue RBS::BaseError, RuntimeError
    failed += 1
    record&.call("failed", name, [])
  end
  failed
end

failed = build_all.(RBS::DefinitionBuilder::AncestorBuilder.new(env: env)) do |kind, name, ancestors|
  ORACLE_OUT.write("O\t#{kind}\t#{name}\t#{ancestors.map { Canon.ancestor(_1) }.join("\t")}\n")
end
ORACLE_OUT.close
$stderr.puts "classes=#{env.class_decls.size} interfaces=#{env.interface_decls.size} aliases=#{env.class_alias_decls.size} failed=#{failed}"

GC.start
times = PASSES.times.map do
  builder = RBS::DefinitionBuilder::AncestorBuilder.new(env: env)
  t = Process.clock_gettime(Process::CLOCK_MONOTONIC)
  build_all.(builder)
  Process.clock_gettime(Process::CLOCK_MONOTONIC) - t
end
puts "ruby ancestors passes(s)=#{times.map { _1.round(3) }.inspect} best=#{times.min.round(3)} yjit=#{defined?(RubyVM::YJIT) && RubyVM::YJIT.enabled?}"

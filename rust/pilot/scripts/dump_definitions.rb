# Dumps what RBS's DefinitionBuilder reads (ancestor data plus every member of
# every declaration) and, per definition RBS builds, the CRC32 of a canonical
# rendering of its methods and variables (the oracle).
#
# usage: ruby dump_definitions.rb <dummy dir> <env.tsv> <oracle.tsv>
#   DUMP_FULL=<file>  also writes the full canonical text of every definition
#
# env.tsv adds, to the lines dump_ancestors.rb writes:
#   CP    class type-param-node-ids
#   VIS   class decl public|private
#   DEF   class decl kind name visibility(public|private|-) overloading(0|1) overload-ids
#   ATTR  class decl reader|writer|accessor kind name ivar(-|~|@name) visibility type-id
#   ALIAS class decl kind new-name old-name
#   IVAR / CIVAR / CVAR  class decl name type-id
#   IDEF  interface name overloading overload-ids
#   IALIAS interface new-name old-name
# oracle.tsv:  O kind name crc32 length
require "steep"
require "zlib"
Dir.chdir(ARGV[0])
ENV_OUT = File.open(ARGV[1], "w")
ORACLE_OUT = File.open(ARGV[2], "w")
FULL_OUT = ENV["DUMP_FULL"] && File.open(ENV["DUMP_FULL"], "w")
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
    when RBS::MethodType
      [
        "MethodType", "#{type.type_params.map(&:name).join(",")}|#{type.block ? 1 : 0}",
        [*type.type_params, type.type, *(type.block ? [type.block] : [])]
      ]
    when RBS::AST::TypeParam
      ["TypeParam", "#{type.name}|#{type.variance}|#{type.unchecked?}|#{type.upper_bound_type ? 1 : 0}|#{type.default_type ? 1 : 0}",
       [*(type.upper_bound_type ? [type.upper_bound_type] : []), *(type.default_type ? [type.default_type] : [])]]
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
               type.required_keywords.keys, type.optional_keywords.keys, !type.rest_keywords.nil?, params.map(&:name),
               type.respond_to?(:forwarding) ? !type.forwarding.nil? : false].inspect
      ["Function", shape, [*params.map(&:type), type.return_type]]
    when Ty::UntypedFunction then ["UntypedFunction", "", [type.return_type]]
    when Ty::Block then ["Block", "#{type.required}|#{type.self_type ? 1 : 0}", [type.type, *(type.self_type ? [type.self_type] : [])]]
    when Ty::Bases::Base then [type.class.name.split("::").last, "", []]
    else ["Opaque", type.to_s, []]
    end
  end

  def string(type, out = +"")
    kind, atom, kids = describe(type)
    out << "(" << kind << " " << atom.to_s
    kids.each { |kid| out << " "; string(kid, out) }
    out << ")"
  end

  def definition(defn)
    out = +""
    defn.methods.keys.sort.each do |name|
      method = defn.methods[name]
      out << name.to_s << "=" << method.accessibility.to_s << "|" << (method.alias_member ? method.alias_member.old_name.to_s : "-") << "|"
      method.defs.each do |type_def|
        string(type_def.type, out)
        out << "@" << type_def.defined_in.to_s << ">" << (type_def.implemented_in || "-").to_s << ";"
      end
      out << "\n"
    end
    defn.instance_variables.keys.sort.each do |name|
      variable = defn.instance_variables[name]
      out << "IV " << name.to_s << ":"
      string(variable.type, out)
      out << "@" << variable.declared_in.to_s << "\n"
    end
    defn.class_variables.keys.sort.each do |name|
      variable = defn.class_variables[name]
      out << "CV " << name.to_s << ":"
      string(variable.type, out)
      out << "@" << variable.declared_in.to_s << "\n"
    end
    out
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
visibility = ->(member) { member.respond_to?(:visibility) && member.visibility ? member.visibility.to_s : "-" }
ivar_of = lambda do |member|
  case member.ivar_name
  when false then "~"
  when nil then "-"
  else member.ivar_name.to_s
  end
end
attr_kind = ->(member) { member.class.name.split("::").last.sub("Attr", "").downcase }

env.class_alias_decls.each_key { |name| ENV_OUT.write("A\t#{name}\t#{env.normalize_module_name(name)}\n") }
env.class_decls.each do |name, entry|
  kind = entry.is_a?(RBS::Environment::ClassEntry) ? "class" : "module"
  ENV_OUT.write("C\t#{name}\t#{kind}\t#{entry.type_params.map(&:name).join(",")}\t#{defaults.(entry.type_params)}\n")
  ENV_OUT.write("CP\t#{name}\t#{type_ids.(entry.type_params)}\n")
  entry.each_decl.with_index do |decl, index|
    raise "inline Ruby declarations are not supported: #{name}" unless decl.is_a?(RBS::AST::Declarations::Base)

    super_class = decl.respond_to?(:super_class) && decl.super_class
    ENV_OUT.write("D\t#{name}\t#{index}\t#{decl.type_params.map(&:name).join(",")}\t#{super_class ? super_class.name : "-"}\t#{super_class ? type_ids.(super_class.args) : ""}\n")
    decl.members.each do |member|
      case member
      when RBS::AST::Members::Include, RBS::AST::Members::Prepend, RBS::AST::Members::Extend
        op = member.class.name.split("::").last.downcase
        ENV_OUT.write("M\t#{name}\t#{index}\t#{op}\t#{member.name}\t#{type_ids.(member.args)}\n")
      when RBS::AST::Members::Public then ENV_OUT.write("VIS\t#{name}\t#{index}\tpublic\n")
      when RBS::AST::Members::Private then ENV_OUT.write("VIS\t#{name}\t#{index}\tprivate\n")
      when RBS::AST::Members::MethodDefinition
        overloads = member.overloads.map(&:method_type)
        ENV_OUT.write("DEF\t#{name}\t#{index}\t#{member.kind}\t#{member.name}\t#{visibility.(member)}\t#{member.overloading? ? 1 : 0}\t#{type_ids.(overloads)}\n")
      when RBS::AST::Members::AttrReader, RBS::AST::Members::AttrWriter, RBS::AST::Members::AttrAccessor
        ENV_OUT.write("ATTR\t#{name}\t#{index}\t#{attr_kind.(member)}\t#{member.kind}\t#{member.name}\t#{ivar_of.(member)}\t#{visibility.(member)}\t#{type_id.(member.type)}\n")
      when RBS::AST::Members::Alias
        ENV_OUT.write("ALIAS\t#{name}\t#{index}\t#{member.kind}\t#{member.new_name}\t#{member.old_name}\n")
      when RBS::AST::Members::InstanceVariable then ENV_OUT.write("IVAR\t#{name}\t#{index}\t#{member.name}\t#{type_id.(member.type)}\n")
      when RBS::AST::Members::ClassInstanceVariable then ENV_OUT.write("CIVAR\t#{name}\t#{index}\t#{member.name}\t#{type_id.(member.type)}\n")
      when RBS::AST::Members::ClassVariable then ENV_OUT.write("CVAR\t#{name}\t#{index}\t#{member.name}\t#{type_id.(member.type)}\n")
      end
    end
  end
  if entry.is_a?(RBS::Environment::ModuleEntry)
    entry.self_types.each { |self_type| ENV_OUT.write("S\t#{name}\t#{self_type.name}\t#{type_ids.(self_type.args)}\n") }
  end
end
env.interface_decls.each do |name, entry|
  ENV_OUT.write("I\t#{name}\t#{entry.decl.type_params.map(&:name).join(",")}\t#{defaults.(entry.decl.type_params)}\n")
  entry.decl.members.each do |member|
    case member
    when RBS::AST::Members::Include then ENV_OUT.write("IM\t#{name}\t#{member.name}\t#{type_ids.(member.args)}\n")
    when RBS::AST::Members::MethodDefinition
      ENV_OUT.write("IDEF\t#{name}\t#{member.name}\t#{member.overloading? ? 1 : 0}\t#{type_ids.(member.overloads.map(&:method_type))}\n")
    when RBS::AST::Members::Alias then ENV_OUT.write("IALIAS\t#{name}\t#{member.new_name}\t#{member.old_name}\n")
    end
  end
end
ENV_OUT.close

builder = RBS::DefinitionBuilder.new(env: env)
record = lambda do |kind, name, defn|
  text = Canon.definition(defn)
  ORACLE_OUT.write("O\t#{kind}\t#{name}\t#{Zlib.crc32(text)}\t#{text.bytesize}\n")
  FULL_OUT&.write("### #{kind} #{name}\n#{text}")
end
failed = 0
env.class_decls.each_key do |name|
  instance = builder.build_instance(name)
  singleton = builder.build_singleton(name)
  record.("instance", name, instance)
  record.("singleton", name, singleton)
rescue RBS::BaseError, RuntimeError
  failed += 1
  ORACLE_OUT.write("O\tfailed\t#{name}\t0\t0\n")
end
env.interface_decls.each_key do |name|
  record.("interface", name, builder.build_interface(name))
rescue RBS::BaseError, RuntimeError
  failed += 1
  ORACLE_OUT.write("O\tfailed\t#{name}\t0\t0\n")
end
ORACLE_OUT.close
FULL_OUT&.close
$stderr.puts "classes=#{env.class_decls.size} interfaces=#{env.interface_decls.size} failed=#{failed} types=#{next_id}"

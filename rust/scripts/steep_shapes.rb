# Builds, with Steep's Interface::Builder, the shape of every type the
# definitions' converted method and variable types hold that has one — class
# instances, interfaces, singletons, literals, nil, tuples, records, procs,
# unions, intersections and bool — and of every class and interface applied
# to `untyped`. Writes the CRC32 and size of each shape's canonical text: its
# type, then each method, by name, with its visibility and every overload's
# method type and where its type is declared and implemented (as a sorted
# set: how many value-equal defs `MethodOverload#uniq!` keeps varies between
# runs of Ruby itself). A union, an intersection or bool is shaped on a builder of its own. Then, on the same builder's Subtyping::Check, `subtype?` between
# every two members of every union among those types.
#
# usage: ruby steep_shapes.rb <project dir> <out.tsv> [passes]
#   DUMP=<canonical type>  also prints that one shape
# out.tsv lines: shape <canonical type> <crc32> <bytes>, then
# subtype <canonical sub> <canonical super> <1|0|!>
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
T = Steep::AST::Types
SHAPED = [T::Name::Instance, T::Name::Interface, T::Name::Singleton, T::Literal, T::Nil, T::Tuple, T::Record, T::Proc, T::Union, T::Intersection, T::Boolean].freeze

builder = RBS::DefinitionBuilder.new(env: env)
factory = Steep::AST::Types::Factory.new(builder: builder)
types = {}
collect = lambda do |type|
  types[SteepCanon.type(type)] ||= type if SHAPED.any? { type.is_a?(_1) }
  SteepCanon.describe(type)[2].each { collect.(_1) }
end
roots = []
env.class_decls.each_key do |name|
  definitions = [builder.build_instance(name), builder.build_singleton(name)]
  roots << factory.instance_type(name) << T::Name::Singleton.new(name: name)
  definitions.each do |defn|
    defn.methods.each_value { |method| method.defs.each { collect.(factory.method_type(_1.type)) } }
    [*defn.instance_variables.values, *defn.class_variables.values].each { collect.(factory.type(_1.type)) }
  end
rescue RBS::BaseError, RuntimeError
  nil
end
env.interface_decls.each do |name, entry|
  defn = builder.build_interface(name)
  roots << T::Name::Interface.new(name: name, args: entry.decl.type_params.map { T::Any.instance })
  defn.methods.each_value { |method| method.defs.each { collect.(factory.method_type(_1.type)) } }
rescue RBS::BaseError, RuntimeError
  nil
end
roots.each { types[SteepCanon.type(_1)] ||= _1 }

def render(shape)
  return "-" unless shape
  out = +"type:#{SteepCanon.type(shape.type)} private:#{Canon.flag(shape.private?)}\n"
  shape.methods.each_name.sort.each do |name|
    entry = shape.methods[name]
    out << name.to_s << "=" << Canon.flag(entry.private_method?) << "|"
    entry.overloads.each do |overload|
      SteepCanon.type(overload.method_type, out)
      out << "@" << overload.method_defs.map { "#{_1.defined_in}>#{_1.implemented_in || "-"}" }.sort.uniq.join(",") << ";"
    end
    out << "\n"
  end
  out
end

# A union's, an intersection's or bool's shape is built on a builder of its
# own: Subtyping::Check keeps results it reached under a coinductive
# assumption, so a fold can depend on which checks ran before it.
FOLDED = [T::Union, T::Intersection, T::Boolean].freeze

def shape_all(interface_builder, types, fresh_builder = nil)
  types.each do |text, type|
    builder = fresh_builder && FOLDED.any? { type.is_a?(_1) } ? fresh_builder.() : interface_builder
    rendered =
      begin
        render(builder.shape(type, Steep::Interface::Builder::Config.empty))
      rescue StandardError
        "!"
      end
    yield text, rendered if block_given?
  end
end

def subtype_all(interface_builder, types)
  types.each_value do |type|
    next unless type.is_a?(T::Union)
    type.types.each do |sub|
      type.types.each do |sup|
        next if sub.equal?(sup)
        result =
          begin
            interface_builder.subtyping.subtype?(sub, sup) ? "1" : "0"
          rescue StandardError
            "!"
          end
        yield SteepCanon.type(sub), SteepCanon.type(sup), result if block_given?
      end
    end
  end
end

new_builder = -> { Steep::Interface::Builder.new(Steep::AST::Types::Factory.new(builder: builder), implicitly_returns_nil: target.implicitly_returns_nil, underscore_casts: target.underscore_casts) }
sorted = types.sort.to_h
interface_builder = new_builder.()
fold_builder = -> { Steep::Interface::Builder.new(interface_builder.factory, implicitly_returns_nil: target.implicitly_returns_nil, underscore_casts: target.underscore_casts) }
shape_all(interface_builder, sorted, fold_builder) do |text, rendered|
  OUT.write("shape\t#{text}\t#{Zlib.crc32(rendered)}\t#{rendered.bytesize}\n")
  print rendered if ENV["DUMP"] == text
end
subtype_all(interface_builder, sorted) do |sub, sup, result|
  OUT.write("subtype\t#{sub}\t#{sup}\t#{result}\n")
end
OUT.close
warn "shapes=#{types.size} implicitly_returns_nil=#{target.implicitly_returns_nil}"

times = PASSES.times.map do
  t = Process.clock_gettime(Process::CLOCK_MONOTONIC)
  timed = new_builder.()
  timed_fold = -> { Steep::Interface::Builder.new(timed.factory, implicitly_returns_nil: target.implicitly_returns_nil, underscore_casts: target.underscore_casts) }
  shape_all(timed, sorted, timed_fold) { |_, rendered| rendered }
  subtype_all(timed, sorted)
  Process.clock_gettime(Process::CLOCK_MONOTONIC) - t
end
warn "ruby shapes passes(s)=#{times.map { _1.round(2) }.inspect} best=#{times.min&.round(2)}"

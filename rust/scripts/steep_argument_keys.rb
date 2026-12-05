# Type checks every Ruby file a listing names, in the environment of the
# project's first Steepfile target, with the stores a `steep check` reads
# (literal methods, postconditions, constructor bindings and the
# specializations sidecar), and records every key `Specializations::Arguments`
# builds, with the arguments it is built from, and the text (`to_s`) of every
# type the files' typings hold, for `argument_keys_check` to rebuild both.
#
# usage: ruby steep_argument_keys.rb <project dir> <listing> <out.txt>
# out.txt, each key once, in the order first built:
#   K <key>                  the key, then what it is built from:
#   P <type>                 each positional
#   W <name> <type>          each keyword, as the call wrote them
#   R <type>                 the keyword rest
#   S <type>                 the self type
#   B <block key>            the block, by `block_key`
#   X <type>                 what the block returns
#   I <name> <type>          each ivar of the receiver
#   C <class> [<ivar> <type>]  each class state's ivar, or the class alone
#   N <type>                 the receiver's contents
#   .
# a key holding a type the canonical text has no form for as `K! <key>`, and
# each type text once as `T <type> <text>`. A key, a name and a text are
# quoted; a block site is relative to the project dir.
require "steep"
require_relative "steep_canon"

Dir.chdir(ARGV[0])
paths = File.readlines(ARGV[1], chomp: true).reject(&:empty?)
OUT = File.open(ARGV[2], "w")

class Probe; include Steep::Drivers::Utils::DriverHelper; attr_accessor :steepfile; def stdout = $stderr; end
project = Probe.new.load_config
target = project.targets.first
loader = Steep::Project::Target.construct_env_loader(options: target.options, project: project)
Steep::Services::FileLoader.new(base_dir: project.base_dir).each_path_in_patterns(target.signature_pattern) { |sig| loader.add(path: project.absolute_path(sig)) }
env = RBS::Environment.from_loader(loader).resolve_type_names
factory = Steep::AST::Types::Factory.new(builder: RBS::DefinitionBuilder.new(env: env))
builder = Steep::Interface::Builder.new(factory, implicitly_returns_nil: target.implicitly_returns_nil, underscore_casts: target.underscore_casts)
subtyping = Steep::Subtyping::Check.new(builder: builder)
resolver = RBS::Resolver::ConstantResolver.new(builder: factory.definition_builder)

def q(text) = "\"#{text.to_s.gsub("\\") { "\\\\" }.gsub('"') { "\\\"" }}\""

def closed?(type)
  return true if type.is_a?(Steep::AST::Types::ClosedProc)

  SteepCanon.describe(type)[2].any? { closed?(_1) }
end

# The canonical text of `type`, or nil where it has none.
def canon(type)
  return nil if closed?(type)

  SteepCanon.type(type)
rescue RuntimeError => e
  raise unless e.message.start_with?("unexpected")

  nil
end

SEEN_KEYS = Set.new
SEEN_TEXTS = Set.new

def texts(type)
  text = canon(type) or return
  return unless SEEN_TEXTS.add?(text)

  OUT.puts "T #{text} #{q(type.to_s)}" if type.class.name.start_with?("Steep::AST::Types::")
  each_type_kid(type) { texts(_1) }
end

def each_type_kid(type, &block)
  SteepCanon.describe(type)[2].each { _1.is_a?(SteepCanon::Node) ? _1.kids.each { |kid| each_type_kid_or_self(kid, &block) } : yield(_1) }
end

def each_type_kid_or_self(kid, &block)
  kid.is_a?(SteepCanon::Node) ? kid.kids.each { each_type_kid_or_self(_1, &block) } : yield(kid)
end

def record_key(arguments, key)
  return unless SEEN_KEYS.add?(key)

  lines = []
  type = ->(prefix, value) { (text = canon(value)) ? lines << "#{prefix}#{text}" : throw(:unrepresentable) }
  representable = catch(:unrepresentable) do
    arguments.positionals.each { type.("P ", _1) }
    arguments.keywords.each { |name, value| type.("W #{q(name)} ", value) }
    type.("R ", arguments.keyword_rest) if arguments.keyword_rest
    type.("S ", arguments.self_type) if arguments.self_type
    if arguments.block
      throw(:unrepresentable) if arguments.closed_block?
      lines << "B #{q(arguments.block_key.delete_prefix("#{Dir.pwd}/"))}"
    end
    type.("X ", arguments.block_return) if arguments.block_return
    arguments.self_ivars.each { |name, value| type.("I #{q(name)} ", value) }
    arguments.class_states.each do |name, ivars|
      lines << "C #{q(name)}" if ivars.empty?
      ivars.each { |ivar, value| type.("C #{q(name)} #{q(ivar)} ", value) }
    end
    type.("N ", arguments.self_contents) if arguments.self_contents
    true
  end
  if representable
    OUT.puts "K #{q(key)}", *lines, "."
  else
    OUT.puts "K! #{q(key)}"
  end
end

Steep::Specializations::Arguments.prepend(Module.new do
  def key
    super.tap { |key| record_key(self, key) }
  end
end)

registry = Steep::Project::LiteralMethodRegistry.build(project)
postconditions = Steep::Postconditions.load(Pathname.pwd)
project.define_singleton_method(:postconditions) { postconditions }
bindings = Steep::Project::ConstructorBindingRegistry.build(project)
specializations = Steep::Specializations.load(Pathname.pwd)

paths.each do |path|
  source = Steep::Source.parse(File.read(path), path: Pathname(path), factory: factory)
  typing = Steep::Services::TypeCheckService.type_check(
    source: source,
    subtyping: subtyping,
    constant_resolver: resolver,
    cursor: nil,
    contracts: Steep::Contracts::Store.empty,
    postconditions: postconditions,
    callbacks: Steep::Callbacks::Store.empty,
    specializations: specializations,
    literal_method_registry: registry,
    delegation_registry: Steep::Project::DelegationRegistry.new,
    constructor_bindings: bindings,
    return_forwarding: Steep::Project::ReturnForwardingRegistry.new,
    return_alias: Steep::Project::ReturnAliasRegistry.new
  )
  typing.each_typing { |_node, type| texts(type) }
rescue StandardError, SyntaxError => e
  warn "#{path}: #{e.class}: #{e.message.lines.first}"
end
OUT.close
warn "files=#{paths.size} keys=#{SEEN_KEYS.size} texts=#{SEEN_TEXTS.size}"

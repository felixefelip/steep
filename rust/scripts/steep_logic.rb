# Type checks every Ruby file a listing names, in the environment of the
# project's first Steepfile target, and records every call
# `LogicTypeInterpreter#eval` gets: what goes in, and the truthy and falsy
# results that come out, for `logic_check` to replay.
#
# The postconditions store the interpreter sees is always empty, so
# `apply_postconditions` and `returns_ivar_of` (Phase 3 of #818) do not fire.
#
# Each query stands on its own: its node and the keys of the env's pure
# calls are written as trees (`tree_canon.rb`, without locations), and the
# nodes `typing` answers for are named by their preorder index in the query's
# node, since `typing` tells nodes apart by identity and a pure call is looked
# up by `==`.
#
# usage: ruby steep_logic.rb <project dir> <listing> <out.txt>
#   listing: one path per line, relative to the project dir
# out.txt: `U <underscore_casts 0|1> <implicitly_returns_nil 0|1>`, then per query:
#     Q <interpreter self type|-> <path>
#     G <the query's node>
#     C <self type|-> <instance type|-> <class type|->    the builder config
#     B <var> <type>                                     its variable bounds
#     T <index> <type>                                    `typing.type_of` of the query's subtree
#     M <index> <method> <return type> <decl method type>…  `typing.call_of`, when typed
#     N <id>, then env lines                             a `Logic::Env` the types name
#     E in, then env lines                               the env going in
#     R truthy|falsy <type> <unreachable 0|1>, then env lines   each result
#     .
#   env lines:  L <name> <type> <enforced|->, I <name> <type>,
#               D <name> <type>, P <node> <return type> <type|->,
#               S <refined self type>, X <class states>
ENV.delete("STEEP_ERB_CONVENTION")
ENV.delete("STEEP_MODULE_CONVENTION")
require "steep"
require_relative "steep_canon"
require_relative "tree_canon"

module LogicCanon
  T = Steep::AST::Types
  module_function

  def name(symbol) = Canon.escape(symbol.to_s)

  class Writer
    def initialize(out)
      @out = out
    end

    def tree(node)
      out = +""
      Trees.node(node, out)
      out
    end

    def type(type)
      out = +""
      write_type(type, out)
      out
    end

    def write_type(type, out)
      if type.is_a?(T::Logic::Env)
        id = (@logic_envs[type] ||= @logic_envs.size)
        out << "(Logic::Env " << id.to_s << " "
        write_type(type.type, out)
        return out << ")"
      end
      kind, atom, kids = SteepCanon.describe(type)
      out << "(" << kind << " " << atom
      kids.each { |kid| out << " "; write_type(kid, out) }
      out << ")"
    end

    def optional(type) = type ? type(type) : "-"

    def env(env)
      lines = []
      env.local_variable_types.sort_by { |name, _| name.to_s }.each do |name, (type, enforced)|
        lines << "L #{LogicCanon.name(name)} #{type(type)} #{optional(enforced)}"
      end
      env.instance_variable_types.sort_by { |name, _| name.to_s }.each do |name, type|
        lines << "I #{LogicCanon.name(name)} #{type(type)}"
      end
      env.declared_instance_variable_types.sort_by { |name, _| name.to_s }.each do |name, type|
        lines << "D #{LogicCanon.name(name)} #{type(type)}"
      end
      pure = env.pure_method_calls.map do |node, (call, type)|
        "P #{tree(node)} #{type(call.return_type)} #{optional(type)}"
      end
      lines.concat(pure.sort)
      lines << "S #{type(env.refined_self_type)}" if env.refined_self_type
      unless env.class_states.empty?
        states = env.class_states.sort_by { |name, _| name.to_s }.map do |name, ivars|
          "#{name}{#{ivars.sort_by { |ivar, _| ivar.to_s }.map { |ivar, ty| "#{ivar}:#{type(ty)}" }.join(",")}}"
        end
        lines << "X #{Canon.escape(states.join(";"))}"
      end
      lines
    end

    # A query whose types the canonical text has no form for (the fork's own
    # types, Phase 3 of #818) is written as `Q !` and skipped by the replay.
    def query(interpreter, env, node, results, path)
      text = query_text(interpreter, env, node, results, path)
    rescue RuntimeError => e
      raise unless e.message.start_with?("unexpected type")

      @out << "Q ! #{path}\n.\n"
    else
      @out << text
    end

    def query_text(interpreter, env, node, results, path)
      @logic_envs = {}.compare_by_identity
      body = ["G #{tree(node)}"]
      config = interpreter.config
      body << "C #{optional(config.self_type)} #{optional(config.instance_type)} #{optional(config.class_type)}"
      config.variable_bounds.sort_by { |name, _| name.to_s }.each do |name, bound|
        body << "B #{LogicCanon.name(name)} #{optional(bound)}"
      end
      typing = interpreter.typing
      index = {}.compare_by_identity
      each_node(node) { index[_1] ||= index.size }
      index.each_key do |child|
        i = index[child]
        if (type = (typing.type_of(node: child) rescue nil))
          body << "T #{i} #{type(type)}"
        end
        next unless %i[send csend].include?(child.type)

        call = (typing.call_of(node: child) rescue nil)
        if call.is_a?(Steep::TypeInference::MethodCall::Typed)
          decls = call.method_decls.map { type(interpreter.factory.method_type(_1.method_type)) }
          body << "M #{i} #{LogicCanon.name(call.method_name)} #{type(call.return_type)} #{decls.join(" ")}".rstrip
        end
      end
      body << "E in"
      body.concat(env(env))
      %w[truthy falsy].zip(results).each do |role, result|
        body << "R #{role} #{type(result.type)} #{result.unreachable ? 1 : 0}"
        body.concat(env(result.env))
      end
      # Logic::Env types can only be numbered once every type is written; an
      # env they hold may name further ones.
      written = 0
      logic = []
      while written < @logic_envs.size
        type, id = @logic_envs.to_a[written]
        logic << "N #{id} truthy"
        logic.concat(env(type.truthy))
        logic << "N #{id} falsy"
        logic.concat(env(type.falsy))
        written += 1
      end
      out = +"Q #{optional(interpreter.self_type)} #{path}\n"
      (logic + body).each { out << _1 << "\n" }
      out << ".\n"
    end

    def each_node(node, &block)
      yield node
      Steep::Source.each_child_node(node) { each_node(_1, &block) }
    end
  end
end

Dir.chdir(ARGV[0])
paths = File.readlines(ARGV[1], chomp: true).reject(&:empty?)
OUT = File.open(ARGV[2], "w")
class Probe; include Steep::Drivers::Utils::DriverHelper; attr_accessor :steepfile; def stdout = $stderr; end
project = Probe.new.load_config
ENV.delete("STEEP_ERB_CONVENTION")
ENV.delete("STEEP_MODULE_CONVENTION")
target = project.targets.first
loader = Steep::Project::Target.construct_env_loader(options: target.options, project: project)
Steep::Services::FileLoader.new(base_dir: project.base_dir).each_path_in_patterns(target.signature_pattern) { |sig| loader.add(path: project.absolute_path(sig)) }
env = RBS::Environment.from_loader(loader).resolve_type_names
factory = Steep::AST::Types::Factory.new(builder: RBS::DefinitionBuilder.new(env: env))
builder = Steep::Interface::Builder.new(factory, implicitly_returns_nil: target.implicitly_returns_nil, underscore_casts: target.underscore_casts)
subtyping = Steep::Subtyping::Check.new(builder: builder)
resolver = RBS::Resolver::ConstantResolver.new(builder: factory.definition_builder)

WRITER = LogicCanon::Writer.new(OUT)
CURRENT = [nil]
EVAL_TIME = [0.0]
OUT.write("U #{target.underscore_casts ? 1 : 0} #{target.implicitly_returns_nil ? 1 : 0}\n")
Steep::TypeInference::LogicTypeInterpreter.prepend(Module.new do
  def initialize(**kwargs)
    super(**kwargs, postconditions: Steep::Postconditions::Store.empty)
  end

  def eval(env:, node:)
    started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    results = super
    EVAL_TIME[0] += Process.clock_gettime(Process::CLOCK_MONOTONIC) - started
    WRITER.query(self, env, node, results, CURRENT[0])
    results
  end
end)

paths.each do |path|
  source = Steep::Source.parse(File.read(path), path: Pathname(path), factory: factory)
  CURRENT[0] = path
  Steep::Services::TypeCheckService.type_check(
    source: source,
    subtyping: subtyping,
    constant_resolver: resolver,
    cursor: nil,
    contracts: Steep::Contracts::Store.empty,
    postconditions: Steep::Postconditions::Store.empty,
    callbacks: Steep::Callbacks::Store.empty,
    specializations: Steep::Specializations::Store.empty,
    literal_method_registry: Steep::Project::LiteralMethodRegistry.new,
    delegation_registry: Steep::Project::DelegationRegistry.new,
    constructor_bindings: Steep::Project::ConstructorBindingRegistry.new,
    return_forwarding: Steep::Project::ReturnForwardingRegistry.new,
    return_alias: Steep::Project::ReturnAliasRegistry.new
  )
rescue StandardError, SyntaxError => e
  warn "#{path}: #{e.class}: #{e.message.lines.first}"
end
OUT.close
warn "files=#{paths.size} ruby eval(s)=#{EVAL_TIME[0].round(2)}"

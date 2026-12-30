# Type checks every Ruby file a listing names, in the environment of the
# project's first Steepfile target, with the project's literal method
# registry and every other fork store empty, and
# records each `TypeConstruction#synthesize` call whose node's whole subtree
# is of the kinds this step of the port covers (`KINDS`), outermost calls
# only: what goes in and what comes out, for `construction_check` to replay.
#
# Each recorded call starts from an empty `Subtyping::Check` cache.
#
# Nodes are named by their preorder index in the file's `Steep::Source#node`;
# the replay parses the file itself (`source::parse`, checked by
# `sources_check` to build the same tree).
#
# usage: [BINDINGS=1] [REGISTRIES=1] [POSTCONDITIONS=1] [CONTRACTS=1] [CALLBACKS=1] [SPECIALIZATIONS=1] ruby steep_construction.rb <project dir> <listing> <out.txt>
#   listing: one path per line, relative to the project dir
#   BINDINGS=1: check with the project's `ConstructorBindingRegistry` built,
#   with the postconditions store empty, instead of an empty one
#   POSTCONDITIONS=1: check with the postconditions store the project's
#   `sig/**/.steep_postconditions.yml` sidecars hold, and build the registry
#   with it
#   CONTRACTS=1: check with the contracts store the project's
#   `sig/generated/.steep_contracts.yml` sidecar holds
#   SPECIALIZATIONS=1: check with the specializations store the project's
#   `sig/generated/.steep_specializations.yml` sidecar holds
#   MESSAGES=1: write each error's location and message after it
#   CALLBACKS=1: check with the callbacks the project's
#   `sig/**/.steep_callbacks.yml` sidecars hold
#   REGISTRIES=1 (with BINDINGS=1): check with the project's
#   `DelegationRegistry`, `ReturnForwardingRegistry` and `ReturnAliasRegistry`
#   built, instead of empty ones
# out.txt: `U <underscore_casts 0|1> <implicitly_returns_nil 0|1>`, then
# `RF <path>` for each source the project's `LiteralMethodRegistry` read; with
# `POSTCONDITIONS=1`, `P`; with `CONTRACTS=1`, `C`; with `CALLBACKS=1`, `CB`;
# with `REGISTRIES=1`, `D`;
# with `SPECIALIZATIONS=1`, `S`; with
# `BINDINGS=1`, `B`, then the lines `steep_binding_registry.rb` starts with
# (`BE`/`BN`/`BR`/`BF` for its `E`/`N`/`R`/`F`) for its `ConstructorBindingRegistry`; then per
# query (`Q ! <path>` and `.` for one that names a type the canonical text has
# no form for):
#   Q <path>
#   N <node> <hint|-> <condition 0|1>
#   F <n>                                           how many fresh variables `Var.fresh_name` made before it
#   C <self type> <instance type> <module type>     the context
#   A <var> <upper bound|->                         the bounds the checker holds when it starts
#   M <def node> <method name>                      the method context, when there is one
#   Y <condition node> <type>                       its `if` conditions typed true, false or nil
#   H <call node> <method key>                      its typed calls' method keys
#   K <level>… | K -                                the constant env's resolver context, outermost first
#   J <level>… | J -                                `module_context.nesting`
#   B <var> <upper bound>                           its variable bounds
#   E                                               the env going in, then env lines
#   R <type>                                        the type it synthesized
#   O                                               the env coming out, then env lines
#   T <node> <type>                                 `typing` after the call, for the subtree
#   W <diagnostic class> <node|->                   each error the call added
#   WM <begin> <end> <message>                      with `MESSAGES=1`, its location and `full_message`
#   V <id> truthy|falsy, then env lines             the envs of each `Logic::Env` named above
#   .
# env lines as `env_canon.rb` writes them.
require "steep/ruby_checker"
require_relative "env_canon"

KINDS = %i[int float rational complex nil true false str sym self lvar lvasgn ivar ivasgn begin kwbegin const cbase casgn send hash pair kwargs
          def defs args arg optarg restarg kwarg kwoptarg kwrestarg block procarg0 if and or return break next retry dstr dsym
          case when while until while_post until_post rescue resbody ensure array csend masgn mlhs
          gvar gvasgn back_ref nth_ref irange erange regexp regopt alias defined? block_pass blockarg
          op_asgn or_asgn and_asgn cvar cvasgn splat kwsplat yield super zsuper numblock itblock lambda class module sclass
          forward_arg forwarded_args].to_set.freeze

class ConstructionWriter < EnvCanon::Writer
  def file(source)
    @source = source
    @index = {}.compare_by_identity
    walk = lambda do |node|
      @index[node] = @index.size
      Steep::Source.each_child_node(node) { walk.(_1) }
    end
    walk.(source.node) if source.node
  end

  def covered?(node)
    return false unless KINDS.include?(node.type)
    if node.type == :resbody
      classes, assignment, body = node.children
      return false if assignment && assignment.type != :lvasgn
      return [*classes&.children, body].compact.all? { covered?(_1) }
    end
    Steep::Source.each_child_node(node).all? { covered?(_1) }
  end

  def index(node) = @index[node]

  # The method context and its typing facts, taken before the call runs.
  def take_facts(constr, node)
    @facts = []
    @facts_unrecordable = false
    take_method_facts(constr)
    each_node(node) do |child|
      next unless child.type == :def || child.type == :defs

      @facts.concat(method_facts(child, constr.typing))
      @facts.concat(accumulator_facts(child, constr.typing, constr.source.accumulators))
      @facts.concat(constant_facts(child, constr.typing, constr.source.constants))
    end
  rescue RuntimeError => e
    raise unless e.message.start_with?("unexpected type")

    @facts_unrecordable = true
  end

  def take_method_facts(constr)
    constr.checker.variable_upper_bounds.sort_by { |name, _| name.to_s }.each do |name, bound|
      @facts << "A #{EnvCanon.name(name)} #{optional(bound)}"
    end
    method_context = constr.context.method_context
    def_node = method_context&.node
    return unless def_node && index(def_node)

    @facts << "M #{index(def_node)} #{EnvCanon.name(method_context.name)} #{type(method_context.return_type)}"
    block = method_context.block_type
    method_type = method_context.method_type
    @facts << "MP #{method_type ? (method_type.type.params ? 1 : 0) : "-"}"
    @facts << "MF #{forward_fact(method_context.forward_arg_type)}"
    @facts << (block ? "MB #{block.optional? ? 1 : 0} #{fact_type(Steep::AST::Types::Proc.new(type: block.type, block: nil, self_type: block.self_type))}" : "MB -")
    @facts.concat(method_facts(def_node, constr.typing))
    @facts.concat(accumulator_facts(def_node, constr.typing, constr.source.accumulators))
    @facts.concat(constant_facts(def_node, constr.typing, constr.source.constants))
  end

  def forward_fact(forward_arg_type)
    case forward_arg_type
    when nil then "-"
    when true then "1"
    else
      params, _block = forward_arg_type
      function = Steep::Interface::Function.new(params: params, return_type: Steep::AST::Builtin.any_type, location: nil)
      fact_type(Steep::AST::Types::Proc.new(type: function, block: nil, self_type: nil))
    end
  end

  def contract_expr(expr)
    return "self" unless expr.is_a?(Steep::Contracts::Expr::Send)

    "#{contract_expr(expr.receiver)}.#{expr.method}[#{expr.chain.join(",")}]"
  end

  def query(constr, node, hint, condition, errors_before, pair, path)
    text = query_text(constr, node, hint, condition, errors_before, pair, path)
  rescue RuntimeError => e
    raise unless e.message.start_with?("unexpected type")

    @out << "Q ! #{path}\n.\n"
  else
    @out << text
  end

  def query_text(constr, node, hint, condition, errors_before, pair, path)
    raise "unexpected type in a fact" if @facts_unrecordable

    reset_logic_envs
    context = constr.context
    lines = ["N #{index(node)} #{optional(hint)} #{condition ? 1 : 0}"]
    lines << "F #{FRESH_AT_START[0]}"
    module_context = context.module_context
    lines << "C #{type(context.self_type)} #{optional(module_context&.instance_type)} #{optional(module_context&.module_type)}"
    lines.concat(@facts)
    lines << "K #{resolver_context(context.type_env.constant_env.context)}"
    lines << "J #{resolver_context(module_context&.nesting)}"
    constr.annotations.method_type_annotations.each_key do |name|
      lines << "AM #{EnvCanon.name(name)} #{type(constr.annotations.method_type(name))}"
    end
    lines << "BB #{optional(context.block_context&.body_type)}"
    break_context = context.break_context
    lines << (break_context ? "BC #{type(break_context.break_type)} #{optional(break_context.next_type)}" : "BC -")
    lines << "MG #{module_context&.class_name ? EnvCanon.name(module_context.class_name.to_s) : "-"}"
    definition = module_context&.instance_definition
    lines << "MD #{definition ? "#{EnvCanon.name(definition.type_name.to_s)} #{definition.class_type? ? "singleton" : "instance"}" : "-"}"
    definition = module_context&.module_definition
    lines << "MO #{definition ? EnvCanon.name(definition.type_name.to_s) : "-"}"
    context.variable_context.table.each_value.sort_by { |param| param.name.to_s }.each do |param|
      lines << "B #{EnvCanon.name(param.name)} #{optional(param.upper_bound)}"
    end
    lines << "E"
    lines.concat(env(context.type_env))
    lines << "R #{type(pair.type)}"
    lines << "O"
    lines.concat(env(pair.constr.context.type_env))
    typing = constr.typing
    each_node(node) do |child|
      type = (typing.type_of(node: child) rescue nil)
      lines << "T #{index(child)} #{type(type)}" if type
    end
    typing.errors.drop(errors_before).each do |error|
      lines << "W #{error.class.name.delete_prefix("Steep::Diagnostic::")} #{index(error.node) || "-"}"
      lines << "WM #{error_range(error)} #{message(error).gsub("\\", "\\\\\\\\").gsub("\n", "\\n")}" if MESSAGES
    end
    sites, obligations, receivers = OBSERVED[0]
    typing.contract_call_sites.drop(sites).each { lines << "KS #{_1[:key]} #{_1[:satisfied] ? 1 : 0}" }
    typing.precondition_obligations.drop(obligations).each { lines << "KO #{_1[:key]} #{contract_expr(_1[:expr])}" }
    typing.contract_receiver_types.drop(receivers).each { lines << "KR #{_1[:key]} #{_1[:type]}" }
    lines.concat(logic_env_lines)
    out = +"Q #{path}\n"
    lines.each { out << _1 << "\n" }
    out << ".\n"
  end

  # `full_message`, but an `UnexpectedError`'s detail is the backtrace of
  # the Ruby that raised it.
  def message(error)
    error.is_a?(Steep::Diagnostic::Ruby::UnexpectedError) ? error.header_line : error.full_message
  end

  def error_range(error)
    location = error.location
    location ? "#{location.begin_pos} #{location.end_pos}" : "- -"
  end

  # What the method context's analyses read of `typing` outside the node:
  # each `if` condition typed `true`, `false` or `nil` (`HeldLocals.decided`),
  # and the method key of each typed call (`HashMutation.called_key`).
  def method_facts(def_node, typing)
    facts = []
    each_node(def_node) do |node|
      case node.type
      when :if
        condition = node.children[0]
        type = (typing.type_of(node: condition) rescue nil)
        if type.is_a?(Steep::AST::Types::Nil) || (type.is_a?(Steep::AST::Types::Literal) && [true, false].include?(type.value))
          facts << "Y #{index(condition)} #{type(type)}"
        end
      when :send, :csend
        call = (typing.call_of(node: node) rescue nil)
        if call.is_a?(Steep::TypeInference::MethodCall::Typed) && (key = Steep::MethodIdentity.key(call))
          facts << "H #{index(node)} #{EnvCanon.name(key)}"
        end
      end
    end
    facts
  end

  # What `Accumulators::Contents` reads of `typing` for the entries of the
  # method's accumulators: the recorded type of each pushed value (`AV`), the
  # arm each conditional took (`AA`), what the checker vouched for a call or a
  # `map!` block (`AU`), and the passes each loop made (`AI`, with each pass's
  # record as `AP` lines).
  def accumulator_facts(def_node, typing, analysis)
    inside = {}.compare_by_identity
    each_node(def_node) { inside[_1] = true }
    entries = []
    [analysis.at_reads, analysis.at_args, analysis.loops].each do |table|
      table.each { |node, elements| entries.concat(elements) if inside[node] }
    end
    analysis.final.each do |node, locals|
      locals.each_value { entries.concat(_1) } if inside[node]
    end

    facts = []
    seen = {}.compare_by_identity
    Steep::Accumulators.each_entry(entries) do |entry|
      next if seen[entry]

      seen[entry] = true
      case entry
      when Steep::Accumulators::Branch
        arm = typing.arm_of(node: entry.node)
        facts << "AA #{index(entry.node)} #{arm}" if arm
      when Steep::Accumulators::Loop
        iteration_facts(index(entry.block).to_s, typing.iterations_of(node: entry.block), facts)
      when Steep::Accumulators::Built
        vouched_fact(entry.node, typing, facts)
      when Steep::Accumulators::Mapped
        vouched_fact(entry.block, typing, facts)
      when Steep::Accumulators::Spliced
        recorded_fact(entry.node, typing, facts)
      when Parser::AST::Node
        recorded_fact(entry, typing, facts)
      end
    end
    facts
  end

  # What `literal_operand_type` reads of `typing` for a read of a constant
  # written once (`Source#constants`): the name the read resolved to (`CR`),
  # the type of the initializer and of each of its elements (`AV`).
  def constant_facts(def_node, typing, constants)
    facts = []
    each_node(def_node) do |node|
      entry = constants[node] or next
      initializer = entry[0]
      name = typing.source_index.reference(constant_node: node)
      facts << "CR #{index(node)} #{EnvCanon.name(name.to_s)}" if name
      [initializer, *initializer.children.grep(Parser::AST::Node)].each do |value|
        type = (typing.type_of(node: value) rescue nil)
        facts << "AV #{index(value)} #{fact_type(type)}" if type
      end
    end
    facts
  end

  def recorded_fact(node, typing, facts)
    type = typing.recorded_type_of(node: node)
    facts << "AV #{index(node)} #{fact_type(type)}" if type
  end

  # A fact's type, or `!` for one the canonical text has no form for: the
  # replay fails on it only where it reads it.
  def fact_type(type)
    type(type)
  rescue RuntimeError => e
    raise unless e.message.start_with?("unexpected type")

    "!"
  end

  def vouched_fact(node, typing, facts)
    type = typing.vouched_of(node: node)
    facts << "AU #{index(node)} #{fact_type(type)}" if type
  end

  # One loop's passes under `path`: the block's node index, then, for a loop
  # inside a pass, `.<pass>.<block>`.
  def iteration_facts(path, passes, facts)
    facts << "AI #{path} #{passes ? passes.size : "-"}"
    passes&.each_with_index do |record, pass|
      record.each do |key, value|
        case key
        when Steep::Accumulators::Loop
          iteration_facts("#{path}.#{pass}.#{index(key.block)}", value, facts)
        when Steep::Accumulators::Spliced
          facts << "AP #{path} #{pass} s #{index(key.node)} #{optional(value)}"
        else
          kind = key.type == :if ? "a" : "v"
          text = kind == "a" ? (value || "-") : optional(value)
          facts << "AP #{path} #{pass} #{kind} #{index(key)} #{text}"
        end
      end
    end
  end

  # `nil`, or `[parent, name | false]`, as its levels outermost first.
  def resolver_context(context)
    return "-" unless context

    levels = []
    while context
      parent, last = context
      levels.unshift(last ? last.to_s : "false")
      context = parent
    end
    levels.join(" ")
  end

  def each_node(node, &block)
    yield node
    Steep::Source.each_child_node(node) { each_node(_1, &block) }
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

WRITER = ConstructionWriter.new(OUT)
CURRENT = [nil]
RECORDING = [false]
FRESH_AT_START = [0]
CASE_VARIABLES = [0]
OBSERVED = [[0, 0, 0]]
TIME = [0.0]
OUT.write("U #{target.underscore_casts ? 1 : 0} #{target.implicitly_returns_nil ? 1 : 0}\n")
INGESTED = []
Steep::Project::LiteralMethodRegistry.prepend(Module.new do
  def ingest(path)
    INGESTED << path
    super
  end
end)
REGISTRY = Steep::Project::LiteralMethodRegistry.build(project)
INGESTED.each { OUT.write("RF #{Pathname(_1).relative_path_from(Pathname.pwd)}\n") }
POSTCONDITIONS = ENV["POSTCONDITIONS"] ? Steep::Postconditions.load(Pathname.pwd) : Steep::Postconditions::Store.empty
OUT.write("P\n") if ENV["POSTCONDITIONS"]
CONTRACTS = ENV["CONTRACTS"] ? Steep::Contracts.load(Pathname.pwd) : Steep::Contracts::Store.empty
OUT.write("C\n") if ENV["CONTRACTS"]
MESSAGES = ENV["MESSAGES"]
OUT.write("WM\n") if MESSAGES
CALLBACKS = ENV["CALLBACKS"] ? Steep::Callbacks.load(Pathname.pwd) : Steep::Callbacks::Store.empty
OUT.write("CB\n") if ENV["CALLBACKS"]
SPECIALIZATIONS = ENV["SPECIALIZATIONS"] ? Steep::Specializations.load(Pathname.pwd) : Steep::Specializations::Store.empty
OUT.write("S\n") if ENV["SPECIALIZATIONS"]
BINDINGS =
  if ENV["BINDINGS"]
    project.define_singleton_method(:postconditions) { POSTCONDITIONS }
    bindings_read = []
    Steep::Project::ConstructorBindingRegistry.prepend(Module.new do
      define_method(:ingest) do |path|
        bindings_read << path if path.file? && send(:ruby_source?, path)
        super(path)
      end
    end)
    Steep::Project::ConstructorBindingRegistry.build(project).tap do
      OUT.write("B\n")
      project.folded_evals.sort.each { OUT.write("BE #{_1}\n") }
      Steep::ElementReads::NAMES.each { OUT.write("BN #{_1}\n") }
      Steep::ElementReads::RECEIVER_NAMES.each { OUT.write("BR #{_1}\n") }
      bindings_read.each { OUT.write("BF #{Pathname(_1).relative_path_from(Pathname.pwd)}\n") }
    end
  else
    Steep::Project::ConstructorBindingRegistry.new
  end
if ENV["REGISTRIES"]
  abort "REGISTRIES=1 builds from the sources BINDINGS=1 lists" unless ENV["BINDINGS"]
  OUT.write("D\n")
  DELEGATIONS = Steep::Project::DelegationRegistry.build(project)
  RETURN_FORWARDING = Steep::Project::ReturnForwardingRegistry.build(project, BINDINGS)
  RETURN_ALIAS = Steep::Project::ReturnAliasRegistry.build(project)
else
  DELEGATIONS = Steep::Project::DelegationRegistry.new
  RETURN_FORWARDING = Steep::Project::ReturnForwardingRegistry.new
  RETURN_ALIAS = Steep::Project::ReturnAliasRegistry.new
end
Steep::TypeConstruction.prepend(Module.new do
  def synthesize(node, hint: nil, condition: false)
    return super if RECORDING[0] || !WRITER.index(node) || !WRITER.covered?(node)

    RECORDING[0] = true
    # `Check#cache` answers a relation by what an earlier query found, even
    # one asked while a variable was being solved: a record has to stand on
    # its own, so each one starts from an empty cache, as its replay does.
    checker.instance_variable_set(:@cache, Steep::Subtyping::Cache.new)
    errors_before = typing.errors.size
    OBSERVED[0] = [typing.contract_call_sites.size, typing.precondition_obligations.size, typing.contract_receiver_types.size]
    FRESH_AT_START[0] = Steep::AST::Types::Var.instance_variable_get(:@max) || 0
    CASE_VARIABLES[0] = 0
    WRITER.take_facts(self, node)
    started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    pair = super
    TIME[0] += Process.clock_gettime(Process::CLOCK_MONOTONIC) - started
    WRITER.query(self, node, hint, condition, errors_before, pair, CURRENT[0])
    pair
  ensure
    RECORDING[0] = false if errors_before
  end
end)

# `CaseWhen` names the local it holds the subject in at random: a record
# numbers them from each call's start instead, as its replay does.
SecureRandom.singleton_class.prepend(Module.new do
  def alphanumeric(length = nil, **)
    return super unless RECORDING[0]

    format("%05d", CASE_VARIABLES[0] += 1)
  end
end)

paths.each do |path|
  source = Steep::Source.parse(File.read(path), path: Pathname(path), factory: factory)
  CURRENT[0] = path
  WRITER.file(source)
  Steep::Services::RubyTypeCheckService.type_check(
    source: source,
    subtyping: subtyping,
    constant_resolver: resolver,
    cursor: nil,
    contracts: CONTRACTS,
    postconditions: POSTCONDITIONS,
    callbacks: CALLBACKS,
    specializations: SPECIALIZATIONS,
    literal_method_registry: REGISTRY,
    delegation_registry: DELEGATIONS,
    constructor_bindings: BINDINGS,
    return_forwarding: RETURN_FORWARDING,
    return_alias: RETURN_ALIAS
  )
rescue StandardError, SyntaxError => e
  warn "#{path}: #{e.class}: #{e.message.lines.first}"
end
OUT.close
warn "files=#{paths.size} ruby synthesize(s)=#{TIME[0].round(2)}"

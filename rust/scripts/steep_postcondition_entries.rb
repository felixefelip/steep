# Writes what the postconditions Runner reads of each file it type checks,
# in the canonical text `steep_check` writes with `POSTCONDITION_ENTRIES`:
# the state `UnreachedDefinitions` gives each definition, what
# `Inferrer.infer` proposes, and `MethodEntryInferrer`'s sequences, defined
# method keys and positional parameter names. Runs the Runner itself, so
# the files, their order and the stores they are checked with are its own.
#
# usage: ruby steep_postcondition_entries.rb <project dir> <out.txt> [<sidecar.yml>]
# With <sidecar.yml>, also writes there what `Runner#write` would (nothing
# where it would delete the sidecar).
# Run with the project's own bundle and this repository's `lib` first on
# the load path, as `steep check` would run there.
#
# out.txt, per file in check order:
#   S <path relative to the project>
#   D <key> <certain|unknown|dead>                       each definition
#   E <class> <method> <singleton> <field>=<value> ...   each entry, in order
#   Q <owner> <event> ...                                each sequence
#   K <key>                                              each defined method key
#   P <key> [<names>]                                    each method's params
# Hashes (`{k:v,...}`) and sets (`[...]`) are sorted by their text, arrays
# (`[...]`) keep their order; types and names are quoted strings.
require "steep/ruby_checker"

Dir.chdir(ARGV[0])
OUT = File.open(ARGV[1], "w")
class Probe; include Steep::Drivers::Utils::DriverHelper; attr_accessor :steepfile; def stdout = $stderr; end
project = Probe.new.load_config

def q(text) = "\"#{text.to_s.gsub("\\") { "\\\\" }.gsub('"') { "\\\"" }.gsub("\n") { "\\n" }}\""

def value(object)
  case object
  when Hash then "{#{object.map { |k, v| "#{value(k)}:#{value(v)}" }.sort.join(",")}}"
  when Set then "[#{object.map { value(_1) }.sort.join(",")}]"
  when Array then "[#{object.map { value(_1) }.join(",")}]"
  when true, false then object.to_s
  when nil then "-"
  when Integer then object.to_s
  else q(object)
  end
end

FIELDS = %i[
  ivars self_type_string when_true_ivars when_true_methods when_true_self_type_string returns_establishes
  may_write_ivars self_call_deps unconditional_call_deps when_true_consts when_true_call_deps disjunction_chains
  when_true_block_truthy block_forward_deps block_disjunction block_call_establishments param_call_deps
  param_establishments self_arg_calls returns_ivar conditional_returns conditional_const_returns
  establishes_consts const_establishments delegates_to_instance runs_block
].freeze

base = Pathname.pwd
def event(event)
  case event[:kind]
  when :call
    keys = event[:arg_keys].map { |index, key| "#{index}:#{q(key)}" }.join(",")
    "call(#{q(event[:class_name])},#{q(event[:method_name])},#{event[:same_self]},[#{keys}])"
  when :const_write then "cw(#{q(event[:base])},#{q(event[:attr])},#{event[:nonnil]})"
  when :ivar_write then "iw(#{q(event[:name])},#{q(event[:type])},#{event[:nonnil]})"
  when :halt then "halt"
  end
end

Steep::Postconditions::UnreachedDefinitions.prepend(Module.new do
  define_method(:add) do |source, typing|
    OUT.write("S #{Pathname(source.path).relative_path_from(base)}\n")
    flow = Steep::Specializations::Evals::Flow.new(typing)
    states = {}.compare_by_identity
    send(:mark, source.node, :certain, flow, states)
    Steep::Specializations::Collector.each_definition(source) do |key, def_node|
      OUT.write("D #{q(key)} #{states.fetch(def_node, :certain)}\n")
    end
    super(source, typing)
  end
end)

Steep::Postconditions::MethodEntryInferrer.singleton_class.prepend(Module.new do
  define_method(:sequences) do |source, typing|
    super(source, typing).tap do |sequences|
      sequences.each do |sequence|
        OUT.write("Q #{sequence.owner ? q(sequence.owner) : "-"} #{sequence.events.map { event(_1) }.join(" ")}\n")
      end
    end
  end

  define_method(:defined_method_keys) do |source|
    super(source).tap { |keys| keys.each { OUT.write("K #{q(_1)}\n") } }
  end

  define_method(:method_param_names) do |source|
    super(source).tap do |names|
      names.each { |key, params| OUT.write("P #{q(key)} [#{params.map { q(_1) }.join(",")}]\n") }
    end
  end
end)

Steep::Postconditions::Inferrer.singleton_class.prepend(Module.new do
  define_method(:infer) do |source, typing, subtyping|
    super(source, typing, subtyping).tap do |entries|
      entries.each do |entry|
        fields = FIELDS.map { |field| "#{field}=#{value(entry.public_send(field))}" }
        OUT.write("E #{q(entry.class_name)} #{q(entry.method_name)} #{entry.singleton} #{fields.join(" ")}\n")
      end
    end
  end
end)

runner = Steep::Postconditions::Runner.new(project)
entries = runner.run
OUT.close
if ARGV[2]
  runner.define_singleton_method(:output_path) { Pathname(ARGV[2]).expand_path(base) }
  runner.write(entries)
end

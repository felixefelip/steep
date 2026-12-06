# Writes what `Postconditions::Inferrer.infer` proposes for each file the
# postconditions Runner type checks, in the canonical text `steep_check`
# writes with `POSTCONDITION_ENTRIES`. Runs the Runner itself, so the files,
# their order and the stores they are checked with are its own.
#
# usage: ruby steep_postcondition_entries.rb <project dir> <out.txt>
# Run with the project's own bundle and this repository's `lib` first on
# the load path, as `steep check` would run there.
#
# out.txt, per file in check order:
#   S <path relative to the project>
#   E <class> <method> <singleton> <field>=<value> ...   each entry, in order
# Hashes (`{k:v,...}`) and sets (`[...]`) are sorted by their text, arrays
# (`[...]`) keep their order; types and names are quoted strings.
require "steep"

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
Steep::Postconditions::Inferrer.singleton_class.prepend(Module.new do
  define_method(:infer) do |source, typing, subtyping|
    super(source, typing, subtyping).tap do |entries|
      OUT.write("S #{Pathname(source.path).relative_path_from(base)}\n")
      entries.each do |entry|
        fields = FIELDS.map { |field| "#{field}=#{value(entry.public_send(field))}" }
        OUT.write("E #{q(entry.class_name)} #{q(entry.method_name)} #{entry.singleton} #{fields.join(" ")}\n")
      end
    end
  end
end)

Steep::Postconditions::Runner.new(project).run
OUT.close

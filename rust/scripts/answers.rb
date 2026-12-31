# What the checker asked for answers of a project, as lines to compare.
# `CHECKER=ruby` asks the Ruby checker instead of the extension.
RUBY_CHECKER = ENV["CHECKER"] == "ruby"

require RUBY_CHECKER ? "steep/ruby_checker" : "steep"
require "open3"
require "steep/cli"
require "tmpdir"
require_relative "checked_project"
require_relative "inferred_sidecars"
require_relative "ruby_inference"
require_relative "ruby_types"

Steep.logger.level = Logger::UNKNOWN

SERVICE = RUBY_CHECKER ? Steep::Services::RubyTypeCheckService : Steep::Services::TypeCheckService
INFERENCE = Class.new(Steep::Services::SidecarInference) { prepend RubyInference if RUBY_CHECKER }

def range_text(range)
  start, finish = range.values_at(:start, :end)
  "#{start[:line] + 1}:#{start[:character]}-#{finish[:line] + 1}:#{finish[:character]}"
end

def answer_text(answer)
  [answer[:range] && range_text(answer[:range]), answer[:code], answer[:message].inspect].compact.join(" ")
end

def place_of(answer)
  start, finish = answer[:range]&.values_at(:start, :end)
  [*[start, finish].compact.flat_map { [_1[:line], _1[:character]] }, answer_text(answer)].then { |place| [place.size, place] }
end

def section(title, lines) = [title, *lines.map { "  #{_1}" }]

def written_type(type)
  type.is_a?(Array) ? "[#{type.map { written_type(_1) }.join(", ")}]" : type.to_s
end

def extension_types(service, path, target)
  checker = service.instance_variable_get(:@extension_checker)
  return [] if checker.loading_problems(target).any?

  session, registry = checker.send(:ready, target, {})
  checked = session.type_check(service.source_files.fetch(path).content, path.to_s, registry) or return []
  session.typed_nodes(checked).map { _1[1, 5] }
rescue RuntimeError
  # A class of the project's does not build, which the diagnostics report.
  []
end

def types(service)
  service.source_files.keys.sort.flat_map do |path|
    target = service.project.target_for_source_path(path)
    rows = RUBY_CHECKER ? RubyTypes.of(service, path, target) : extension_types(service, path, target)
    section(path, rows.uniq.sort_by { [_1[0, 4], written_type(_1[4])] }.map { |a, b, c, d, type| "#{a}:#{b}-#{c}:#{d} #{written_type(type)}" })
  end
end

# The Ruby checker writes its own backtrace in the message of an internal error.
def without_backtrace(answer)
  answer[:code] == "Ruby::UnexpectedError" ? { **answer, message: answer[:message].split(/\n1\. /).first } : answer
end

def answers(service, signatures)
  check(service, signatures.keys).transform_values { |found| Array(found).map { without_backtrace(_1) } }
end

def checked_lines(label, answers)
  answers.sort_by { |key, _| Array(key).join(" ") }.flat_map do |key, found|
    section("#{label}: #{Array(key).reverse.join(" ")}", Array(found).sort_by { place_of(_1) }.map { answer_text(_1) })
  end
end

PLACES = {
  Dir.pwd => ".",
  RBS::EnvironmentLoader::DEFAULT_CORE_ROOT.to_s => "<core>",
  Gem::Specification.find_by_name("rbs").full_gem_path => "<rbs>"
}.freeze

# The two checkers word an internal error in their own way.
def comparable(text) = RUBY_CHECKER ? text.gsub(/"UnexpectedError: .*/, "UnexpectedError") : text

def portable(line) = PLACES.inject(line.to_s) { |text, (path, name)| text.gsub(path, name) }.rstrip

def difference(name, expected, got)
  Dir.mktmpdir do |dir|
    { "expected" => expected, "got" => got }.each { |side, text| File.write("#{dir}/#{side}", text) }
    output, = Open3.capture2("diff", "-u", "-L", "#{name}.txt", "-L", RUBY_CHECKER ? "the Ruby checker" : "the extension", "expected", "got", chdir: dir)
    output.lines
  end
end

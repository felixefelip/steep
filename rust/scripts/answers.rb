# What the extension answers of a project, as lines to compare.
require "steep"
require "open3"
require "steep/cli"
require "tmpdir"
require_relative "checked_project"
require_relative "inferred_sidecars"

Steep.logger.level = Logger::UNKNOWN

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

def rows(service, path, target)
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
    section(path, rows(service, path, target).uniq.sort_by { [_1[0, 4], written_type(_1[4])] }.map { |a, b, c, d, type| "#{a}:#{b}-#{c}:#{d} #{written_type(type)}" })
  end
end

def answers(service, signatures) = check(service, signatures.keys)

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

def portable(line) = PLACES.inject(line.to_s) { |text, (path, name)| text.gsub(path, name) }.rstrip

def difference(name, expected, got)
  Dir.mktmpdir do |dir|
    { "expected" => expected, "got" => got }.each { |side, text| File.write("#{dir}/#{side}", text) }
    output, = Open3.capture2("diff", "-u", "-L", "#{name}.txt", "-L", "the extension", "expected", "got", chdir: dir)
    output.lines
  end
end

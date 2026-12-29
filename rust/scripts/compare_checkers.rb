# Checks every source and validates every signature of the project in the
# current directory with the Ruby checker and with the extension, as the
# language server's worker does, and compares what they send to the editor,
# how many calls of each kind `steep stats` counts, and where each constant and
# method is defined:
# as the project is, after an unsaved edit of each source that adds a line to
# its top, and after signature edits that load, declare something wrong, do not
# load and do not parse.
#
# usage: bundle exec ruby compare_checkers.rb
require "steep"

ENV_NAME = Steep::Services::ExtensionChecker::ENV_NAME

def service(extension)
  ENV[ENV_NAME] = extension ? "1" : nil
  project = Steep::Project.new(steepfile_path: Pathname.pwd + "Steepfile")
  Steep::Project::DSL.parse(project, project.steepfile_path.read, filename: "Steepfile")
  Steep::Services::TypeCheckService.new(project: project)
end

def load_changes(project)
  loader = Steep::Services::FileLoader.new(base_dir: project.base_dir)
  project.targets.each_with_object({}) do |target, changes|
    loader.each_path_in_target(target) do |path|
      changes[path] ||= [Steep::Services::ContentChange.string(project.absolute_path(path).read)]
    end
  end
end

# A fresh type variable is numbered by how many the process made before it.
def without_counters(message) = message.gsub(/(?<=[A-Z0-9)])\(\d+\)/, "")

def formatted(formatter, diagnostics)
  found = diagnostics&.filter_map { formatter.format(_1) }
  found&.each { _1[:message] = without_counters(_1[:message]) }&.sort_by(&:to_s)
end

def defined_names(file)
  return file.report.instance_variable_get(:@definitions).map(&:first).uniq.map { |name| [name, name] } if file.report

  index = file.typing&.source_index or return []
  (index.constant_index.keys + index.method_index.keys).map { [_1.to_s, _1] }
end

def definitions(file)
  found = defined_names(file).flat_map do |text, name|
    file.definitions_of(name).map { { message: text, range: _1.as_lsp_range, code: "definition" } }
  end
  found.sort_by(&:to_s)
end

def kept(service, path)
  file = service.source_files.fetch(path)
  [{ message: file.call_counts.inspect, code: "calls" }, *definitions(file)]
end

def check(service, signatures)
  project = service.project
  plain = Steep::Diagnostic::LSPFormatter.new
  validated = project.targets.flat_map do |target|
    signatures.filter_map do |path|
      next unless target.possible_signature_file?(path)

      [[target.name, path], formatted(plain, service.validate_signature(path: path, target: target))]
    end
  end
  checked = service.source_files.keys.sort.map do |path|
    target = project.target_for_source_path(path) || project.target_for_inline_source_path(path)
    config = (project.group_for_source_path(path) || target)&.code_diagnostics_config || {}
    formatter = Steep::Diagnostic::LSPFormatter.new(config)
    [path, [*formatted(formatter, service.typecheck_source(path: path, target: target)), *kept(service, path)]]
  end
  (validated + checked).to_h
end

services = [service(false), service(true)]
changes = load_changes(services[0].project)
sources, signatures = changes.partition { |path, _| path.extname != ".rbs" }.map(&:to_h)
failed = 0

compare = lambda do |label|
  seconds = []
  ruby, extension = services.map do |service|
    started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    check(service, signatures.keys).tap { seconds << (Process.clock_gettime(Process::CLOCK_MONOTONIC) - started) }
  end
  different = ruby.keys.reject { ruby[_1] == extension[_1] }
  different.each do |path|
    failed += 1
    puts "#{label}: #{path}"
    (Array(ruby[path]) - Array(extension[path])).each { puts "  only ruby      #{_1.slice(:range, :code, :message)}" }
    (Array(extension[path]) - Array(ruby[path])).each { puts "  only extension #{_1.slice(:range, :code, :message)}" }
  end
  total = ruby.each_value.sum { Array(_1).size }
  puts format("%s: files=%d answers=%d different=%d ruby=%.1fs extension=%.1fs", label, ruby.size, total, different.size, *seconds)
end

services.each { _1.update(changes: changes) }
compare.("as it is")

edited = sources.to_h { |path, (change)| [path, [Steep::Services::ContentChange.string("\n#{change.text}")]] }
services.each { _1.update(changes: edited) }
compare.("unsaved edits")

EDITS = {
  "signature edit" => "class EditedBySteep\n  def edited: () -> Integer\nend\n",
  "wrong signature" => "class EditedBySteep\n  def edited: () -> (Missing | Array)\nend\n",
  "signature that does not load" => "class EditedBySteep\nend\nmodule EditedBySteep\nend\n",
  "library superclass changed" => "class Integer < String\nend\n",
  "signature that does not parse" => "class EditedBySteep\n",
  "signature restored" => ""
}.freeze

path, content = signatures.first
if path
  EDITS.each do |label, added|
    signature = Steep::Services::ContentChange.string("#{content.first.text}\n#{added}")
    services.each { _1.update(changes: { path => [signature] }) }
    compare.(label)
  end
end

exit 1 if failed > 0

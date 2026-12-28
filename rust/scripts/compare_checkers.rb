# Checks every source of the project in the current directory with the Ruby
# checker and with the extension, as the language server's worker does, and
# compares what they send to the editor: as the project is, after an unsaved
# edit of each source that adds a line to its top, and after a signature edit.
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

def check(service)
  project = service.project
  service.source_files.keys.sort.to_h do |path|
    target = project.target_for_source_path(path) || project.target_for_inline_source_path(path)
    config = (project.group_for_source_path(path) || target)&.code_diagnostics_config || {}
    formatter = Steep::Diagnostic::LSPFormatter.new(config)
    diagnostics = service.typecheck_source(path: path, target: target)
    formatted = diagnostics&.filter_map { formatter.format(_1) }
    [path, formatted&.each { _1[:message] = without_counters(_1[:message]) }&.sort_by(&:to_s)]
  end
end

services = [service(false), service(true)]
failed = 0

compare = lambda do |label|
  seconds = []
  ruby, extension = services.map do |service|
    started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    check(service).tap { seconds << (Process.clock_gettime(Process::CLOCK_MONOTONIC) - started) }
  end
  different = ruby.keys.reject { ruby[_1] == extension[_1] }
  different.each do |path|
    failed += 1
    puts "#{label}: #{path}"
    (Array(ruby[path]) - Array(extension[path])).each { puts "  only ruby      #{_1.slice(:range, :code, :message)}" }
    (Array(extension[path]) - Array(ruby[path])).each { puts "  only extension #{_1.slice(:range, :code, :message)}" }
  end
  total = ruby.each_value.sum { Array(_1).size }
  puts format("%s: files=%d diagnostics=%d different=%d ruby=%.1fs extension=%.1fs", label, ruby.size, total, different.size, *seconds)
end

changes = load_changes(services[0].project)
services.each { _1.update(changes: changes) }
compare.("as it is")

sources, signatures = changes.partition { |path, _| path.extname != ".rbs" }.map(&:to_h)
edited = sources.to_h { |path, (change)| [path, [Steep::Services::ContentChange.string("\n#{change.text}")]] }
services.each { _1.update(changes: edited) }
compare.("unsaved edits")

path, content = signatures.first
if path
  signature = "#{content.first.text}\nclass EditedBySteep\n  def edited: () -> Integer\nend\n"
  services.each { _1.update(changes: { path => [Steep::Services::ContentChange.string(signature)] }) }
  compare.("signature edit")
end

exit 1 if failed > 0

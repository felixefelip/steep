# What a type check service answers of the project in the current directory, as
# text or data that two of them can be compared by.
def service(checker)
  project = Steep::Project.new(steepfile_path: Pathname.pwd + "Steepfile")
  Steep::Project::DSL.parse(project, project.steepfile_path.read, filename: "Steepfile")
  checker.new(project: project)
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
def without_counters(message) = message.gsub(/\b([A-Z_]\w*)(?:\(\d+\))+/, '\1')

def formatted(formatter, diagnostics)
  found = diagnostics&.filter_map { formatter.format(_1) }
  found&.each { _1[:message] = without_counters(_1[:message]) }&.sort_by(&:to_s)
end

def defined_names(file)
  return [] unless file.checked?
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
    target = project.target_for_source_path(path)
    config = (project.group_for_source_path(path) || target)&.code_diagnostics_config || {}
    formatter = Steep::Diagnostic::LSPFormatter.new(config)
    [path, [*formatted(formatter, service.typecheck_source(path: path, target: target)), *kept(service, path)]]
  end
  (validated + checked).to_h
end

EDITS = {
  "signature edit" => "class EditedBySteep\n  def edited: () -> Integer\nend\n",
  "wrong signature" => "class EditedBySteep\n  def edited: () -> (Missing | Array)\nend\n",
  "signature that does not load" => "class EditedBySteep\nend\nmodule EditedBySteep\nend\n",
  "library superclass changed" => "class Integer < String\nend\n",
  "signature that does not parse" => "class EditedBySteep\n",
  "signature restored" => ""
}.freeze

def each_node(node, &block)
  yield node
  node.children.each { each_node(_1, &block) if _1.is_a?(Parser::AST::Node) }
end

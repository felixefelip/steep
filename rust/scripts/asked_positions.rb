# Asks the language server about positions of the project in the current
# directory.
require "json"
require_relative "checked_project"

class Asked
  Worker = Steep::Server::InteractionWorker

  attr_reader :service

  # `type_check` replaces the service that asks the extension.
  def initialize(type_check = nil)
    project = type_check&.project || service(Steep::Services::TypeCheckService).project
    @worker = Worker.new(project: project, reader: nil, writer: nil)
    @worker.instance_variable_set(:@service, type_check) if type_check
    @service = @worker.service
    @goto = Steep::Services::GotoService.new(type_check: @service, assignment: Steep::Services::PathAssignment.all)
  end

  def completion_at(path, line, column)
    written_error do
      list = @worker.process_completion(Worker::CompletionJob.new(id: 0, path: path, line: line, column: column, trigger: nil))
      list&.attributes&.fetch(:items)&.map { written(_1) }&.sort
    end
  end

  def at(path, line, column)
    absolute = @service.project.absolute_path(path)
    goto = %i[definition implementation type_definition].to_h do |request|
      [request, written_error { @goto.public_send(request, path: absolute, line: line, column: column).map { place(_1) }.sort }]
    end
    {
      hover: written_error { written(@worker.process_hover(Worker::HoverJob.new(id: 0, path: path, line: line, column: column))) },
      completion: completion_at(path, line, column),
      signature: written_error { written(@worker.process_signature_help(Worker::SignatureHelpJob.new(id: 0, path: path, line: line, column: column))) },
      **goto
    }
  end

  private

  def written_error
    yield
  rescue NameError
    raise
  rescue StandardError => error
    "#{error.class}: #{error.message.lines.first}"
  end

  # A fresh type variable is numbered by how many the process made before it,
  # a class's type parameters keep their variance in Ruby's `new`, and the
  # extension orders a record by its keys.
  def written(answer)
    JSON.generate(answer)
      .gsub(/(?<=[A-Z0-9)])\(\d+\)/, "")
      .gsub(/\b(?:unchecked )?(?:out|in) (?=[A-Z])/, "")
      .then { by_key(_1) }
  end

  RECORD = /\{ (?<fields>\??\w+: (?:[^{}]|(?<nested>\{(?:[^{}]|\g<nested>)*\}))*) \}/

  # Each record's fields, and those of the records in it, in the order of their keys.
  def by_key(text)
    text.gsub(RECORD) { "{ #{by_key(Regexp.last_match[:fields]).split(/, (?=\??\w+: )/).sort.join(", ")} }" }
  end

  def place(location)
    buffer = location.is_a?(RBS::Location) ? location.buffer.name : location.source_buffer.name
    "#{buffer}:#{location.as_lsp_range}"
  end
end

def each_node(node, &block)
  yield node
  node.children.each { each_node(_1, &block) if _1.is_a?(Parser::AST::Node) }
end

def positions(source)
  found = []
  each_node(source) do |node|
    map = node.location or next
    %i[name selector].each { |part| found.push(map.public_send(part)&.begin, map.public_send(part)&.end) if map.respond_to?(part) }
    found << map.expression&.end if %i[const lvar ivar self].include?(node.type)
    found.push(map.expression&.begin, map.end&.begin) if %i[begin end].all? { map.respond_to?(_1) } && map.begin
    found << map.begin.end if %i[send csend].include?(node.type) && map.begin
  end
  found.compact.map { [_1.line, _1.column] }.uniq
end

def parsed(path, text)
  Steep::Source.new_parser.parse(Parser::Source::Buffer.new(path.to_s, 1, source: text))
rescue Parser::SyntaxError
  nil
end

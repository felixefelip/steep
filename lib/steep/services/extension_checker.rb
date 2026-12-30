module Steep
  module Services
    # Type checks sources and validates signatures with the Rust extension, one
    # session per target (felixefelip/steep#946).
    class ExtensionChecker
      # The extension reads no RBS declarations written in Ruby sources.
      class InlineSourcesError < StandardError
        def initialize(target_name)
          super(
            "`inline: true` is not supported: target `#{target_name}` reads RBS declarations from Ruby sources. " \
            "Declare them in `.rbs` files and remove the option from the Steepfile."
          )
        end
      end

      # What the extension answered of the source at `path` holding `text`.
      # `calls` is `nil` where it does not parse.
      class Report
        attr_reader :diagnostics, :calls

        def initialize(path:, text:, diagnostics:, calls:, definitions:)
          @path = path
          @text = text
          @diagnostics = diagnostics
          @calls = calls
          @definitions = definitions
        end

        # Where the constant or method `name` is defined.
        def definitions_of(name)
          @definitions.filter_map { |defined, range| source_range(range) if defined == name }
        end

        private

        def source_range((first_line, first_column, last_line, last_column))
          @buffer ||= ::Parser::Source::Buffer.new(@path.to_s, 1, source: @text)
          ::Parser::Source::Range.new(
            @buffer,
            @buffer.line_range(first_line + 1).begin_pos + first_column,
            @buffer.line_range(last_line + 1).begin_pos + last_column
          )
        end
      end

      # A target's signatures, the text of the project's own in `files`, and
      # what the extension made of them: the problems by path that keep them
      # from loading, or its session on them.
      class TargetState
        attr_reader :target, :libraries, :files, :validated
        attr_accessor :session, :problems, :sources_read

        def initialize(target:, libraries:)
          @target = target
          @libraries = libraries
          @files = {} #: Hash[Pathname, String]
          @validated = {} #: Hash[Pathname, Array[Diagnostic::ExtensionDiagnostic]]
          @problems = {} #: Hash[Pathname, Array[Diagnostic::ExtensionDiagnostic]]
          @loaded = false
          @sources_read = false
        end

        def loaded? = @loaded

        def valid? = problems.empty?

        def loaded!
          @loaded = true
        end

        # A changed file loads after the others, as `RBS::Environment` has it
        # once it is unloaded and added again.
        def write(path, text)
          files.delete(path)
          files[path] = text
          validated.clear
          @loaded = false
        end
      end

      attr_reader :project

      def self.load_extension
        require "steep_rust"
      end

      def self.reject_inline_sources(project)
        target = project.targets.find { |one| [one, *one.groups].any? { !_1.inline_source_pattern.empty? } }
        raise InlineSourcesError, target.name if target
      end

      # The signatures `loader` loads, in that order.
      def self.library_files(loader)
        # `RBS::EnvironmentLoader#load` adds it too.
        loader.add(library: "stringio", version: nil) if loader.core_root && loader.libs.none? { _1.name == "stringio" }

        files = Set[] #: Set[Pathname]
        loader.each_dir do |source, dir|
          RBS::FileFinder.each_file(dir, skip_hidden: !source.is_a?(Pathname)) { |path| files << path }
        end
        files.to_a
      end

      # The files `ConstructorBindingRegistry` and `LiteralMethodRegistry` read.
      def self.project_sources(project)
        loader = FileLoader.new(base_dir: project.base_dir)
        sources = [] #: Array[String]
        literal = [] #: Array[String]

        project.targets.each do |target|
          loader.each_path_in_target(target) do |path|
            absolute = project.absolute_path(path).to_s
            sources << absolute
            next if path.extname == ".erb"

            literal << absolute if target.possible_source_file?(path)
          end
        end

        [sources.uniq, literal]
      end

      # `problem` of a library's signature, reported on the whole of a source.
      def self.library_error((path, problem), text)
        header, detail = problem.full_message.split("\n", 2)
        start = problem.location.as_lsp_range[:start]
        lines = [
          "Type checking failed due to error in library RBS file",
          header,
          "(#{path}:#{start[:line] + 1}:#{start[:character]})"
        ]
        lines << "" << detail if detail

        Diagnostic::ExtensionDiagnostic.new(
          diagnostic_code: "Ruby::LibraryRBSError",
          range: [0, 0, text.count("\n"), text.size - ((text.rindex("\n") || -1) + 1)],
          full_message: lines.join("\n")
        )
      end

      def initialize(project:)
        self.class.reject_inline_sources(project)
        self.class.load_extension

        @project = project
        @states = {} #: Hash[Symbol, TargetState]
      end

      def add_target(target, loader)
        libraries = self.class.library_files(loader).map { |path| [path.to_s, path.read(encoding: "UTF-8")] }
        @states[target.name] = TargetState.new(target: target, libraries: libraries)
      end

      # Each changed path with its whole text.
      def update_signatures(target, changes)
        state = @states.fetch(target.name)
        changes.to_h do |path, content_changes|
          text = content_changes.inject(state.files.fetch(path, "")) { |old, change| change.apply_to(old) }
          state.write(path, text)
          [path, [ContentChange.string(text)]]
        end
      end

      def sources_changed
        @states.each_value { _1.sources_read = false }
      end

      def each_signature_path(target, &block)
        state = @states.fetch(target.name)
        state.libraries.each { |path, _| yield Pathname(path) }
        state.files.each_key(&block)
      end

      # What keeps the target's signatures from loading, by path.
      def loading_problems(target)
        loaded(target).problems
      end

      def library_problems(target, problems)
        files = @states.fetch(target.name).files
        problems.reject { |path, _| files.key?(path) }.flat_map { |path, found| found.map { [path, _1] } }
      end

      def validate(target:, path:)
        state = loaded(target)
        return state.problems.fetch(path, []) unless state.valid?

        if state.validated.empty? && state.files.key?(path)
          state.files.each_key { state.validated[_1] = [] }
          state.validated.merge!(by_path(state.session.validate(state.files.keys.map(&:to_s))))
        end

        state.validated[path] ||= by_path(state.session.validate([path.to_s])).fetch(path, [])
      end

      # `unsaved` is the text of each source the editor holds, by path.
      def report(target:, path:, text:, unsaved:)
        session, registry = ready(target, unsaved)

        rows, calls, definitions = session.report(text, path.to_s, registry)
        diagnostics = rows.map do |code, range, message|
          Diagnostic::ExtensionDiagnostic.new(diagnostic_code: code, range: range, full_message: message)
        end
        Report.new(path: path, text: text, diagnostics: diagnostics, calls: calls, definitions: definitions)
      end

      # What the code of `text` around the position needs, checked. `subtyping`
      # has the target's signatures.
      def check_at(target:, path:, text:, line:, column:, unsaved:, subtyping:)
        source = Source.parse(text, path: path, factory: subtyping.factory).without_unrelated_defs(line: line, column: column)
        session, registry = ready(target, unsaved)
        checked = session.check_at(text, path.to_s, registry, line, column) or raise "#{path} does not parse"

        ExtensionTyping.new(source: source, subtyping: subtyping, session: session, checked: checked)
      end

      private

      def ready(target, unsaved)
        state = loaded(target)
        read_sources(state)
        registry = state.session.fork_registry
        unsaved.each { |source_path, content| registry.ingest_source(content, source_path.to_s) }
        [state.session, registry]
      end

      def loaded(target)
        state = @states.fetch(target.name)
        return state if state.loaded?

        signatures =
          state.libraries.map { |path, text| [path, text, false] } +
          state.files.map { |path, text| [path.to_s, text, true] }
        state.session ||= SteepRust::Session.unloaded(project.base_dir.to_s, target.implicitly_returns_nil, target.underscore_casts)
        problems = state.session.reload(signatures)
        state.problems = by_path(problems)
        state.loaded!
        state
      end

      def by_path(problems)
        problems.each_with_object({}) do |(path, code, range, message), paths| #$ Hash[Pathname, Array[Diagnostic::ExtensionDiagnostic]]
          diagnostic = Diagnostic::ExtensionDiagnostic.new(diagnostic_code: code, range: range, full_message: message)
          (paths[Pathname(path)] ||= []) << diagnostic
        end
      end

      def read_sources(state)
        return if state.sources_read

        state.session.read_project(*self.class.project_sources(project))
        state.sources_read = true
      end
    end
  end
end

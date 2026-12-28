module Steep
  module Services
    # Type checks sources with the Rust extension, one session per target
    # (felixefelip/steep#946).
    class ExtensionChecker
      ENV_NAME = "STEEP_EXTENSION_CHECK"

      Session = _ = Struct.new(:env, :native, :sources_read)

      attr_reader :project

      def self.for(project)
        return unless ENV[ENV_NAME]

        require "steep_rust"
        new(project: project)
      end

      def initialize(project:)
        @project = project
        @sessions = {} #: Hash[Symbol, Session]
      end

      # The extension does not read inline RBS declarations.
      def supports?(signature_service)
        signature_service.latest_env.each_ruby_source.none?
      end

      def sources_changed
        @sessions.each_value { _1.sources_read = false }
      end

      # `unsaved` is the text of each source the editor holds, by path.
      def diagnostics(target:, signature_service:, path:, text:, unsaved:)
        session = session_for(target, signature_service.latest_env)
        registry = session.native.fork_registry
        unsaved.each { |source_path, content| registry.ingest_source(content, source_path.to_s) }

        session.native.diagnostics(text, path.to_s, registry).map do |code, range, message|
          Diagnostic::ExtensionDiagnostic.new(diagnostic_code: code, range: range, full_message: message)
        end
      end

      private

      def session_for(target, env)
        session = @sessions[target.name]
        unless session && session.env.equal?(env)
          session = Session.new(env, new_session(target, env), false)
          @sessions[target.name] = session
        end

        unless session.sources_read
          session.native.read_project(*project_sources)
          session.sources_read = true
        end

        session
      end

      def new_session(target, env)
        signatures = env.each_rbs_source.map { |source| [source.buffer.name.to_s, source.buffer.content] }
        SteepRust::Session.new(signatures, project.base_dir.to_s, [], target.implicitly_returns_nil, target.underscore_casts)
      end

      # The files `ConstructorBindingRegistry` and `LiteralMethodRegistry` read.
      def project_sources
        loader = FileLoader.new(base_dir: project.base_dir)
        sources = [] #: Array[String]
        literal = [] #: Array[String]

        project.targets.each do |target|
          loader.each_path_in_target(target) do |path|
            absolute = project.absolute_path(path).to_s
            sources << absolute
            next if path.extname == ".erb"

            literal << absolute if target.possible_source_file?(path) || target.possible_inline_source_file?(path)
          end
        end

        [sources.uniq, literal]
      end
    end
  end
end

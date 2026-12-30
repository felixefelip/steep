module Steep
  module Services
    class TypeCheckService
      attr_reader :project
      attr_reader :signature_validation_diagnostics
      attr_reader :source_files

      class SourceFile
        attr_reader :path, :content, :report

        def initialize(path:, content:, report:)
          @path = path
          @content = content
          @report = report
        end

        def self.with_report(path:, content:, report:)
          new(path: path, content: content, report: report)
        end

        def self.no_data(path:, content:)
          new(path: path, content: content, report: nil)
        end

        def update_content(content)
          self.class.new(path: path, content: content, report: report)
        end

        def checked? = !report.nil?

        # How many calls are typed, untyped and wrong, or `nil` where the
        # source was not checked.
        def call_counts = report&.calls

        # Where the source defines the constant or method `name`.
        def definitions_of(name) = report ? report.definitions_of(name.to_s) : []

        def diagnostics = report ? report.diagnostics : []
      end

      def initialize(project:)
        @project = project
        @pending_signatures = {} #: Hash[Symbol, Server::ChangeBuffer::changes]

        @source_files = {}
        @signature_services = project.targets.each.with_object({}) do |target, hash| #$ Hash[Symbol, SignatureService]
          loader = Project::Target.construct_env_loader(options: target.options, project: project)
          hash[target.name] = SignatureService.load_from(loader, implicitly_returns_nil: target.implicitly_returns_nil, underscore_casts: target.underscore_casts)
          add_target(target, loader)
        end
        @signature_validation_diagnostics = project.targets.each.with_object({}) do |target, hash| #$ Hash[Symbol, Hash[Pathname, Array[Diagnostic::Signature::Base]]]
          hash[target.name] = {}
        end
      end

      # The signatures the extension checks are given to these only here, for
      # what still reads them in Ruby.
      def signature_services
        while pending = @pending_signatures.shift
          target_name, changes = pending
          @signature_services.fetch(target_name).update(changes)
        end

        @signature_services
      end

      def signature_diagnostics
        signature_diagnostics = {} #: Hash[Pathname, Array[signature_diagnostic]]

        project.targets.each do |target|
          extension_checker.each_signature_path(target) { signature_diagnostics[_1] ||= [] }

          validated = signature_validation_diagnostics.fetch(target.name)
          problems = extension_checker.loading_problems(target)
          (problems.empty? ? validated : problems).each do |path, diagnostics|
            signature_diagnostics[path]&.push(*diagnostics)
          end
        end

        signature_diagnostics
      end

      def diagnostics
        each_diagnostics.to_h
      end

      def each_diagnostics(&block)
        if block
          signature_diagnostics.each do |path, diagnostics|
            yield [path, diagnostics]
          end

          source_files.each_value do |file|
            yield [file.path, file.diagnostics]
          end
        else
          enum_for :each_diagnostics
        end
      end

      def update(changes:)
        Steep.measure "#update_signature" do
          update_signature(changes: changes)
        end

        Steep.measure "#update_sources" do
          update_sources(changes: changes)
        end
      end

      def validate_signature(path:, target:)
        Steep.logger.tagged "#validate_signature(path=#{path})" do
          Steep.measure "validation" do
            signature_validation_diagnostics.fetch(target.name)[path] = extension_checker.validate(target: target, path: path)
          end
        end
      end

      def typecheck_source(path:, target:)
        return unless target

        Steep.logger.tagged "#typecheck_source(path=#{path})" do
          Steep.measure "typecheck" do
            text = source_files.fetch(path).content

            if (problems = extension_checker.loading_problems(target)).empty?
              file = check_file(target: target, path: path, text: text)
              source_files[path] = file
              file.diagnostics
            else
              # `validate_signature` reports the ones of the project's own files. (#2176)
              errors = extension_checker.library_problems(target, problems)
              errors.map { ExtensionChecker.library_error(_1, text) } unless errors.empty?
            end
          end
        end
      end

      def update_signature(changes:)
        Steep.logger.tagged "#update_signature" do
          signature_targets = {} #: Hash[Pathname, Project::Target]
          changes.each do |path, changes|
            if target = project.target_for_signature_path(path) || project.target_for_inline_source_path(path)
              signature_targets[path] = target
            end
          end

          project.targets.each do |target|
            Steep.logger.tagged "#{target.name}" do
              # Load signatures from all project targets but `#unreferenced` ones
              target_changes = changes.select do |path, _|
                signature_target = signature_targets.fetch(path, nil) or next
                signature_target == target || !signature_target.unreferenced
              end

              unless target_changes.empty?
                update_target_signatures(target, target_changes)
              end
            end
          end
        end
      end

      def update_sources(changes:)
        any_change = false
        changes.each do |path, changes|
          if source_file?(path)
            file = source_files[path] || self.class::SourceFile.no_data(path: path, content: "")
            content = changes.inject(file.content) {|text, change| change.apply_to(text) }
            source_files[path] = file.update_content(content)
            any_change = true
          end
        end
        sources_changed if any_change
      end

      # Types a text of the source at `path` around a position. `factory` has the
      # target's signatures.
      def typing_at(target:, path:, factory:)
        ->(text, line:, column:) do
          extension_checker.check_at(target: target, path: path, text: text, line: line, column: column, unsaved: unsaved_sources, factory: factory)
        end
      end

      def unsaved_sources
        source_files.each_value.reject { _1.path.extname == ".erb" }.to_h { [_1.path, _1.content] }
      end

      def check_file(target:, path:, text:)
        report = Steep.logger.tagged "#check_file(#{path}@#{target.name})" do
          extension_checker.report(target: target, path: path, text: text, unsaved: unsaved_sources)
        end

        SourceFile.with_report(path: path, content: text, report: report)
      rescue EncodingError
        SourceFile.no_data(path: path, content: "")
      rescue RuntimeError => exn
        Steep.log_error(exn)
        SourceFile.no_data(path: path, content: text)
      end

      def source_file?(path)
        return true if source_files.key?(path)
        return true if project.target_for_source_path(path)
        return true if project.target_for_inline_source_path(path)
        false
      end

      def signature_file?(path)
        relative_path = project.relative_path(path)
        targets = signature_services.select {|_, sig| sig.files.key?(relative_path) || sig.env_rbs_paths.include?(path) }
        unless targets.empty?
          targets.keys
        end
      end

      private

      def extension_checker
        @extension_checker ||= ExtensionChecker.new(project: project)
      end

      def add_target(target, loader)
        extension_checker.add_target(target, loader)
      end

      def update_target_signatures(target, changes)
        texts = extension_checker.update_signatures(target, changes)
        (@pending_signatures[target.name] ||= {}).merge!(texts)
      end

      def sources_changed
        extension_checker.sources_changed
      end
    end
  end
end

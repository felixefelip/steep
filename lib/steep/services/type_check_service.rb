module Steep
  module Services
    class TypeCheckService
      attr_reader :project
      attr_reader :signature_validation_diagnostics
      attr_reader :source_files

      # The on-disk project index plus every in-memory source buffer. The
      # latter matters to editor checks: an unsaved `class String` reopen must
      # disable folding before the file is written to disk.
      def literal_method_registry
        @literal_method_registry ||= project.literal_method_registry.dup.tap do |registry|
          source_files.each_value do |file|
            next if file.path.extname == ".erb"

            registry.ingest_source(file.content, path_name: file.path.to_s)
          end
        end
      end

      class SourceFile
        attr_reader :path
        attr_reader :target
        attr_reader :content
        attr_reader :node
        attr_reader :typing
        attr_reader :ignores
        attr_reader :report

        def initialize(path:, node:, content:, typing:, ignores:, errors:, report: nil)
          @path = path
          @node = node
          @content = content
          @typing = typing
          @ignores = ignores
          @errors = errors
          @report = report
        end

        def errors = report ? report.diagnostics : @errors

        def self.with_syntax_error(path:, content:, error:)
          new(path: path, node: false, content: content, errors: [error], typing: nil, ignores: nil)
        end

        def self.with_typing(path:, content:, typing:, node:, ignores:)
          new(path: path, node: node, content: content, errors: nil, typing: typing, ignores: ignores)
        end

        def self.with_report(path:, content:, report:)
          new(path: path, content: content, node: false, errors: nil, typing: nil, ignores: nil, report: report)
        end

        def self.no_data(path:, content:)
          new(path: path, content: content, node: false, errors: nil, typing: nil, ignores: nil)
        end

        def update_content(content)
          self.class.new(
            path: path,
            content: content,
            node: node,
            errors: @errors,
            typing: typing,
            ignores: ignores,
            report: report
          )
        end

        # How many calls are typed, untyped and wrong, or `nil` where the
        # source was not checked.
        def call_counts
          return report.calls if report
          return unless typing

          calls = typing.method_calls.values
          [
            calls.count { _1.is_a?(TypeInference::MethodCall::Typed) },
            calls.count { _1.is_a?(TypeInference::MethodCall::Untyped) },
            calls.count { _1.is_a?(TypeInference::MethodCall::Error) || _1.is_a?(TypeInference::MethodCall::NoMethodError) }
          ]
        end

        # Where the source defines the constant or method `name`.
        def definitions_of(name)
          return report.definitions_of(name.to_s) if report
          return [] unless typing

          entry = name.is_a?(RBS::TypeName) ? typing.source_index.entry(constant: name) : typing.source_index.entry(method: name)
          entry.definitions.map { definition_range(_1) }
        end

        def diagnostics
          case
          when errors
            errors
          when typing && ignores
            errors = [] #: Array[Diagnostic::Ruby::Base]
            error_lines = [] #: Array[Integer]

            used_comments = Set[].compare_by_identity #: Set[Source::IgnoreRanges::ignore]

            typing.errors.each do |diagnostic|
              case diagnostic.location
              when ::Parser::Source::Range
                error_lines |= (diagnostic.location.first_line..diagnostic.location.last_line).to_a
                if ignore = ignores.ignore?(diagnostic.location.first_line, diagnostic.location.last_line, diagnostic.diagnostic_code)
                  used_comments << ignore
                  next
                end
              when RBS::Location
                if ignore = ignores.ignore?(diagnostic.location.start_line, diagnostic.location.end_line, diagnostic.diagnostic_code)
                  used_comments << ignore
                  next
                end
              end

              errors << diagnostic
            end

            ignores.each_ignore do |ignore|
              next if used_comments.include?(ignore)

              case ignore
              when Array
                location = RBS::Location.new(ignore[0].location.buffer, ignore[0].location.start_pos, ignore[1].location.end_pos)
              else
                location = ignore.location
              end

              errors << Diagnostic::Ruby::RedundantIgnoreComment.new(location: location)
            end

            ignores.error_ignores.each do |ignore|
              errors << Diagnostic::Ruby::InvalidIgnoreComment.new(comment: ignore.comment)
            end

            errors
          else
            []
          end
        end

        private

        def definition_range(node)
          return node.location.expression if node.type == :const

          parent = node.children[0] if node.type == :casgn
          parent ? parent.location.expression.join(node.location.name) : node.location.name
        end
      end

      def initialize(project:, extension_checker: ExtensionChecker.for(project))
        @project = project
        @extension_checker = extension_checker
        @pending_signatures = {} #: Hash[Symbol, Server::ChangeBuffer::changes]

        @source_files = {}
        @signature_services = project.targets.each.with_object({}) do |target, hash| #$ Hash[Symbol, SignatureService]
          loader = Project::Target.construct_env_loader(options: target.options, project: project)
          hash[target.name] = SignatureService.load_from(loader, implicitly_returns_nil: target.implicitly_returns_nil, underscore_casts: target.underscore_casts)
        end
        @signature_validation_diagnostics = project.targets.each.with_object({}) do |target, hash| #$ Hash[Symbol, Hash[Pathname, Array[Diagnostic::Signature::Base]]]
          hash[target.name] = {}
        end

        project.targets.each { extension_checker.add_target(_1, signature_services.fetch(_1.name)) } if extension_checker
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
        # @type var signature_diagnostics: Hash[Pathname, Array[Diagnostic::Signature::Base]]
        signature_diagnostics = {}

        project.targets.each do |target|
          if extension?(target)
            @extension_checker.each_signature_path(target) { signature_diagnostics[_1] ||= [] }

            validated = signature_validation_diagnostics.fetch(target.name)
            problems = @extension_checker.loading_problems(target)
            (problems.empty? ? validated : problems).each do |path, diagnostics|
              signature_diagnostics[path]&.push(*diagnostics)
            end
            next
          end

          service = signature_services.fetch(target.name)

          service.each_rbs_path do |path|
            signature_diagnostics[path] ||= []
          end

          case service.status
          when SignatureService::SyntaxErrorStatus, SignatureService::AncestorErrorStatus
            service.status.diagnostics.group_by {|diag| diag.location&.buffer&.name&.to_s }.each do |path_string, diagnostics|
              if path_string
                path = Pathname(path_string)
                signature_diagnostics.fetch(path).push(*diagnostics)
              end
            end
          when SignatureService::LoadedStatus
            validation_diagnostics = signature_validation_diagnostics[target.name] || {}
            validation_diagnostics.each do |path, diagnostics|
              signature_diagnostics.fetch(path).push(*diagnostics)
            end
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
            if extension?(target)
              diagnostics = @extension_checker.validate(target: target, path: path)
              next signature_validation_diagnostics.fetch(target.name)[path] = diagnostics
            end

            service = signature_services.fetch(target.name)

            unless target.possible_signature_file?(path) || target.possible_inline_source_file?(path) || service.env_rbs_paths.include?(path)
              raise "#{path} is not library nor signature of #{target.name}"
            end

            case service.status
            when SignatureService::SyntaxErrorStatus
              diagnostics = service.status.diagnostics.select do |diag|
                diag.location or raise
                Pathname(diag.location.buffer.name) == path &&
                  (diag.is_a?(Diagnostic::Signature::SyntaxError) || diag.is_a?(Diagnostic::Signature::UnexpectedError))
              end

            when SignatureService::AncestorErrorStatus
              diagnostics = service.status.diagnostics.select do |diag|
                diag.location or raise
                Pathname(diag.location.buffer.name) == path
              end

            when SignatureService::LoadedStatus
              validator = Signature::Validator.new(checker: service.current_subtyping || raise)
              type_names = service.type_names(paths: Set[path], env: service.latest_env).to_set

              unless type_names.empty?
                Steep.measure2 "Validating #{type_names.size} types" do |sampler|
                  type_names.each do |type_name|
                    sampler.sample(type_name.to_s) do
                      case
                      when type_name.class?
                        validator.validate_one_class(type_name)
                      when type_name.interface?
                        validator.validate_one_interface(type_name)
                      when type_name.alias?
                        validator.validate_one_alias(type_name)
                      end
                    end
                  end
                end
              end

              const_decls = service.const_decls(paths: Set[path], env: service.latest_env)
              unless const_decls.empty?
                Steep.measure2 "Validating #{const_decls.size} constants" do |sampler|
                  const_decls.each do |name, entry|
                    sampler.sample(name.to_s) do
                      validator.validate_one_constant(name, entry)
                    end
                  end
                end
              end

              global_decls = service.global_decls(paths: Set[path])
              unless global_decls.empty?
                Steep.measure2 "Validating #{global_decls.size} globals" do |sampler|
                  global_decls.each do |name, entry|
                    sampler.sample(name.to_s) do
                      validator.validate_one_global(name, entry)
                    end
                  end
                end
              end

              diagnostics = validator.each_error.select do |error|
                error.location or raise
                Pathname(error.location.buffer.name) == path
              end
            end

            source = service.status.files[path]
            if source.is_a?(RBS::Source::Ruby)
              source.diagnostics.each do |d|
                diagnostic = Diagnostic::Signature::InlineDiagnostic.new(d)
                diagnostics.push(diagnostic)
              end
            end

            signature_validation_diagnostics.fetch(target.name)[path] = diagnostics
          end
        end
      end

      def typecheck_source(path:, target:)
        return unless target

        Steep.logger.tagged "#typecheck_source(path=#{path})" do
          Steep.measure "typecheck" do
            next extension_typecheck_source(path: path, target: target) if extension?(target)

            signature_service = signature_services.fetch(target.name)
            subtyping = signature_service.current_subtyping

            if subtyping
              text = source_files.fetch(path).content
              file = type_check_file(target: target, subtyping: subtyping, path: path, text: text) { signature_service.latest_constant_resolver }
              source_files[path] = file

              file.diagnostics
            else
              # Signature loading failed. If the errors originate from library RBS files,
              # they won't be reported by validate_signature (which filters by user file path).
              # Report them on source files so the user knows type checking is broken. (#2176)
              case signature_service.status
              when SignatureService::SyntaxErrorStatus, SignatureService::AncestorErrorStatus
                library_errors = signature_service.status.diagnostics.select do |diag|
                  diag_path = diag.location && Pathname(diag.location.buffer.name)
                  diag_path &&
                    signature_service.env_rbs_paths.include?(diag_path) &&
                    !signature_service.status.files.key?(diag_path)
                end

                unless library_errors.empty?
                  text = source_files.fetch(path).content
                  buffer = RBS::Buffer.new(name: path, content: text)
                  location = RBS::Location.new(buffer: buffer, start_pos: 0, end_pos: text.size)

                  library_errors.map do |error|
                    Diagnostic::Ruby::LibraryRBSError.new(error: error, location: location)
                  end
                end
              end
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
                if texts = @extension_checker&.update_signatures(target, target_changes)
                  (@pending_signatures[target.name] ||= {}).merge!(texts)
                else
                  signature_services.fetch(target.name).update(target_changes)
                end
              end
            end
          end
        end
      end

      def update_sources(changes:)
        any_change = false
        changes.each do |path, changes|
          if source_file?(path)
            file = source_files[path] || SourceFile.no_data(path: path, content: "")
            content = changes.inject(file.content) {|text, change| change.apply_to(text) }
            source_files[path] = file.update_content(content)
            any_change = true
          end
        end
        # Coarse invalidation: any source change blows away the
        # delegation registry. felixefelip/steep#32 — re-parsing the
        # project is cheap compared to type-checking, and granular
        # invalidation would need a path → class-name reverse map
        # that the registry doesn't carry today.
        project.invalidate_delegation_registry! if any_change
        project.invalidate_constructor_binding_registry! if any_change
        project.invalidate_return_forwarding_registry! if any_change
        project.invalidate_return_alias_registry! if any_change
        project.invalidate_literal_method_registry! if any_change
        @literal_method_registry = nil if any_change
        @extension_checker&.sources_changed if any_change
      end

      def extension?(target)
        @extension_checker&.supports?(target)
      end

      def extension_typecheck_source(path:, target:)
        text = source_files.fetch(path).content

        if (problems = @extension_checker.loading_problems(target)).empty?
          file = extension_check_file(target: target, path: path, text: text)
          source_files[path] = file
          file.diagnostics
        else
          # As in `typecheck_source`, `validate_signature` reports the ones of the project's own files. (#2176)
          errors = @extension_checker.library_problems(target, problems)
          errors.map { ExtensionChecker.library_error(_1, text) } unless errors.empty?
        end
      end

      # Checks a text of the source at `path` around a position with the
      # extension, or `nil` where the target is the Ruby checker's.
      def extension_cursor(target:, path:, subtyping:)
        return unless extension?(target)

        ->(text, line:, column:) do
          @extension_checker.check_at(target: target, path: path, text: text, line: line, column: column, unsaved: unsaved_sources, subtyping: subtyping)
        end
      end

      def unsaved_sources
        source_files.each_value.reject { _1.path.extname == ".erb" }.to_h { [_1.path, _1.content] }
      end

      def extension_check_file(target:, path:, text:)
        report = Steep.logger.tagged "#extension_check_file(#{path}@#{target.name})" do
          @extension_checker.report(target: target, path: path, text: text, unsaved: unsaved_sources)
        end

        SourceFile.with_report(path: path, content: text, report: report)
      rescue EncodingError
        SourceFile.no_data(path: path, content: "")
      rescue RuntimeError => exn
        Steep.log_error(exn)
        SourceFile.no_data(path: path, content: text)
      end

      def type_check_file(target:, subtyping:, path:, text:)
        Steep.logger.tagged "#type_check_file(#{path}@#{target.name})" do
          source = Source.parse(text, path: path, factory: subtyping.factory)

          typing = TypeCheckService.type_check(
            source: source,
            subtyping: subtyping,
            constant_resolver: yield,
            cursor: nil,
            contracts: project.contracts,
            postconditions: project.postconditions,
            callbacks: project.callbacks,
            specializations: project.specializations,
            literal_method_registry: literal_method_registry,
            delegation_registry: project.delegation_registry,
            constructor_bindings: project.constructor_binding_registry,
            return_forwarding: project.return_forwarding_registry,
            return_alias: project.return_alias_registry
          )

          ignores = Source::IgnoreRanges.new(ignores: source.ignores)
          SourceFile.with_typing(path: path, content: text, node: source.node, typing: typing, ignores: ignores)
        end
      rescue AnnotationParser::SyntaxError => exn
        error = Diagnostic::Ruby::AnnotationSyntaxError.new(message: exn.message, location: exn.location)
        SourceFile.with_syntax_error(path: path, content: text, error: error)
      rescue ::Parser::SyntaxError => exn
        error = Diagnostic::Ruby::SyntaxError.new(message: exn.message, location: (_ = exn).diagnostic.location)
        SourceFile.with_syntax_error(path: path, content: text, error: error)
      rescue EncodingError => exn
        SourceFile.no_data(path: path, content: "")
      rescue RuntimeError => exn
        Steep.log_error(exn)
        SourceFile.no_data(path: path, content: text)
      end

      # `constructor_bindings` defaults to an empty registry: the reader→param
      # index it carries only feeds the `.new`-site obligation harvesting during
      # the contracts enforcement fixpoint (felixefelip/steep#60). The main
      # check and the LSP providers read already-persisted, already-enforced
      # contracts, so they legitimately need no registry — only the Enforcement
      # / Runner paths pass the real one.
      def self.type_check(
        source:,
        subtyping:,
        constant_resolver:,
        cursor:,
        contracts:,
        postconditions:,
        callbacks:,
        specializations:,
        literal_method_registry:,
        delegation_registry:,
        constructor_bindings:,
        return_forwarding:,
        return_alias:,
        # Opt-in: only the inference passes that consume `typing.branch_envs` ask
        # for them. The check driver and the LSP leave this false and pay nothing.
        record_branch_envs: false
      )
        annotations = source.annotations(block: source.node, factory: subtyping.factory, context: nil)

        # An annotated self type whose name the environment does not declare falls back to
        # the same `Object` this uses when there is NO annotation, and is reported
        # (felixefelip/steep#101). `build_instance` answers an unknown name by raising a
        # bare RuntimeError, so without this a single un-declared name took the whole run
        # down — and the name is typically generated code (`ERBFoo` for a template whose
        # RBS has not been inferred yet), i.e. one the user never wrote.
        unknown_self_type = nil #: RBS::TypeName?

        case annotations.self_type
        when AST::Types::Name::Instance, AST::Types::Name::Singleton
          annotated_name = annotations.self_type.name

          if subtyping.factory.env.class_decls.key?(annotated_name)
            module_name = annotated_name
            module_type =
              if annotations.self_type.is_a?(AST::Types::Name::Singleton)
                annotations.self_type
              else
                AST::Types::Name::Singleton.new(name: annotated_name)
              end
            instance_type = annotations.self_type
          else
            unknown_self_type = annotated_name
            module_name = AST::Builtin::Object.module_name
            module_type = AST::Builtin::Object.module_type
            instance_type = AST::Builtin::Object.instance_type
          end
        else
          module_name = AST::Builtin::Object.module_name
          module_type = AST::Builtin::Object.module_type
          instance_type = AST::Builtin::Object.instance_type
        end

        definition = subtyping.factory.definition_builder.build_instance(module_name)

        const_env = TypeInference::ConstantEnv.new(
          factory: subtyping.factory,
          context: nil,
          resolver: constant_resolver
        )
        type_env = TypeInference::TypeEnv.new(const_env)
        type_env = TypeInference::TypeEnvBuilder.new(
          TypeInference::TypeEnvBuilder::Command::ImportConstantAnnotations.new(annotations),
          TypeInference::TypeEnvBuilder::Command::ImportGlobalDeclarations.new(subtyping.factory),
          TypeInference::TypeEnvBuilder::Command::ImportInstanceVariableDefinition.new(definition, subtyping.factory),
          TypeInference::TypeEnvBuilder::Command::ImportInstanceVariableAnnotations.new(annotations).merge!,
          TypeInference::TypeEnvBuilder::Command::ImportLocalVariableAnnotations.new(annotations)
        ).build(type_env)
        specializations.resolve_persisted(subtyping.factory)
        type_env = type_env.update(class_states: specializations.entering_class_states(source.path))

        # Top-level constant narrowing (felixefelip/rbs_infer#25): a file
        # checked with `# @type self: <class>` (an ERB view) has no method
        # to hang `applies_constants` on, so apply the class's `toplevel`
        # callback entries to the top-level env here — the analogue of
        # `apply_callbacks_for_method`. E.g. `Current` reads in a guarded
        # view then dispatch on the marker-decorated singleton.
        unless callbacks.empty?
          toplevel_updates = callbacks.toplevel_entries(module_name.to_s).each_with_object({}) do |entry, acc|
            acc.merge!(Callbacks::ConstantNarrowing.constant_type_updates(entry.applies_constants, factory: subtyping.factory))
          end
          type_env = type_env.merge(constant_types: toplevel_updates) unless toplevel_updates.empty?
        end

        # Top-level method-entry facts: a body checked with
        # `@type self_method: Klass#method` (an ERB view template, which at
        # runtime IS a method) is the body of that method, so apply the method's
        # entry facts here — the top-level analogue of `apply_method_entry_facts`.
        # Reuses the const-path fact representation and the read-site narrowing
        # (`method_entry_narrowed_type`) verbatim; the annotation supplies the key.
        if (entry_method = annotations.self_method_name) &&
            (facts = postconditions.lookup_method_entry_facts(module_name.to_s, entry_method))
          consts = facts[:consts].transform_values { |rbs_type| subtyping.factory.type(rbs_type) }
          self_methods = facts[:self_methods].transform_values { |rbs_type| subtyping.factory.type(rbs_type) }
          unless consts.empty? && self_methods.empty?
            type_env = type_env.with_method_entry_facts(self_methods: self_methods, consts: consts)
          end
        end

        context = TypeInference::Context.new(
          block_context: nil,
          module_context: TypeInference::Context::ModuleContext.new(
            instance_type: instance_type,
            module_type: module_type,
            implement_name: nil,
            nesting: nil,
            class_name: module_name,
            instance_definition: subtyping.factory.definition_builder.build_instance(module_name),
            module_definition: subtyping.factory.definition_builder.build_singleton(module_name)
          ),
          method_context: nil,
          break_context: nil,
          self_type: instance_type,
          type_env: type_env,
          call_context: TypeInference::MethodCall::TopLevelContext.new,
          variable_context: TypeInference::Context::TypeVariableContext.empty
        )

        typing = Typing.new(source: source, root_context: context, cursor: cursor, record_branch_envs: record_branch_envs)

        if unknown_self_type && source.node
          typing.add_error(
            Diagnostic::Ruby::UnknownSelfTypeAnnotation.new(node: source.node, name: unknown_self_type)
          )
        end

        construction = TypeConstruction.new(
          checker: subtyping,
          annotations: annotations,
          source: source,
          context: context,
          typing: typing,
          contracts: contracts,
          postconditions: postconditions,
          callbacks: callbacks,
          specializations: specializations,
          literal_method_registry: literal_method_registry,
          delegation_registry: delegation_registry,
          constructor_bindings: constructor_bindings,
          return_forwarding: return_forwarding,
          return_alias: return_alias
        )

        if source.node
          left = construction.synthesize(source.node).context.type_env.class_states
          typing.top_level_states = [type_env.class_states, left, specializations.loaded]
          typing.observed_classes = ObjectStates::ClassStates.observed(typing, type_env.class_states, left)
          specializations.entered_classes(source.path, typing.observed_classes)
          specializations.loaded_classes(typing.observed_classes) if typing.started_loaded
        end

        typing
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
    end
  end
end

module Steep
  module Services
    # `TypeCheckService` answered by the Ruby checker, for the extension's
    # answers to be compared with.
    class RubyTypeCheckService < TypeCheckService
      class SourceFile < TypeCheckService::SourceFile
        attr_reader :node, :typing, :ignores, :errors

        def initialize(path:, content:, node: false, typing: nil, ignores: nil, errors: nil)
          super(path: path, content: content, report: nil)
          @node = node
          @typing = typing
          @ignores = ignores
          @errors = errors
        end

        def self.no_data(path:, content:)
          new(path: path, content: content)
        end

        def self.with_syntax_error(path:, content:, error:)
          new(path: path, content: content, errors: [error])
        end

        def self.with_typing(path:, content:, typing:, node:, ignores:)
          new(path: path, content: content, typing: typing, node: node, ignores: ignores)
        end

        def update_content(content)
          self.class.new(path: path, content: content, node: node, typing: typing, ignores: ignores, errors: errors)
        end

        def checked? = !(errors.nil? && typing.nil?)

        def call_counts
          return unless typing

          calls = typing.method_calls.values
          [
            calls.count { _1.is_a?(TypeInference::MethodCall::Typed) },
            calls.count { _1.is_a?(TypeInference::MethodCall::Untyped) },
            calls.count { _1.is_a?(TypeInference::MethodCall::Error) || _1.is_a?(TypeInference::MethodCall::NoMethodError) }
          ]
        end

        def definitions_of(name)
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

      def signature_diagnostics
        # @type var signature_diagnostics: Hash[Pathname, Array[Diagnostic::Signature::Base]]
        signature_diagnostics = {}

        project.targets.each do |target|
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

      def validate_signature(path:, target:)
        Steep.logger.tagged "#validate_signature(path=#{path})" do
          Steep.measure "validation" do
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

      def typing_at(target:, path:, factory:)
        subtyping = signature_services.fetch(target.name).current_subtyping or raise
        ->(text, line:, column:) do
          RubyTypeCheckService.typing_at(
            text,
            line: line,
            column: column,
            path: path,
            subtyping: subtyping,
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
        end
      end

      def self.typing_at(text, line:, column:, path:, subtyping:, **stores)
        source = Source.parse(text, path: path, factory: subtyping.factory).without_unrelated_defs(line: line, column: column)
        typing = type_check(
          source: source,
          subtyping: subtyping,
          constant_resolver: RBS::Resolver::ConstantResolver.new(builder: subtyping.factory.definition_builder),
          cursor: source.buffer.loc_to_pos([line, column]),
          **stores
        )
        CursorTyping.new(typing: typing, subtyping: subtyping)
      end

      def type_check_file(target:, subtyping:, path:, text:)
        Steep.logger.tagged "#type_check_file(#{path}@#{target.name})" do
          source = Source.parse(text, path: path, factory: subtyping.factory)

          typing = RubyTypeCheckService.type_check(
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

      private

      def add_target(...) = nil

      def update_target_signatures(target, changes)
        signature_services.fetch(target.name).update(changes)
      end

      def sources_changed
        # Coarse invalidation: any source change blows away the
        # delegation registry. felixefelip/steep#32 — re-parsing the
        # project is cheap compared to type-checking, and granular
        # invalidation would need a path → class-name reverse map
        # that the registry doesn't carry today.
        project.invalidate_delegation_registry!
        project.invalidate_constructor_binding_registry!
        project.invalidate_return_forwarding_registry!
        project.invalidate_return_alias_registry!
        project.invalidate_literal_method_registry!
        @literal_method_registry = nil
      end
    end
  end
end

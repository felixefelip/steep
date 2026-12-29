module Steep
  module Services
    module HoverProvider

      class Ruby
        attr_reader :service

        def initialize(service:)
          @service = service
        end

        def project
          service.project
        end

        def method_definition_for(factory, type_name, singleton_method: nil, instance_method: nil)
          case
          when instance_method
            factory.definition_builder.build_instance(type_name).methods.fetch(instance_method)
          when singleton_method
            methods = factory.definition_builder.build_singleton(type_name).methods

            if singleton_method == :new
              methods[:new] || methods.fetch(:initialize)
            else
              methods.fetch(singleton_method)
            end
          else
            raise "One of the instance_method or singleton_method is required"
          end
        end

        def typecheck(target, path:, content:, line:, column:)
          subtyping = service.signature_services.fetch(target.name).current_subtyping or return
          if extension = service.extension_cursor(target: target, path: path, subtyping: subtyping)
            return extension.call(content, line: line, column: column)
          end

          source = Source.parse(content, path: path, factory: subtyping.factory)
          source = source.without_unrelated_defs(line: line, column: column)
          resolver = ::RBS::Resolver::ConstantResolver.new(builder: subtyping.factory.definition_builder)
          pos = source.buffer.loc_to_pos([line, column])
          typing = Services::TypeCheckService.type_check(
            source: source,
            subtyping: subtyping,
            constant_resolver: resolver,
            cursor: pos,
            contracts: project.contracts,
            postconditions: project.postconditions,
            callbacks: project.callbacks,
            specializations: project.specializations,
            literal_method_registry: service.literal_method_registry,
            delegation_registry: project.delegation_registry,
            constructor_bindings: project.constructor_binding_registry,
            return_forwarding: project.return_forwarding_registry,
            return_alias: project.return_alias_registry
          )
          CursorTyping.new(typing: typing, subtyping: subtyping)
        rescue
          nil
        end

        def method_name_from_method(context, builder:)
          context.method or raise
          defined_in = context.method.defined_in or raise
          method_name = context.name or raise

          case
          when defined_in.class?
            case
            when builder.build_instance(defined_in).methods.key?(method_name)
              InstanceMethodName.new(type_name: defined_in, method_name: method_name)
            when builder.build_singleton(defined_in).methods.key?(method_name)
              SingletonMethodName.new(type_name: defined_in, method_name: method_name)
            else
              raise
            end
          else
            InstanceMethodName.new(type_name: defined_in, method_name: method_name)
          end
        end

        def content_for(target:, path:, line:, column:)
          file = service.source_files[path] or return
          typing = typecheck(target, path: path, content: file.content, line: line, column: column) or return
          subtyping = typing.subtyping
          locator = Locator::Ruby.new(typing.source)
          result = locator.find(line, column)

          case result
          when Locator::NodeResult
            node = result.node
            parents = result.parents

            case node.type
            when :lvar
              var_name = node.children[0]
              var_type = typing.variable_type(var_name) || AST::Types::Any.instance()

              return VariableContent.new(
                node: node,
                name: var_name,
                type: var_type,
                location: node.location.name # steep:ignore NoMethod
              )

            when :lvasgn
              var_name, _rhs = node.children
              type = typing.variable_type(var_name) || typing.type_of(node: node)

              return VariableContent.new(
                node: node,
                name: var_name,
                type: type,
                location: node.location.name # steep:ignore NoMethod
              )

            when :send, :csend
              result_node =
                case parents[0]&.type
                when :block, :numblock, :itblock
                  if node == parents.fetch(0).children[0]
                    parents.fetch(0)
                  else
                    node
                  end
                else
                  node
                end

              case call = typing.call_of(node: result_node)
              when TypeInference::MethodCall::Typed, TypeInference::MethodCall::Error
                unless call.method_decls.empty?
                  return MethodCallContent.new(
                    node: result_node,
                    method_call: call,
                    narrowed_type: typing.narrowed_type_of(node: result_node),
                    location: node.location.selector # steep:ignore NoMethod
                  )
                end
              end

            when :def, :defs
              method_context = typing.method_context

              if method_context && method_context.method
                if method_context.method_type
                  return DefinitionContent.new(
                    node: node,
                    method_name: method_name_from_method(method_context, builder: subtyping.factory.definition_builder),
                    method_type: method_context.method_type,
                    definition: method_context.method,
                    location: node.loc.name # steep:ignore NoMethod
                  )
                end
              end

            when :const, :casgn
              type = typing.type_of(node: node)
              const_name = typing.constant_name(node: node)

              if const_name
                entry = subtyping.factory.env.constant_entry(const_name) or return

                return ConstantContent.new(
                  location: node.location.name, # steep:ignore NoMethod
                  full_name: const_name,
                  type: type,
                  decl: entry
                )
              end
            end

            TypeContent.new(
              node: node,
              type: typing.type_of(node: node),
              location: node.location.expression
            )

          when Locator::TypeAssertionResult
            pos = typing.source.buffer.loc_to_pos([line, column])

            if (name, location = result.locate_type_name(pos, typing.nesting, subtyping, typing.type_param_names))
              if content = type_name_content(subtyping.factory.env, name, location)
                return content
              end
            end

            assertion_node = result.node.node
            original_node = assertion_node.children[0] or raise

            original_type = typing.type_of(node: original_node)
            asserted_type = typing.type_of(node: assertion_node)

            if original_type != asserted_type
              TypeAssertionContent.new(
                node: assertion_node,
                original_type: original_type,
                asserted_type: asserted_type,
                location: assertion_node.location.expression
              )
            else
              TypeContent.new(
                node: assertion_node,
                type: typing.type_of(node: assertion_node),
                location: assertion_node.location.expression
              )
            end

          when Locator::TypeApplicationResult
            begin
              pos = typing.source.buffer.loc_to_pos([line, column])

              if (name, location = result.locate_type_name(pos, typing.nesting, subtyping, typing.type_param_names))
                if content = type_name_content(subtyping.factory.env, name, location)
                  return content
                end
              end

              nil
            rescue ::RBS::ParsingError
              return nil
            end
          end
        end

        def type_name_content(environment, type_name, location)
          case
          when type_name.class?
            if entry = environment.module_class_entry(type_name)
              decl = case entry
              when ::RBS::Environment::ModuleEntry, ::RBS::Environment::ClassEntry
                entry.primary_decl
              else
                entry.decl
              end

              ClassTypeContent.new(
                location: location,
                decl: decl
              )
            end
          when type_name.interface?
            if entry = environment.interface_decls.fetch(type_name, nil)
              InterfaceTypeContent.new(
                location: location,
                decl: entry.decl
              )
            end
          when type_name.alias?
            if entry = environment.type_alias_decls.fetch(type_name, nil)
              TypeAliasContent.new(
                location: location,
                decl: entry.decl
              )
            end
          end
        end

        def content_for_inline(target:, path:, line:, column:)
          signature = service.signature_services.fetch(target.name)
          source = signature.latest_env.sources.find do
            if _1.is_a?(::RBS::Source::Ruby)
              _1.buffer.name == path
            end
          end

          return unless source.is_a?(::RBS::Source::Ruby)

          locator = Locator::Inline.new(source)
          result = locator.find(line, column)

          case result
          when Locator::InlineTypeNameResult
            return type_name_content(signature.latest_env, result.type_name, result.location)
          else
            Steep.logger.fatal { { result: result.class }.inspect }
          end

          nil
        end
      end
    end
  end
end

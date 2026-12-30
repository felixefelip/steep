module Steep
  module Drivers
    module Utils
      # The sidecars `steep check` infers and writes before it checks.
      class InferredSidecars
        NAMES = { postconditions: "postcondition", contracts: "precondition", specializations: "specialization" }.freeze

        attr_reader :stdout, :stderr

        def initialize(stdout:, stderr:)
          @stdout = stdout
          @stderr = stderr
        end

        # Postconditions first: contract enforcement observes call sites, and a
        # call site's satisfaction can depend on a postcondition establishment —
        # `x = build` importing `x.attr` non-nil so a later `x.save` satisfies
        # `requires self.attr` (felixefelip/steep#56).
        def run(project)
          inference = Services::SidecarInference.new(project)
          print_answers(inference, :postconditions)
          print_answers(inference, :contracts, :specializations)
        end

        private

        def print_answers(inference, *kinds)
          kinds.zip(inference.run(*kinds)) do |kind, answer|
            if answer.is_a?(Services::SidecarInference::Error)
              stderr.puts "Warning: #{NAMES.fetch(kind)} inference failed: #{answer.message}"
              next
            end

            answer.failures.each { stderr.puts "Warning: #{NAMES.fetch(kind)} inference skipped #{_1}" }
            case kind
            when :postconditions then print_postconditions(answer.found)
            when :contracts then print_inferred("Inferred preconditions", answer.found.keys, Services::SidecarInference::CONTRACTS_PATH)
            when :specializations then print_specializations(answer.found)
            end
          end
        end

        def print_postconditions(methods)
          lines = methods.flat_map { |method, ivars| [method, *ivars.map { |name, type| "  #{name}: #{type}" }] }
          print_inferred("Inferred postconditions (ivar refinements)", lines, Services::SidecarInference::POSTCONDITIONS_PATH)
        end

        def print_specializations(found)
          print_inferred("Inferred specializations (return types per argument tuple)", found.tuples, Services::SidecarInference::SPECIALIZATIONS_PATH)
          print_inferred("Inferred string evals (code a call site writes)", found.evals, Services::SidecarInference::STRING_EVALS_PATH)
          print_inferred("Receivers typed but not recorded (taken as untyped)", found.unrecorded.map { |site, type| "#{site}  #{type}" })
        end

        def print_inferred(title, lines, path = nil)
          return if lines.empty?

          stdout.puts Rainbow("# #{title}:").bold
          lines.each { |line| stdout.puts "  #{line}" }
          stdout.puts "  → #{path}" if path
          stdout.puts
        end
      end
    end
  end
end

module Steep
  module Drivers
    class ContractsInfer
      attr_reader :stdout, :stderr

      include Utils::DriverHelper

      def initialize(stdout:, stderr:)
        @stdout = stdout
        @stderr = stderr
      end

      def run
        project = load_config
        path = Services::SidecarInference::CONTRACTS_PATH
        inferred, = Services::SidecarInference.new(project).run(:contracts)
        raise inferred if inferred.is_a?(Services::SidecarInference::Error)

        inferred.failures.each { stderr.puts "Warning: precondition inference skipped #{_1}" }

        if inferred.found.empty?
          stdout.puts "Inferred 0 preconditions; #{path} not written."
        else
          stdout.puts "Inferred #{inferred.found.size} method preconditions:"
          inferred.found.each do |method, requirements|
            stdout.puts "  #{method}"
            requirements.each { stdout.puts "    - #{_1}" }
          end
          stdout.puts
          stdout.puts "Sidecar written to: #{path}"
        end

        0
      end
    end
  end
end

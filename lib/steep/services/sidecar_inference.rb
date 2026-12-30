module Steep
  module Services
    # Infers the sidecars the checks of a project read, with the Rust extension,
    # and writes them (felixefelip/steep#929).
    class SidecarInference
      class Error < StandardError
      end

      POSTCONDITIONS_PATH = Pathname("sig/generated/.steep_postconditions.yml")
      CONTRACTS_PATH = Pathname("sig/generated/.steep_contracts.yml")
      SPECIALIZATIONS_PATH = Pathname("sig/generated/.steep_specializations.yml")
      STRING_EVALS_PATH = Pathname("sig/generated/.steep_string_evals.yml")
      DEFINED_METHODS_PATH = Pathname("sig/generated/.steep_defined_methods.yml")

      # `found` is what was inferred, `sidecars` the text to write by path, `nil`
      # where there is none, and `failures` what could not be checked.
      Inferred = Struct.new(:found, :sidecars, :failures, keyword_init: true)

      # `tuples` are the methods with the arguments they answer to, `evals` the
      # calls that write code, and `unrecorded` the type of each receiver taken
      # as untyped, by the call's place.
      Specializations = Struct.new(:tuples, :evals, :unrecorded, keyword_init: true)

      attr_reader :project

      def initialize(project)
        ExtensionChecker.load_extension
        @project = project
      end

      # Infers each of `kinds` at once, each under the sidecars as they are, and
      # then writes what they came to. Answers an `Inferred` or an `Error` for
      # each.
      def run(*kinds)
        answers = Process.respond_to?(:fork) ? infer_in_processes(kinds) : kinds.map { answer(_1) }
        answers.each { |answer| write(answer.sidecars) if answer.is_a?(Inferred) }
      end

      private

      def answer(kind)
        infer(kind)
      rescue => error
        Error.new("#{error.class}: #{error.message}")
      end

      # The extension answers no signal while it infers, so a process of its own
      # does, which the signal ends.
      def infer_in_processes(kinds)
        children = kinds.map { start(_1) }
        outputs = children.map { |_, reader| reading(reader) }.map(&:value)
        children.zip(outputs).map do |(pid, _), output|
          _, status = Process.wait2(pid)
          output.empty? ? Error.new("the process ended with #{status}") : Marshal.load(output)
        end
      rescue SignalException
        children&.each { |pid, _| stop(pid) }
        raise
      ensure
        children&.each { |_, reader| reader.close }
      end

      def start(kind)
        reader, writer = IO.pipe(binmode: true)
        pid = fork do
          %w[INT TERM].each { trap(_1, "DEFAULT") }
          reader.close
          writer.write(Marshal.dump(answer(kind)))
          writer.close
        ensure
          exit!(0)
        end
        writer.close
        [pid, reader]
      end

      def reading(reader)
        Thread.new do
          Thread.current.report_on_exception = false
          reader.read
        end
      end

      def stop(pid)
        Process.kill(:TERM, pid)
        Process.detach(pid)
      rescue Errno::ESRCH
        # It ended before the signal.
      end

      def infer(kind)
        case kind
        when :postconditions
          sidecar, methods, failures = SteepRust.infer_postconditions(program)
          Inferred.new(found: methods.to_h { |method, ivars| [method, ivars.to_h] }, sidecars: { POSTCONDITIONS_PATH => sidecar }, failures: failures)
        when :contracts
          sidecar, methods, failures = SteepRust.infer_contracts(program)
          Inferred.new(found: methods.to_h, sidecars: { CONTRACTS_PATH => sidecar }, failures: failures)
        when :specializations
          sidecars, tuples, evals, unrecorded, failures = SteepRust.infer_specializations(program)
          Inferred.new(
            found: Specializations.new(tuples: tuples, evals: evals, unrecorded: unrecorded.to_h),
            sidecars: [SPECIALIZATIONS_PATH, STRING_EVALS_PATH, DEFINED_METHODS_PATH].zip(sidecars).to_h,
            failures: failures
          )
        end
      end

      # The project as the extension takes it. A target is checked against its
      # libraries and its own signatures.
      def program
        files = FileLoader.new(base_dir: project.base_dir)
        targets = project.targets.map do |target|
          loader = Project::Target.construct_env_loader(options: target.options, project: project)
          libraries = ExtensionChecker.library_files(loader).map(&:to_s)
          signatures = files.each_path_in_patterns(target.signature_pattern).map { project.absolute_path(_1).to_s }
          sources = files.each_path_in_patterns(target.source_pattern).map(&:to_s)
          [target.name.to_s, target.implicitly_returns_nil, target.underscore_casts, libraries, signatures.uniq - libraries, sources.uniq]
        end
        [project.base_dir.to_s, targets, *ExtensionChecker.project_sources(project)]
      end

      def write(sidecars)
        sidecars.each do |path, text|
          path = project.absolute_path(path)
          if text
            path.dirname.mkpath
            path.write(text)
          elsif path.file?
            path.delete
          end
        end
      end
    end
  end
end

module Steep
  module Diagnostic
    class LSPFormatter
      LSP = LanguageServer::Protocol

      attr_reader :config
      attr_reader :default_severity

      ERROR = :error
      WARNING = :warning
      INFORMATION = :information
      HINT = :hint

      def initialize(config = {}, default_severity: ERROR)
        @config = config
        @default_severity = default_severity

        config.each do |klass, severity|
          validate_severity(klass, severity)
          validate_class(klass)
        end
        validate_severity(:default, default_severity)
      end

      def validate_class(klass)
        unless klass < Diagnostic::Ruby::Base
          raise "Unexpected diagnostics class `#{klass}` given"
        end
      end

      def validate_severity(klass, severity)
        case severity
        when ERROR, WARNING, INFORMATION, HINT, nil
          # ok
        else
          raise "Unexpected severity `#{severity}` is specified for #{klass}"
        end
      end

      def format(diagnostic)
        severity = severity_for(diagnostic)

        if severity
          range = diagnostic.location&.as_lsp_range || raise("#{diagnostic.class} object (#{diagnostic.full_message}) instance must have `#location`")

          diagnostic_class = class_of(diagnostic)

          if diagnostic_class <= Ruby::Base
            description = {
              href: "https://github.com/soutaro/steep/tree/v#{VERSION}/manual/ruby-diagnostics.md##{URI.encode_uri_component(diagnostic.diagnostic_code)}"
            } #: LSP::Interface::CodeDescription::json
          end

          tags = [] #: Array[LSP::Constant::DiagnosticTag::t]

          if diagnostic_class <= Ruby::DeprecatedReference
            tags << LSP::Constant::DiagnosticTag::DEPRECATED
          elsif diagnostic_class <= Signature::DeprecatedTypeName
            tags << LSP::Constant::DiagnosticTag::DEPRECATED
            severity = LSP::Constant::DiagnosticSeverity::WARNING
          end

          json = {
            message: diagnostic.full_message,
            code: diagnostic.diagnostic_code,
            severity: severity,
            range: range,
            codeDescription: description,
          } #: LSP::Interface::Diagnostic::json

          json[:tags] = tags unless tags.empty?

          json
        end
      end

      def class_of(diagnostic)
        diagnostic.is_a?(ExtensionDiagnostic) ? diagnostic.diagnostic_class : diagnostic.class
      end

      def severity_for(diagnostic)
        case config.fetch(class_of(diagnostic), default_severity)
        when ERROR
          LSP::Constant::DiagnosticSeverity::ERROR
        when WARNING
          LSP::Constant::DiagnosticSeverity::WARNING
        when INFORMATION
          LSP::Constant::DiagnosticSeverity::INFORMATION
        when HINT
          LSP::Constant::DiagnosticSeverity::HINT
        when nil
          nil
        end
      end
    end
  end
end

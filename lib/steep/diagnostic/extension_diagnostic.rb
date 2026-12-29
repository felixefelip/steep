module Steep
  module Diagnostic
    # A diagnostic the Rust extension located and worded.
    class ExtensionDiagnostic
      Location = _ = Struct.new(:as_lsp_range)

      attr_reader :diagnostic_code, :full_message, :location

      def initialize(diagnostic_code:, range:, full_message:)
        first_line, first_column, last_line, last_column = range
        @diagnostic_code = diagnostic_code
        @full_message = full_message
        @location = Location.new(
          {
            start: { line: first_line, character: first_column },
            end: { line: last_line, character: last_column }
          }
        )
      end

      def diagnostic_class
        Diagnostic.const_get(diagnostic_code.sub(/\ARBS::/, "Signature::"))
      end
    end
  end
end

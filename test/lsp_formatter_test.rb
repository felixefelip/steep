require_relative "test_helper"

class LSPFormatterTest < Minitest::Test
  include TestHelper
  include Steep

  LSP = LanguageServer::Protocol
  LSPFormatter = Diagnostic::LSPFormatter

  def node
    ::Parser::Ruby33.parse("1+2")
  end

  def test_severity_for
    formatter = LSPFormatter.new(
      {
        Diagnostic::Ruby::FallbackAny => LSPFormatter::INFORMATION
      },
      default_severity: LSPFormatter::ERROR
    )

    assert_equal(
      LSP::Constant::DiagnosticSeverity::INFORMATION,
      formatter.severity_for(
        Diagnostic::Ruby::FallbackAny.new(node: node)
      )
    )

    assert_equal(
      LSP::Constant::DiagnosticSeverity::ERROR,
      formatter.severity_for(
        Diagnostic::Ruby::UnexpectedJump.new(node: node)
      )
    )
  end

  def test_extension_diagnostic
    formatter = LSPFormatter.new({ Diagnostic::Ruby::DeprecatedReference => LSPFormatter::HINT, Diagnostic::Ruby::FallbackAny => nil })
    diagnostic = ->(code) { Diagnostic::ExtensionDiagnostic.new(diagnostic_code: code, range: [0, 1, 2, 3], full_message: "Message") }

    assert_nil formatter.format(diagnostic["Ruby::FallbackAny"])

    json = formatter.format(diagnostic["Ruby::DeprecatedReference"])
    assert_equal "Message", json[:message]
    assert_equal "Ruby::DeprecatedReference", json[:code]
    assert_equal LSP::Constant::DiagnosticSeverity::HINT, json[:severity]
    assert_equal({ start: { line: 0, character: 1 }, end: { line: 2, character: 3 } }, json[:range])
    assert_equal [LSP::Constant::DiagnosticTag::DEPRECATED], json[:tags]
    assert_operator json[:codeDescription][:href], :end_with?, "#Ruby%3A%3ADeprecatedReference"

    json = formatter.format(diagnostic["RBS::DeprecatedTypeName"])
    assert_equal "RBS::DeprecatedTypeName", json[:code]
    assert_equal LSP::Constant::DiagnosticSeverity::WARNING, json[:severity]
    assert_equal [LSP::Constant::DiagnosticTag::DEPRECATED], json[:tags]
  end
end

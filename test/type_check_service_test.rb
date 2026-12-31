require_relative "test_helper"

class TypeCheckServiceTest < Minitest::Test
  include Steep
  include TestHelper
  include ShellHelper

  def dirs
    @dirs ||= []
  end

  ContentChange = Services::ContentChange
  TypeCheckService = Services::TypeCheckService

  def project
    @project ||= Project.new(steepfile_path: Pathname.pwd + "Steepfile").tap do |project|
      Project::DSL.eval(project) do
        target :core do
          check "lib/core.rb"
          signature "sig/core.rbs"
        end

        target :main do
          check "lib/main.rb"
          signature "sig/main.rbs"
        end

        target :test do
          unreferenced!

          check "test/core_test.rb"
          signature "sig/core_test.rbs"
        end
      end
    end
  end

  def reset_changes
    {
      Pathname("lib/core.rb") => [ContentChange.string("")],
      Pathname("sig/core.rbs") => [ContentChange.string("")],
      Pathname("lib/main.rb") => [ContentChange.string("")],
      Pathname("sig/main.rbs") => [ContentChange.string("")],
      Pathname("test/core_test.rb") => [ContentChange.string("")],
      Pathname("sig/core_test.rbs") => [ContentChange.string("")],
    }
  end

  def assert_diagnostic(expected, diagnostic)
    assert_equal expected, diagnostic.diagnostic_class
  end

  def test_update_file__signature
    service = Services::TypeCheckService.new(project: project)

    {
      Pathname("sig/main.rbs") => [ContentChange.string(<<RBS)],
class Customer
end
RBS
    }.tap do |changes|
      service.update(changes: changes)

      assert_operator service.signature_services[:core].files, :key?, Pathname("sig/main.rbs")
      assert_operator service.signature_services[:main].files, :key?, Pathname("sig/main.rbs")
      assert_operator service.signature_services[:test].files, :key?, Pathname("sig/main.rbs")
    end
  end

  def test_update_file__signature_unreferenced
    service = Services::TypeCheckService.new(project: project)

    {
      Pathname("sig/core_test.rbs") => [ContentChange.string(<<RBS)],
class Customer
end
RBS
    }.tap do |changes|
      service.update(changes: changes)

      refute_operator service.signature_services[:core].files, :key?, Pathname("sig/core_test.rbs")
      refute_operator service.signature_services[:main].files, :key?, Pathname("sig/core_test.rbs")
      assert_operator service.signature_services[:test].files, :key?, Pathname("sig/core_test.rbs")
    end
  end

  def test_update_file__ruby
    service = Services::TypeCheckService.new(project: project)

    {
      Pathname("lib/main.rb") => [ContentChange.string(<<RBS)],
class Customer
end
RBS
    }.tap do |changes|
      service.update(changes: changes)

      assert_operator service.source_files, :key?, Pathname("lib/main.rb")
    end
  end

  def test_typing_at__reads_unsaved_source_changes
    service = Services::TypeCheckService.new(project: project)
    service.update(changes: reset_changes)

    upcase = -> do
      target = project.targets.find { _1.name == :core }
      factory = service.signature_services.fetch(:core).current_factory
      typing = service.typing_at(target: target, path: Pathname("lib/core.rb"), factory: factory).call('"a".upcase', line: 1, column: 0)
      typing.type_of(node: typing.source.node).to_s
    end
    assert_equal '"A"', upcase.call

    path = Pathname("lib/main.rb")
    service.update(
      changes: {
        path => [ContentChange.string(<<~RUBY)]
          class String
            def upcase = "override"
          end
        RUBY
      }
    )
    assert_equal "::String", upcase.call

    service.update(changes: { path => [ContentChange.string("class Other; end\n")] })
    assert_equal '"A"', upcase.call
  end

  def test_typecheck__ruby_syntax_error
    service = Services::TypeCheckService.new(project: project)
    service.update(changes: reset_changes)

    {
      Pathname("lib/core.rb") => [ContentChange.string(<<RUBY)],
class Account
RUBY
    }.tap do |changes|
      service.update(changes: changes)

      service.typecheck_source(path: Pathname("lib/core.rb"), target: project.targets.find { _1.name == :core })

      service.source_files[Pathname("lib/core.rb")].tap do |file|
        assert_any!(file.diagnostics, size: 1) do |error|
          assert_diagnostic Diagnostic::Ruby::SyntaxError, error
          assert_equal({ start: { line: 0, character: 13 }, end: { line: 1, character: 0 } }, error.location.as_lsp_range)
        end
      end
    end
  end

  def test_typecheck__ruby_encoding_error
    service = Services::TypeCheckService.new(project: project)
    service.update(changes: reset_changes)

    broken = "寿限無寿限無".encode(Encoding::EUC_JP)

    broken.force_encoding(Encoding::UTF_8)

    {
      Pathname("lib/core.rb") => [ContentChange.string(broken)]
    }.tap do |changes|
      service.update(changes: changes)
      service.typecheck_source(path: Pathname("lib/core.rb"), target: project.targets.find { _1.name == :core })

      service.source_files[Pathname("lib/core.rb")].tap do |file|
        refute_predicate file, :checked?
        assert_equal "", file.content
      end
    end
  end

  def test_typecheck__encoding_error_of_another_file
    service = Services::TypeCheckService.new(project: project)
    service.update(changes: reset_changes)
    broken = "寿限無寿限無".encode(Encoding::EUC_JP).force_encoding(Encoding::UTF_8)
    service.update(
      changes: {
        Pathname("lib/core.rb") => [ContentChange.string(broken)],
        Pathname("lib/main.rb") => [ContentChange.string("1 + ''\n")]
      }
    )

    service.typecheck_source(path: Pathname("lib/main.rb"), target: project.targets.find { _1.name == :main })

    assert_equal ["Ruby::UnresolvedOverloading"], service.diagnostics[Pathname("lib/main.rb")].map(&:diagnostic_code)
  end

  def test_type_check__ruby_annotation_syntax_error
    service = Services::TypeCheckService.new(project: project)
    service.update(changes: reset_changes)

    {
      Pathname("lib/core.rb") => [ContentChange.string(<<RUBY)],
class Account
  # @type self: Array[
end
RUBY
    }.tap do |changes|
      service.update(changes: changes)
      service.typecheck_source(path: Pathname("lib/core.rb"), target: project.targets.find { _1.name == :core })

      service.source_files[Pathname("lib/core.rb")].tap do |file|
        assert_any!(file.diagnostics, size: 1) do |error|
          assert_diagnostic Diagnostic::Ruby::AnnotationSyntaxError, error
          assert_equal({ start: { line: 1, character: 16 }, end: { line: 1, character: 22 } }, error.location.as_lsp_range)
          assert_equal "Type annotation has a syntax error: Syntax error caused by token `pEOF`", error.full_message
        end
      end
    end
  end

  def test_typecheck__ruby_errors
    service = Services::TypeCheckService.new(project: project)
    service.update(changes: reset_changes)

    {
      Pathname("sig/core.rbs") => [ContentChange.string(<<RBS)],
class Core
end
RBS
      Pathname("lib/core.rb") => [ContentChange.string(<<RUBY)],
class Core
end
RUBY
      Pathname("lib/main.rb") => [ContentChange.string(<<RUBY)],
1+""
RUBY
    }.tap do |changes|
      service.update(changes: changes)

      service.typecheck_source(path: Pathname("lib/core.rb"), target: project.targets.find { _1.name == :core })
      service.typecheck_source(path: Pathname("lib/main.rb"), target: project.targets.find { _1.name == :main })

      assert_equal [], service.diagnostics.dig(Pathname("lib/core.rb"))

      service.diagnostics[Pathname("lib/main.rb")].tap do |errors|
        assert_equal 1, errors.size
        assert_diagnostic Diagnostic::Ruby::UnresolvedOverloading, errors[0]
      end
    end
  end

  def test_typecheck__ruby_project_class
    service = Services::TypeCheckService.new(project: project)
    service.update(changes: reset_changes)

    {
      Pathname("sig/core.rbs") => [ContentChange.string(<<RBS)],
class Core
end
RBS
      Pathname("sig/main.rbs") => [ContentChange.string(<<RBS)],
class Main
end
RBS
      Pathname("lib/core.rb") => [ContentChange.string(<<RUBY)],
Core.new
Main.new
RUBY
      Pathname("lib/main.rb") => [ContentChange.string(<<RUBY)],
Core.new
Main.new
RUBY
      Pathname("test/core_test.rb") => [ContentChange.string(<<RUBY)],
Core.new
Main.new
RUBY
    }.tap do |changes|
      service.update(changes: changes)

      service.typecheck_source(path: Pathname("lib/core.rb"), target: project.targets.find { _1.name == :core })
      service.typecheck_source(path: Pathname("lib/main.rb"), target: project.targets.find { _1.name == :main })
      service.typecheck_source(path: Pathname("test/core_test.rb"), target: project.targets.find { _1.name == :test })

      assert_equal [], service.diagnostics.dig(Pathname("lib/core.rb"))
      assert_equal [], service.diagnostics.dig(Pathname("lib/main.rb"))
      assert_equal [], service.diagnostics.dig(Pathname("test/core_test.rb"))
    end
  end

  def test_typecheck__ruby_unreferenced_target
    service = Services::TypeCheckService.new(project: project)
    service.update(changes: reset_changes)

    {
      Pathname("sig/core_test.rbs") => [ContentChange.string(<<RBS)],
class CoreTest
end
RBS
      Pathname("lib/core.rb") => [ContentChange.string(<<RUBY)],
CoreTest.new
RUBY
      Pathname("lib/main.rb") => [ContentChange.string(<<RUBY)],
CoreTest.new
RUBY
      Pathname("test/core_test.rb") => [ContentChange.string(<<RUBY)],
CoreTest.new
RUBY
    }.tap do |changes|
      service.update(changes: changes)

      service.typecheck_source(path: Pathname("lib/core.rb"), target: project.targets.find { _1.name == :core })
      service.typecheck_source(path: Pathname("lib/main.rb"), target: project.targets.find { _1.name == :main })
      service.typecheck_source(path: Pathname("test/core_test.rb"), target: project.targets.find { _1.name == :test })

      service.diagnostics[Pathname("lib/core.rb")].tap do |errors|
        assert_any!(errors, size: 1) do |error|
          assert_equal "Cannot find the declaration of constant: `CoreTest`", error.full_message
        end
      end
      service.diagnostics[Pathname("lib/main.rb")].tap do |errors|
        assert_any!(errors, size: 1) do |error|
          assert_equal "Cannot find the declaration of constant: `CoreTest`", error.full_message
        end
      end
      assert_equal [], service.diagnostics.dig(Pathname("test/core_test.rb"))
    end
  end

  def test_validate__signature
    service = Services::TypeCheckService.new(project: project)
    service.update(changes: reset_changes)

    {
      Pathname("sig/core.rbs") => [ContentChange.string(<<RUBY)],
type core = Array
RUBY
      Pathname("sig/main.rbs") => [ContentChange.string(<<RUBY)],
type main = Array[Integer]
RUBY
    }.tap do |changes|
      service.update(changes: changes)
      service.validate_signature(path: Pathname("sig/core.rbs"), target: project.targets.find { _1.name == :core })
      service.validate_signature(path: Pathname("sig/main.rbs"), target: project.targets.find { _1.name == :main })

      service.diagnostics[Pathname("sig/core.rbs")].tap do |errors|
        assert_any!(errors, size: 1) do |error|
          assert_diagnostic Diagnostic::Signature::InvalidTypeApplication, error
        end
      end

      assert_empty service.diagnostics[Pathname("sig/main.rbs")]
    end
  end

  def test_validate__other_target
    service = Services::TypeCheckService.new(project: project)
    service.update(changes: reset_changes)

    {
      Pathname("sig/core.rbs") => [ContentChange.string(<<RBS)],
class Core
  def foo: () -> Array[Main]
end
RBS
      Pathname("sig/main.rbs") => [ContentChange.string(<<RBS)],
class Main
  def foo: () -> Array[Core]
end
RBS
    }.tap do |changes|
      service.update(changes: changes)
      service.validate_signature(path: Pathname("sig/core.rbs"), target: project.targets.find { _1.name == :core })
      service.validate_signature(path: Pathname("sig/main.rbs"), target: project.targets.find { _1.name == :main })

      assert_empty service.diagnostics[Pathname("sig/core.rbs")]
      assert_empty service.diagnostics[Pathname("sig/main.rbs")]
    end
  end

  def test_validate__unreferenced_target
    service = Services::TypeCheckService.new(project: project)
    service.update(changes: reset_changes)

    {
      Pathname("sig/core.rbs") => [ContentChange.string(<<RBS)],
type core = CoreTest
RBS
      Pathname("sig/main.rbs") => [ContentChange.string(<<RBS)],
type main = CoreTest
RBS
      Pathname("sig/core_test.rbs") => [ContentChange.string(<<RBS)],
class CoreTest
end
RBS
    }.tap do |changes|
      service.update(changes: changes)
      service.validate_signature(path: Pathname("sig/core.rbs"), target: project.targets.find { _1.name == :core })
      service.validate_signature(path: Pathname("sig/main.rbs"), target: project.targets.find { _1.name == :main })
      service.validate_signature(path: Pathname("sig/core_test.rbs"), target: project.targets.find { _1.name == :test })

      service.diagnostics[Pathname("sig/core.rbs")].tap do |errors|
        assert_any!(errors, size: 1) do |error|
          assert_diagnostic Diagnostic::Signature::UnknownTypeName, error
        end
      end
      service.diagnostics[Pathname("sig/main.rbs")].tap do |errors|
        assert_any!(errors, size: 1) do |error|
          assert_diagnostic Diagnostic::Signature::UnknownTypeName, error
        end
      end
      assert_empty service.diagnostics[Pathname("sig/core_test.rbs")]
    end
  end


  def test_update_signature_3
    # Syntax error in RBS will be reported
    service = Services::TypeCheckService.new(project: project)
    service.update(changes: reset_changes)

    {
      Pathname("sig/core.rbs") => [ContentChange.string(<<RBS)],
class Account[z]
end
RBS
    }.tap do |changes|
      service.update(changes: changes)
      service.validate_signature(path: Pathname("sig/core.rbs"), target: project.targets.find { _1.name == :core })

      # SyntaxError is reported to all of the targets
      service.diagnostics[Pathname("sig/core.rbs")].tap do |errors|
        assert_equal 3, errors.size
        errors.each do |error|
          assert_diagnostic Diagnostic::Signature::SyntaxError, error
        end
      end
    end
  end

  def test_signature_error_unknown_outer_module
    service = Services::TypeCheckService.new(project: project)
    service.update(changes: reset_changes)

    {
      Pathname("sig/core.rbs") => [ContentChange.string(<<RBS)],
class Foo::Bar::Baz
end
RBS
    }.tap do |changes|
      service.update(changes: changes)

      service.validate_signature(path: Pathname("sig/core.rbs"), target: project.targets.find { _1.name == :core })

      service.diagnostics[Pathname("sig/core.rbs")].tap do |errors|
        assert_any!(errors, size: 1) do |error|
          assert_diagnostic Diagnostic::Signature::UnknownTypeName, errors[0]
          assert_equal "Cannot find type `::Foo::Bar`", error.full_message
        end
      end
    end
  end

  def test_typecheck__ignore
    service = Services::TypeCheckService.new(project: project)
    service.update(changes: reset_changes)

    {
      Pathname("lib/core.rb") => [ContentChange.string(<<~RUBY)],
        # steep:ignore:start
        1+""
        # steep:ignore:end

        foo() # steep:ignore

        bar() # steep:ignore NoMethod
      RUBY
    }.tap do |changes|
      service.update(changes: changes)
      service.typecheck_source(path: Pathname("lib/core.rb"), target: project.targets.find { _1.name == :core })

      assert_equal [], service.diagnostics[Pathname("lib/core.rb")]
    end
  end

  def test_typecheck__ignore_error
    # Ignore diagnostics based on ignore comment

    service = Services::TypeCheckService.new(project: project)
    service.update(changes: reset_changes)

    {
      Pathname("lib/core.rb") => [ContentChange.string(<<~RUBY)],
        # steep:ignore:start

        # steep:ignore

        foo()
      RUBY
    }.tap do |changes|
      service.update(changes: changes)

      service.typecheck_source(path: Pathname("lib/core.rb"), target: project.targets.find { _1.name == :core })

      assert_equal(
        ["Ruby::NoMethod", "Ruby::InvalidIgnoreComment", "Ruby::InvalidIgnoreComment"],
        service.diagnostics[Pathname("lib/core.rb")].map(&:diagnostic_code)
      )
    end
  end

  def test_typecheck__ignore_redundant
    service = Services::TypeCheckService.new(project: project)
    service.update(changes: reset_changes)

    {
      Pathname("sig/core.rbs") => [ContentChange.string(<<RBS)],
class A
  def foo: -> void
end
RBS
      Pathname("lib/core.rb") => [ContentChange.string(<<RUBY)],
class A
  def foo # steep:ignore
  end
end

1+"" # steep:ignore

# steep:ignore:start
1+2
# steep:ignore:end
RUBY
    }.tap do |changes|
      service.update(changes: changes)

      service.typecheck_source(path: Pathname("lib/core.rb"), target: project.targets.find { _1.name == :core })

      assert_any!(service.diagnostics[Pathname("lib/core.rb")]) do |error|
        assert_diagnostic Diagnostic::Ruby::RedundantIgnoreComment, error
        assert_equal({ start: { line: 1, character: 12 }, end: { line: 1, character: 24 } }, error.location.as_lsp_range)
      end

      assert_any!(service.diagnostics[Pathname("lib/core.rb")]) do |error|
        assert_diagnostic Diagnostic::Ruby::RedundantIgnoreComment, error
        assert_equal({ start: { line: 7, character: 2 }, end: { line: 9, character: 18 } }, error.location.as_lsp_range)
      end
    end
  end

  def test_typecheck_source__ancestor_error_with_library_location
    # Regression test for #2176: When conflicting RBS signatures cause
    # AncestorErrorStatus and the error location points to a library file,
    # typecheck_source should report the errors on source files so the user
    # knows type checking is broken.
    service = Services::TypeCheckService.new(project: project)
    service.update(changes: reset_changes)

    {
      # Integer is declared as `class Integer < Numeric` in the core library.
      # Redefining it with a different superclass causes SuperclassMismatchError
      # whose location points to the library file, not the user's file.
      Pathname("sig/core.rbs") => [ContentChange.string(<<RBS)],
class Integer < String
end
RBS
      Pathname("lib/core.rb") => [ContentChange.string(<<RUBY)],
1 + 2
RUBY
    }.tap do |changes|
      service.update(changes: changes)

      sig_service = service.signature_services[:core]
      assert_instance_of Services::SignatureService::AncestorErrorStatus, sig_service.status

      # typecheck_source should return LibraryRBSError diagnostics for each signature error
      diagnostics = service.typecheck_source(path: Pathname("lib/core.rb"), target: project.targets.find { _1.name == :core })
      refute_nil diagnostics, "Library-originated diagnostics should be reported on source files"
      assert_any!(diagnostics) do |error|
        assert_diagnostic Diagnostic::Ruby::LibraryRBSError, error
        assert_match(/Different superclasses are specified for `::Integer`/, error.full_message)
      end
    end
  end

  def test_typecheck_source__library_syntax_error
    in_tmpdir do
      library = current_dir + "sigs/broken/1.0"
      library.mkpath
      (library + "broken.rbs").write("class Broken\n")

      project = Project.new(steepfile_path: current_dir + "Steepfile")
      Project::DSL.eval(project) do
        target :app do
          repo_path "sigs"
          library "broken"
          check "lib"
          signature "sig"
        end
      end

      service = Services::TypeCheckService.new(project: project)
      service.update(
        changes: {
          Pathname("sig/app.rbs") => [ContentChange.string("class App\nend\n")],
          Pathname("lib/app.rb") => [ContentChange.string("1 + 2\n")]
        }
      )

      diagnostics = service.typecheck_source(path: Pathname("lib/app.rb"), target: project.targets[0])
      assert_equal ["Ruby::LibraryRBSError"], diagnostics.map(&:diagnostic_code)
    end
  end

  def test_typecheck_source__ancestor_error_with_user_file_location
    # When the error location is in a user's RBS file (not a library file),
    # typecheck_source should NOT report it on source files — validate_signature
    # will handle it.
    service = Services::TypeCheckService.new(project: project)
    service.update(changes: reset_changes)

    {
      Pathname("sig/core.rbs") => [ContentChange.string(<<RBS)],
class Hello
end

module Hello
end
RBS
      Pathname("lib/core.rb") => [ContentChange.string(<<RUBY)],
1 + 2
RUBY
    }.tap do |changes|
      service.update(changes: changes)

      sig_service = service.signature_services[:core]
      assert_instance_of Services::SignatureService::AncestorErrorStatus, sig_service.status

      # Error is in a user file, so typecheck_source should not report it
      diagnostics = service.typecheck_source(path: Pathname("lib/core.rb"), target: project.targets.find { _1.name == :core })
      assert_nil diagnostics
    end
  end

end

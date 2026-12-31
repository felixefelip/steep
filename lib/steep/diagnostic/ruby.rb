module Steep
  module Diagnostic
    module Ruby
      class Base
        include Helper

        attr_reader :node
        attr_reader :location

        def initialize(node:, location: node&.location&.expression)
          @node = node
          @location = location
        end

        def header_line
          error_name
        end

        def detail_lines
          nil
        end

        def diagnostic_code
          "Ruby::#{error_name}"
        end
      end

      class IncompatibleAssignment < Base; end
      class UnexpectedPositionalArgument < Base; end
      class InsufficientPositionalArguments < Base; end
      class UnexpectedKeywordArgument < Base; end
      class InsufficientKeywordArguments < Base; end
      class UnresolvedOverloading < Base; end
      class ArgumentTypeMismatch < Base; end
      class NoMethod < Base; end
      class ReturnTypeMismatch < Base; end
      class SetterReturnTypeMismatch < Base; end
      class UnexpectedBlockGiven < Base; end
      class RequiredBlockMissing < Base; end
      class BlockTypeMismatch < Base; end
      class BlockBodyTypeMismatch < Base; end
      class BreakTypeMismatch < Base; end
      class ImplicitBreakValueMismatch < Base; end
      class UnexpectedJump < Base; end
      class UnexpectedJumpValue < Base; end
      class ClassModuleMismatch < Base; end
      class MethodArityMismatch < Base; end
      class MethodParameterMismatch < Base; end
      class DifferentMethodParameterKind < Base; end
      class MethodReturnTypeAnnotationMismatch < Base; end
      class MethodBodyTypeMismatch < Base; end
      class SetterBodyTypeMismatch < Base; end
      class UnexpectedYield < Base; end
      class UnexpectedSuper < Base; end
      class MethodDefinitionMissing < Base; end
      class UnexpectedDynamicMethod < Base; end
      class UnknownConstant < Base; end

      # felixefelip/steep#101. A body annotated `@type self:` / `@type self_method:` with a
      # type name the environment does not declare. Reported instead of raised: the
      # annotation names a type, and an unknown type in an annotation is what diagnostics
      # are for — the same treatment `UnknownConstant` gives a constant in the code.
      #
      # Raising was measurably worse than wrong. The name usually belongs to GENERATED code
      # (an ERB template's `ERBFoo`), so the message named a class the user never typed, and
      # it came out of `RBS::DefinitionBuilder` as a bare RuntimeError — killing the whole
      # run rather than the one file.
      class UnknownSelfTypeAnnotation < Base; end

      autoload :UnknownConstantAssigned, "steep/diagnostic/deprecated/unknown_constant_assigned"
      autoload :ElseOnExhaustiveCase, "steep/diagnostic/deprecated/else_on_exhaustive_case"

      class UnknownInstanceVariable < Base; end
      class UnknownGlobalVariable < Base; end
      class FallbackAny < Base; end
      class UnsatisfiableConstraint < Base; end
      class IncompatibleAnnotation < Base; end
      class UnreachableBranch < Base; end
      class UnreachableValueBranch < Base; end
      class ProcTypeExpected < Base; end
      class MultipleAssignmentConversionError < Base; end
      class UnsupportedSyntax < Base; end
      class UnexpectedError < Base; end
      class SyntaxError < Base; end
      class AnnotationSyntaxError < Base; end
      class FalseAssertion < Base; end
      class UnexpectedTypeArgument < Base; end
      class InsufficientTypeArgument < Base; end
      class TypeArgumentMismatchError < Base; end
      class IncompatibleArgumentForwarding < Base; end
      class ProcHintIgnored < Base; end
      class RBSError < Base; end
      class LibraryRBSError < Base; end
      class InvalidIgnoreComment < Base; end
      class RedundantIgnoreComment < Base; end
      class UnannotatedEmptyCollection < Base; end
      class UnknownRecordKey < Base; end
      class UndeclaredMethodDefinition < Base; end
      class MethodDefinitionInUndeclaredModule < Base; end
      class DeprecatedReference < Base; end
      class PreconditionUnsatisfied < Base; end

      # A `send`/`__send__`/`public_send` spelled with a literal name (felixefelip/steep#137)
      # naming a method the receiver cannot be called with: either no method by that name
      # at all, or — for `public_send`, which respects visibility — a private one, which is
      # a `NoMethodError` at runtime even though the name resolves. Two situations, two
      # messages: the second one is not "no such method", it is "not through this door".
      #
      # `NoMethod`'s judgment, under an ID of its own so a project can tune it separately.
      # `send` is reached for precisely where the method is not statically obvious —
      # runtime-defined methods, an app's own attributes, private API from outside — and
      # `send(:x) if respond_to?(:x)` is careful code this reports, because a guard puts
      # nothing in the RBS.
      class UnresolvedSend < Base; end

      ALL = ObjectSpace.each_object(Class).with_object([]) do |klass, array|
        if klass < Base
          array << klass
        end
      end

      def self.all_error
        @all_error ||= ALL.each.with_object({}) do |klass, hash| #$ Hash[singleton(Base), LSPFormatter::severity]
          hash[klass] = LSPFormatter::ERROR
        end.freeze
      end

      def self.default
        @default ||= _ = all_error.merge(
          {
            AnnotationSyntaxError => :error,
            ArgumentTypeMismatch => :error,
            BlockBodyTypeMismatch => :warning,
            BlockTypeMismatch => :warning,
            BreakTypeMismatch => :hint,
            DeprecatedReference => :warning,
            DifferentMethodParameterKind => :hint,
            FallbackAny => :hint,
            FalseAssertion => :hint,
            ImplicitBreakValueMismatch => :hint,
            IncompatibleAnnotation => :hint,
            IncompatibleArgumentForwarding => :warning,
            IncompatibleAssignment => :hint,
            InsufficientKeywordArguments => :error,
            InsufficientPositionalArguments => :error,
            InsufficientTypeArgument => :hint,
            InvalidIgnoreComment => :warning,
            RedundantIgnoreComment => :warning,
            MethodArityMismatch => :error,
            MethodBodyTypeMismatch => :error,
            MethodDefinitionInUndeclaredModule => :information,
            MethodDefinitionMissing => nil,
            MethodParameterMismatch => :error,
            MethodReturnTypeAnnotationMismatch => :hint,
            MultipleAssignmentConversionError => :hint,
            LibraryRBSError => :error,
            NoMethod => :error,
            ProcHintIgnored => :hint,
            ProcTypeExpected => :hint,
            RBSError => :information,
            RequiredBlockMissing => :error,
            ReturnTypeMismatch => :error,
            SetterBodyTypeMismatch => :information,
            SetterReturnTypeMismatch => :information,
            ClassModuleMismatch => :error,
            SyntaxError => :information,
            TypeArgumentMismatchError => :hint,
            UnannotatedEmptyCollection => :warning,
            UndeclaredMethodDefinition => :warning,
            UnexpectedBlockGiven => :warning,
            UnexpectedDynamicMethod => :hint,
            UnexpectedError => :hint,
            UnexpectedJump => :hint,
            UnexpectedJumpValue => :hint,
            UnexpectedKeywordArgument => :error,
            UnexpectedPositionalArgument => :error,
            UnexpectedSuper => :information,
            UnexpectedTypeArgument => :hint,
            UnexpectedYield => :warning,
            UnknownConstant => :warning,
            UnknownSelfTypeAnnotation => :warning,
            UnknownGlobalVariable => :warning,
            UnknownRecordKey => :information,
            UnknownInstanceVariable => :information,
            UnreachableBranch => :hint,
            UnreachableValueBranch => :hint,
            UnresolvedOverloading => :error,
            UnresolvedSend => :error,
            UnsatisfiableConstraint => :hint,
            UnsupportedSyntax => :hint,
          }
        ).freeze
      end

      def self.strict
        @strict ||= _ = all_error.merge(
          {
            AnnotationSyntaxError => :error,
            ArgumentTypeMismatch => :error,
            BlockBodyTypeMismatch => :error,
            BlockTypeMismatch => :error,
            BreakTypeMismatch => :error,
            DeprecatedReference => :warning,
            DifferentMethodParameterKind => :error,
            FallbackAny => :warning,
            FalseAssertion => :error,
            ImplicitBreakValueMismatch => :information,
            IncompatibleAnnotation => :error,
            IncompatibleArgumentForwarding => :error,
            IncompatibleAssignment => :error,
            InsufficientKeywordArguments => :error,
            InsufficientPositionalArguments => :error,
            InsufficientTypeArgument => :error,
            InvalidIgnoreComment => :warning,
            RedundantIgnoreComment => :warning,
            MethodArityMismatch => :error,
            MethodBodyTypeMismatch => :error,
            MethodDefinitionInUndeclaredModule => :warning,
            MethodDefinitionMissing => :hint,
            MethodParameterMismatch => :error,
            MethodReturnTypeAnnotationMismatch => :error,
            MultipleAssignmentConversionError => :error,
            NoMethod => :error,
            ProcHintIgnored => :information,
            ProcTypeExpected => :error,
            RBSError => :error,
            RequiredBlockMissing => :error,
            ReturnTypeMismatch => :error,
            SetterBodyTypeMismatch => :error,
            SetterReturnTypeMismatch => :error,
            ClassModuleMismatch => :error,
            SyntaxError => :information,
            TypeArgumentMismatchError => :error,
            UnannotatedEmptyCollection => :error,
            UndeclaredMethodDefinition => :warning,
            UnexpectedBlockGiven => :error,
            UnexpectedDynamicMethod => :information,
            UnexpectedError => :information,
            UnexpectedJump => :error,
            UnexpectedJumpValue => :error,
            UnexpectedKeywordArgument => :error,
            UnexpectedPositionalArgument => :error,
            UnexpectedSuper => :error,
            UnexpectedTypeArgument => :error,
            UnexpectedYield => :error,
            UnknownConstant => :error,
            UnknownSelfTypeAnnotation => :error,
            UnknownGlobalVariable => :error,
            UnknownRecordKey => :warning,
            UnknownInstanceVariable => :error,
            UnreachableBranch => :information,
            UnreachableValueBranch => :warning,
            UnresolvedOverloading => :error,
            UnresolvedSend => :error,
            UnsatisfiableConstraint => :error,
            UnsupportedSyntax => :information,
          }
        ).freeze
      end

      def self.lenient
        @lenient ||= _ = all_error.merge(
          {
            AnnotationSyntaxError => :error,
            ArgumentTypeMismatch => :information,
            BlockBodyTypeMismatch => :information,
            BlockTypeMismatch => :information,
            BreakTypeMismatch => :hint,
            DeprecatedReference => :warning,
            DifferentMethodParameterKind => nil,
            FallbackAny => nil,
            FalseAssertion => nil,
            ImplicitBreakValueMismatch => nil,
            IncompatibleAnnotation => nil,
            IncompatibleArgumentForwarding => :information,
            IncompatibleAssignment => :hint,
            InsufficientKeywordArguments => :information,
            InsufficientPositionalArguments => :information,
            InsufficientTypeArgument => nil,
            InvalidIgnoreComment => :warning,
            RedundantIgnoreComment => :hint,
            MethodArityMismatch => :information,
            MethodBodyTypeMismatch => :warning,
            MethodDefinitionInUndeclaredModule => :hint,
            MethodDefinitionMissing => nil,
            MethodParameterMismatch => :warning,
            MethodReturnTypeAnnotationMismatch => nil,
            MultipleAssignmentConversionError => nil,
            LibraryRBSError => :error,
            NoMethod => :information,
            ProcHintIgnored => nil,
            ProcTypeExpected => nil,
            RBSError => :information,
            RequiredBlockMissing => :hint,
            ReturnTypeMismatch => :warning,
            SetterBodyTypeMismatch => nil,
            SetterReturnTypeMismatch => nil,
            ClassModuleMismatch => nil,
            SyntaxError => :information,
            TypeArgumentMismatchError => nil,
            UnannotatedEmptyCollection => :hint,
            UndeclaredMethodDefinition => :information,
            UnexpectedBlockGiven => :hint,
            UnexpectedDynamicMethod => nil,
            UnexpectedError => :hint,
            UnexpectedJump => nil,
            UnexpectedJumpValue => nil,
            UnexpectedKeywordArgument => :information,
            UnexpectedPositionalArgument => :information,
            UnexpectedSuper => nil,
            UnexpectedTypeArgument => nil,
            UnexpectedYield => :information,
            UnknownConstant => :hint,
            UnknownSelfTypeAnnotation => :hint,
            UnknownGlobalVariable => :hint,
            UnknownRecordKey => :hint,
            UnknownInstanceVariable => :hint,
            UnreachableBranch => :hint,
            UnreachableValueBranch => :hint,
            UnresolvedOverloading => :information,
            UnresolvedSend => :information,
            UnsatisfiableConstraint => :hint,
            UnsupportedSyntax => :hint,
          }
        ).freeze
      end

      def self.silent
        @silent ||= ALL.each.with_object({}) do |klass, hash| #$ template
          hash[klass] = nil
        end.freeze
      end
    end
  end
end

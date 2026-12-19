require_relative "test_helper"

class KeptValuesTest < Minitest::Test
  def test_a_kept_value_records_only_the_kept_question_in_the_check_that_kept_it_first
    kept = {} #: Hash[untyped, untyped]
    store = Steep::Specializations::Store.new(methods: {}, source: nil, receivers: {}, bodies: {}, kept: kept)
    first_reads = Steep::Specializations::Reads.new
    first = store.with_reads(first_reads)
    keeper = -> { first.return_type("A#a", "()", factory: nil) }

    first.keep(:answer, &keeper)
    kept.clear
    store.with_reads(Steep::Specializations::Reads.new).keep(:answer, &keeper)

    asked = [] #: Array[Symbol]
    answering = Struct.new(:asked) do
      def answer(question) = asked.push(question.name).then { nil }
    end
    first_reads.same?(answering.new(asked))
    assert_equal [:kept], asked
  end
end

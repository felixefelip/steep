module Steep
  module Specializations
    # One question a check asked its `Store`: the reader it called and what it
    # called it with. Hashed once, since a check's reads, the reads of the check
    # it is asked within and every merge of them key on it.
    class Question
      attr_reader :name, :arguments, :options, :hash

      def initialize(name, arguments, options)
        @name = name
        @arguments = arguments
        @options = options
        @hash = [name, arguments, options].hash
      end

      def eql?(other)
        other.is_a?(Question) && other.hash == hash && other.name == name && other.arguments.eql?(arguments) && other.options.eql?(options)
      end

      alias == eql?
    end

    # The questions one check asked its `Store`, each with the answer it got,
    # in the order first asked. Everything that changes between generations
    # reaches a check through the store, so a later store answering each one
    # the same way is a store under which the check comes out the same.
    #
    # `into`: the reads of the check a part of it is asked within, which every
    # question this part asks is recorded in as well.
    class Reads
      def initialize(into: nil)
        @into = into
        @entries = [] #: Array[[Question, untyped]]
        @answers = {} #: Hash[Question, Array[untyped]]
      end

      def record(question, answer)
        return if @unrecorded

        @into&.record(question, answer)
        seen = (@answers[question] ||= [])
        return if seen.include?(answer)

        seen << answer
        @entries << [question, answer]
      end

      # `yield`, recording none of what it reads.
      def unrecorded
        was, @unrecorded = @unrecorded, true
        yield
      ensure
        @unrecorded = was
      end

      def same?(store)
        @entries.all? { |question, answer| store.answer(question) == answer }
      end

      def merge(other)
        other.entries.each { |question, answer| record(question, answer) }
        self
      end

      protected

      attr_reader :entries
    end

    # What a computation over the store came to, kept across generations as
    # `Checks` keeps a check: handed back while the store answers what it asked
    # as before, with the class exits its checks left merged again.
    class Kept
      Entry = Struct.new(:reads, :value, :class_exits)

      def initialize
        @entries = {} #: Hash[untyped, Entry]
      end

      def clear = @entries.clear

      def value(key, store, class_exits)
        previous = @entries[key]
        if previous&.reads&.same?(store)
          previous.class_exits.each { |left| class_exits.merge!(left) }
          return previous.value
        end

        reads = Reads.new
        left = [] #: Array[Hash[untyped, untyped]]
        value = yield(store.with_reads(reads), left)
        @entries[key] = Entry.new(reads, value, left)
        value
      end
    end

    # What each specialized check of a file came to, kept across generations.
    # A generation whose store answers every question a check asked as it was
    # answered then is handed that check's outcome instead of checking again.
    class Checks
      Outcome = Struct.new(:reads, :returns, :exits, :sites, :class_exits, :receivers, keyword_init: true)

      # `returned`: the type a body returns in a typing, given its key and node.
      # `names`: the readers whose receivers an outcome records (`Receivers`).
      # `unread`: whether a key's body cannot read what its block returns.
      def initialize(overrides:, returned:, names:, unread:)
        @overrides = overrides
        @returned = returned
        @names = names
        @unread = unread
        @outcomes = {} #: Hash[untyped, Outcome]
      end

      attr_reader :unread

      def clear = @outcomes.clear

      # `bodies`: `{ key => [def_node, arguments, node_key, checked_arguments] }`
      # for the bodies of one file this check substitutes. The block checks the
      # file under the store and the substitutions it is given.
      def outcome(bodies, store)
        active = bodies.each_value.to_h { |_, _, node_key, checked| [node_key, checked] }
        previous = @outcomes[active]
        return previous if previous&.reads&.same?(store.with_active(active))

        reads = Reads.new
        @outcomes[active] = outcome_of(yield(store.with_reads(reads), active), bodies, reads)
      end

      private

      def outcome_of(typing, bodies, reads)
        return Outcome.new(reads: reads, returns: {}, exits: {}, sites: {}, class_exits: {}, receivers: {}) unless typing

        Outcome.new(
          reads: reads,
          returns: bodies.to_h { |key, (def_node, _)| [key, @returned.call(typing, def_node, key)] },
          exits: bodies.filter_map do |key, (def_node, arguments)|
            exit = typing.exit_ivars_of(node: def_node)
            [key, exit] if ObjectStates::KeptSelf.exit_kept?(arguments, exit)
          end.to_h,
          sites: Collector.call_sites(typing, overrides: @overrides, unread: @unread),
          class_exits: typing.class_exits,
          receivers: bodies.to_h { |key, (def_node, _)| [key, Receivers.collect(typing, def_node, @names, unwritten: {})] }
        )
      end
    end
  end
end

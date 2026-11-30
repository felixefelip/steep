module Steep
  module Specializations
    module Evals
      # Whether each string eval folded at every call site a run read it under,
      # into a chunk that runs nothing but definitions, by the eval's site
      # (`Folds.site`). One whose every run is placed in the program as checked
      # Ruby calls nothing a reader of the program cannot see; a chunk that runs
      # a call at the eval changes what the flow knows there, and is placed
      # elsewhere.
      class Folds
        # `absent`: what a project whose sidecar lists no folds answers.
        def self.read(base_dir, absent: Set[])
          path = base_dir + DEFAULT_OUTPUT_PATH
          return absent unless path.file?

          raw = YAML.safe_load(path.read)
          sites = raw.is_a?(Hash) && raw["version"] == SCHEMA_VERSION && raw["folded"]
          sites.is_a?(Array) ? sites.to_set { |site| expand(site, base_dir) } : absent
        rescue Psych::Exception
          absent
        end

        # A string eval by its file and the call as written, heredocs included,
        # which moves with no line.
        def self.site(node)
          "#{File.expand_path(node.loc.expression.source_buffer.name)}:#{[node.loc.expression.source, *heredoc_bodies(node)].join(" ").split.join(" ")}"
        end

        def self.heredoc_bodies(node)
          return [] unless node.is_a?(::Parser::AST::Node)

          (node.loc.is_a?(::Parser::Source::Map::Heredoc) ? [node.loc.heredoc_body.source] : []) + node.children.flat_map { |child| heredoc_bodies(child) }
        end

        def self.expand(site, base_dir)
          path, text = site.split(":", 2)
          "#{File.expand_path(path.to_s, base_dir.to_s)}:#{text}"
        end

        def initialize
          @folds = {} #: Hash[String, bool]
        end

        # @return the chunk
        def record(effect, chunk)
          site = effect.kind == :eval && Folds.site(effect.node)
          @folds[site] = @folds.fetch(site, true) && !chunk.nil? && Folds.defines_only?(chunk.source) if site
          chunk
        end

        def self.defines_only?(source)
          body = Source.new_parser.parse(::Parser::Source::Buffer.new("(eval)", source: source))
          TypeInference::ConstructorBindingAnalyzer::BodyCode.code(body, []) { [""] }.nil?
        rescue ::Parser::SyntaxError
          false
        end

        # A frame a call site does not read: every eval its body makes runs
        # there with what the site passes, which is not placed.
        def unread(def_node)
          each_eval(def_node) { |site| @folds[site] = false }
          nil
        end

        def sites(base_dir)
          folded.map do |site|
            path, text = site.split(":", 2)
            "#{Pathname(path.to_s).relative_path_from(base_dir)}:#{text}"
          end.sort
        end

        def folded = @folds.select { |_, folded| folded }.keys.to_set

        private

        def each_eval(node, &block)
          return unless node.is_a?(::Parser::AST::Node)

          if node.type == :send && TypeInference::ClassMemoAnalyzer::STRING_EVALS.include?(node.children[1])
            site = Folds.site(node) and yield site
          end
          node.children.each { |child| each_eval(child, &block) }
        end
      end

      # Which evals a run takes as folded while it checks, and the ones it
      # asked about. An eval taken as unfolded lets out the memos its text
      # names, which can keep it from folding, so a run's folds are checked
      # against what it took and taken again until the two agree.
      class Assumed
        attr_reader :consulted

        def self.all = new(nil)

        # `folded`: the evals taken as folded, nil for every one.
        def initialize(folded, dropped = Set[])
          @folded = folded
          @dropped = dropped
          @consulted = Set[]
        end

        def include?(site)
          @consulted << site
          taken?(site)
        end

        def state = [@folded, @dropped]

        # What to take next from a run's folds, nil when they agree with this.
        # An eval that folded although taken as unfolded is taken as folded
        # before any is dropped: the evals that failed beside it may have
        # failed for the memos its escape let out.
        def next_from(folded)
          gained = @consulted.select { |site| !taken?(site) && folded.include?(site) }.to_set
          return Assumed.new(@folded&.|(gained), @dropped - gained) unless gained.empty?

          lost = @consulted.select { |site| taken?(site) && !folded.include?(site) }.to_set
          Assumed.new(@folded, @dropped | lost) unless lost.empty?
        end

        private

        def taken?(site) = (@folded.nil? || @folded.include?(site)) && !@dropped.include?(site)
      end
    end
  end
end

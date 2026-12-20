module StringEvals
  module Tagging
  end

  class Base
    def self.reader(name)
      class_eval <<~RUBY
        def #{name}
          @#{name}
        end
      RUBY
    end

    def self.flagged(name, enabled)
      class_eval "def #{name}?; true; end" if enabled
    end

    def self.build(name)
      const_set(name, Class.new)
      const_set("#{name}Kind", Module.new)
    end

    def self.tag
      include Tagging
    end

    def self.on_module(name)
      Tagging.module_eval "def #{name}_tag; :#{name}; end"
    end

    def self.handed(owner, name)
      Writer.generate(owner, name)
    end

    def self.maybe(name)
      Writer.generate(self, name) if ENV.key?("STRING_EVALS")
    end

    def self.anonymous(name)
      Writer.generate(Class.new, name)
    end

    def self.on_self_of(name)
      Writer.self_eval(name)
    end

    def self.forwarding(name, arity)
      parameters = arity ? "value" : "..."
      class_eval "def #{name}(#{parameters}); end"
    end

    def self.counted(name)
      class_eval "@count = 1; def #{name}; end"
    end

    def self.on_constant(name)
      class_eval "def Kernel::#{name}_ids; end"
    end
  end

  module Writer
    def self.generate(owner, name)
      owner.class_eval "def #{name}_handed; end"
    end

    def self.self_eval(name)
      class_eval "def #{name}_own; end"
    end
  end

  class Post < Base
    reader :title
    flagged :draft, true
    flagged :hidden, false
    build "Draft"
    tag
    on_module :post
    handed(self, :post)
    counted :tally
    on_constant :tag
    forwarding :relay, nil
    maybe :later
    anonymous :ghost
    on_self_of :writer
  end
end

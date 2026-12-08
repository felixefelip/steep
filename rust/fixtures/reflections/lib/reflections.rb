module Reflections
  class Box
    attr_reader :items

    def initialize
      @items = [:a, :b]
    end
  end

  class Listing
    def self.all(box)
      [*box.items, :c]
    end

    def self.everything
      all(Box.new)
    end

    def self.spliced
      box = Box.new
      parts = [*box.items]
      parts << :c
      parts
    end

    def self.listed = spliced
  end

  class Post
    def self.human_name(index) = index.to_s
  end

  class Probe
    def self.parameters_of(klass, name)
      method_object = begin
        klass.public_instance_method(name)
      rescue NameError
        nil
      end
      method_object ? :found : :missing
    end

    def self.constant_of(name)
      begin
        Reflections.const_get(name)
      rescue NameError
        :missing
      end
    end

    def self.found = parameters_of(Post.singleton_class, :human_name)
    def self.missing = parameters_of(Post.singleton_class, :nothing)
    def self.known_constant = constant_of(:Post)
    def self.unknown_constant = constant_of(:Nowhere)
  end

  class Base
    def self.reader(name)
      class_eval "def #{name}; @#{name}; end"
    end
  end

  class Child < Base
    def self.reader(name)
      super
    end

    reader :title
  end
end

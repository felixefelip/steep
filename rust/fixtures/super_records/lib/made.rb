class Base
  def initialize(name, options)
    @name = name
    @options = normalize(options)
  end

  def normalize(options)
    options.delete(:counter)
    options
  end
end

class Child < Base
  def initialize(name, options)
    super
  end
end

class Maker
  def self.create(name, options)
    made = Child.new(name, options)
    options[:through] ? :through : made
  end
end

Maker.create(:comments, {})

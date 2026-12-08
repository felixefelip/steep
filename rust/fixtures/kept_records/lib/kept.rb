class Reflection
  def initialize(options)
    @options = normalize(options)
    @klass = options[:anonymous_class]
  end

  def normalize(options)
    options.delete(:counter)
    options
  end

  def mark
    @options[:marked] = true
  end
end

class Builds
  def self.build(options)
    Reflection.new(options)
  end
end

Builds.build({})

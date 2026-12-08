class Builder
  def self.build(name, options)
    extension = extensions_for(name)
    options[:extend] = [*options[:extend], extension] if extension
    take(name, options)
  end

  def self.extensions_for(name)
    nil
  end

  def self.take(name, options)
    options
  end
end

Builder.build(:comments, {})

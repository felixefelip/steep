class Module
  def include(*modules)
    modules.reverse_each do |mod|
      mod.send(:append_features, self)
      mod.send(:included, self)
    end

    self
  end

  private

  def included(base)
  end
end

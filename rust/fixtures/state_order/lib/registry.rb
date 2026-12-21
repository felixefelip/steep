class Registry
  def self.inherited(subclass)
    super
    subclass.instance_variable_set(:@z_module, nil)
    subclass.instance_variable_set(:@a_module, nil)
  end

  def self.z_module
    @z_module ||= begin
      mod = Module.new
      finish(mod)
      Builder.wrap(self)
      mod
    end
  end

  def self.a_module
    @a_module ||= Module.new
  end

  def self.finish(mod)
    mod
  end
end

class Builder
  def self.wrap(klass)
    klass
  end
end

class Item < Registry
end

Item.z_module

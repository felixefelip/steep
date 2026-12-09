class Registry
  def self.current
    @current ||= allocate
  end
end

class Maker
  def self.create(model)
    Registry.current
    model
  end

  def self.build(model)
    create(model)
  end
end

Maker.build(Maker)

module Kw
  class Owner
    def self.mark(name) = name
  end

  class Runner
    def self.redefine(owner, name, private: false)
      owner.mark(name) if private
    end

    def self.run
      redefine(Owner, :plain)
      redefine(Owner, :hidden, private: true)
    end
  end
end

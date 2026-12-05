module HashMemo
  class Wheel
    def label = :spoked
  end

  class Registry
    def self.entries
      @entries ||= {}
    end

    entries[:size] = 3
    entries[:size]
    entries[:color]
    entries[:wheel] = Wheel.new
    entries[:wheel].label

    @table = {}
    @table[:a] = 1
    @table[:a]
    @table[:b]
  end
end

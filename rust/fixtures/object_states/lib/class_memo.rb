module ClassMemo
  class Registry
    def self.instance
      @instance ||= new
    end

    def self.count = 1

    count

    class Other
      def self.instance = Registry.instance
    end

    Other.instance
  end

  class Settings
    def self.current
      @current ||= Registry.instance
    end

    Registry.count
  end
end

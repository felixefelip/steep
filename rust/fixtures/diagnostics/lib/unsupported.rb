class Unsupported
  def redone(value)
    while value
      redo
    end
  end

  def flipped(value)
    value.nope if (value == 1)..(value == 2)
  end

  def matched(value)
    case value
    in Integer then value.nope
    end
    value => Integer
    value in Integer
  end

  def scanned(value)
    /(?<word>x)/ =~ value.nope
  end

  def spread(**)
    { **, a: 1 }.nope
  end

  def annotated
    # @type const ANNOTATED: Integer
    # @type instance: Integer
    # @type module: Integer
    # @dynamic unknown
    ANNOTATED.nope
    [1].each do |number|
      # @type const ANNOTATED: Integer
      number.nope
    end
  end
end

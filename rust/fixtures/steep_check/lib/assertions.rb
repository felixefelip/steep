class Assertions
  def numbers
    a = [] #: Array[Integer]
    b = {} #: Hash[Symbol, String]
    c = nil #: Integer?
    d = "x" #: Integer
    e = 1 #: Missing
    f = 1 #: Array[Integer, String]
    g = 1 #: Box[String]
    h = OldBox.new #: OldBox
    i = 1 #: Comparable
    [a, b, c, d, e, f, g, h, i]
  end
end

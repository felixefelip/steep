class Pieces
  def joined(*pieces) = pieces.join(";")

  def spread(*pieces)
    parts = []
    pieces.each { |piece| parts << piece }
    parts.join(";")
  end

  def listed(pieces)
    parts = []
    pieces.each { |piece| parts << piece }
    parts.join(";")
  end

  def calls = [joined("x", "y"), spread("x", "y"), listed(["x", "y"])]
end

class Applications
  def calls(maker)
    maker.make(1) #$ Integer
    maker.make(1) #$ String
    maker.pair(1, "a") #$ Integer, String
    maker.pair(1, "a") #$ Integer
    maker.make(1) #$ Integer, String
    maker.bounded(1) #$ String
    maker.make(1) #$ Missing
    maker.make(1) { } #$ Integer
  end
end

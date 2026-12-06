# Each call reaches a class whose signature names a type that does not exist.

LostInBlock.new.each_lost { }
LostAttr.new.lost
LostTwice.new.twice(1) { 1 }

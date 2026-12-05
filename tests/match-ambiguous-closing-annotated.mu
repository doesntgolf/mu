fun x -> (the [#p {a : [#x], b : [#y, #z]}] x) [#p {a = #x, b = _} -> (), #p {a = _, b = #y} -> ()]

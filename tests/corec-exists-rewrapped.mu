; Unfolding a layer and folding what it has keeps its existentials
; a layer made from another's, opened
let s = corecur go(x = #a) do {head = abstract T in the T x, tail = go x} in
corecur copy(s = s) do s [~{head, tail} -> {head, tail = copy tail}]

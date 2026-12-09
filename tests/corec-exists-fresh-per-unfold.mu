; each unfold opens the layer's types afresh
let s = corecur go(x = #a) do {head = abstract T in the T x, tail = go x} in
s [~{head = a, ..} -> s [~{head = b, ..} -> #c [#c -> a, #d -> b]]]

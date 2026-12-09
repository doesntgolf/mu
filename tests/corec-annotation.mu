type Stream = corec 's. {head : 'a, tail : 's} in
let s = the Stream (corecur go(b = #on) do {head = b, tail = go (b [#on -> #off, #off -> #on])}) in
s [~{tail = ~{head, ..}, ..} -> head]

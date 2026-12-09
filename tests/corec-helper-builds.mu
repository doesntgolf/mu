; A function that only builds codata takes what's yet to be made, so one
; iteration can make more than one layer
let cons x s = ~{head = x, tail = s} in
corecur go(n = 0 using nat) do {head = n, tail = cons n (go (&#succ n))}

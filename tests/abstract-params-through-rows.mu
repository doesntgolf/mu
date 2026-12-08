; An abstract type's parameters are found in its underlying type's rows, past
; row variables they're bound to
let l = abstract T in {e = the T (&#nil), add x (the T l) = the T (&#cons (x, l))} in l

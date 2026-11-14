; The clauses' types unify, so m's type has the numeral's notation, and it's
; the same recursive type as n's
let n = the (rec 'n. [#succ('n), #zero]) &#succ(&#zero) in
n [&#zero -> 5, &#succ(m) -> m]

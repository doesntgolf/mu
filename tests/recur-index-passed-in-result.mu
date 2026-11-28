; The result can't take subterms in: this would apply go to xs itself,
; then to xs again, and never stop
let xs = &#nil in
(recur go(&l <- xs) do fun(acc) -> go(acc)(acc))(xs)

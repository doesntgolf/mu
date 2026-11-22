; A builder of functions, threading a state through
let state = {.bind(m, k) = fun(s) -> m(s) [{a, s2} -> k(a)(s2)], .pure(a) = fun(s) -> {a, s}} in
let get = fun(s) -> {s, s} in
let put(s) = fun(_) -> {{}, s} in
let tick = with state do let n <- get in let _ <- put(nat.add(n, 1)) in pure n in
(with state do let a <- tick in let b <- tick in pure {a, b})(5)

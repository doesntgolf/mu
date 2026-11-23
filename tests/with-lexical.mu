; Binds use the builder of the innermost `with` around them, even within a function
let append(xs, ys) = recur append(&l <- xs) do l [#nil -> ys, #cons(x, t) -> &#cons(x, append(t))] in
let list = {
  .bind(xs, k) = recur bind(&l <- xs) do l [#nil -> &#nil, #cons(x, t) -> append(k(x), bind(t))],
  .pure(a) = &#cons(a, &#nil)
} in
with option do
let f = fun(x) -> let a <- x in pure #got(a) in
let a <- f(#some(#x)) in
pure (with list do let b <- &#cons(#p, &#cons(#q, &#nil)) in pure {a, b})

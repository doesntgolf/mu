; A builder may run the rest of a bind more than once
let append(xs, ys) = recur (l <- xs) do l [#nil -> ys, #cons(x, t) -> &#cons(x, continue(t))] in
let list = {
  .bind(xs, k) = recur (l <- xs) do l [#nil -> &#nil, #cons(x, t) -> append(k(x), continue(t))],
  .pure(a) = &#cons(a, &#nil)
} in
with list do
let a <- &#cons(#p, &#cons(#q, &#nil)) in
let b <- &#cons(#x, &#cons(#y, &#nil)) in
pure {a, b}

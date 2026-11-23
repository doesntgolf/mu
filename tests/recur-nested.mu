recur outer(&l <- &#cons(&#cons(#a, &#nil), &#cons(&#cons(#b, &#nil), &#nil))) do l [#nil -> &#nil, #cons(xs, t) -> recur inner(&m <- xs) do m [#nil -> outer(t), #cons(x, u) -> &#cons(x, inner(u))]]

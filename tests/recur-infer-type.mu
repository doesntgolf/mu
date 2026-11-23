fun(xs) -> recur go(&l <- xs) do l [#nil -> #nil, #cons(_, t) -> go(t)]

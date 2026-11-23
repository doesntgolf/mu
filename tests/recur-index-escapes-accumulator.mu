recur go(&l <- &#nil, prev = #none) do prev [#some(p) -> go(p, prev), #none -> l [#cons(_, t) -> go(t, #some(t)), #nil -> {}]]

recur go(&l <- &#nil, prev = #none) do abstract s in prev [#some (the s p) -> go p prev, #none -> l [#cons (_, t) -> go t (#some (the s t)), #nil -> ()]]

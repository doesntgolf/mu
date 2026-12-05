; But not give them out: the next iteration would take what it gives as its
; own subterms
recur go(&l <- &#cons (#a, &#nil), k = fun rest -> rest) do
  l [#nil -> (), #cons (_, t) -> go (k t) k]

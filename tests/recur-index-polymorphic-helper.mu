let len xs = recur len(&l <- xs) do l [#nil -> &#z, #cons (_, t) -> &#s (len t)] in recur go(&l <- &#cons ((), &#nil)) do l [#nil -> #done, #cons (_, t) -> len t [_ -> go t]]

let append xs ys = recur append(&l <- xs) do l [#nil -> ys, #cons (x, t) -> &#cons (x, append t)] in append (&#cons (#a, &#nil)) (&#cons (#b, &#nil))

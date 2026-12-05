recur go(&l <- &#cons (#a, &#cons (#b, &#cons (#c, &#nil)))) do l [#nil -> #none, #cons (x, t) -> x [#b -> #some t, _ -> go t]]

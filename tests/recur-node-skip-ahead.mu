; An inner recursion returns the node it stopped at, which is still a subterm of
; the outer one's input, so the outer one continues with it
recur dedupe(&l <- &#cons (#a, &#cons (#a, &#cons (#b, &#nil)))) do l [
  #nil -> &#nil,
  #cons (x, t) ->
    let rest = recur skip(&m as here <- t) do m [#nil -> here, #cons (y, u) -> (x, y) [(#a, #a) -> skip u, _ -> here]] in
    &#cons (x, dedupe rest)]

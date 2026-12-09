; A stream is made as far as it's looked at
let from = corecur from(n = 0 using nat) do {head = n, tail = from (&#succ n)} in
let take n s = recur take(&n <- n, s = s) do n [#zero -> &#nil, #succ m -> s [~{head, tail} -> &#cons (head, take m tail)]] in
(take (3 using nat) from, from)

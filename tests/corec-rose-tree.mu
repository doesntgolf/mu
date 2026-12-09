; An infinite tree, whose children are made by an ordinary map over a list
let map f l = recur map(&l <- l) do l [#nil -> &#nil, #cons (x, t) -> &#cons (f x, map t)] in
let t = corecur go(x = 0 using nat) do {label = x, kids = map go (&#cons (&#succ x, &#cons (&#succ (&#succ x), &#nil)))} in
t [~{kids = &#cons (_, &#cons (~{label, ..}, _)), ..} -> label, _ -> 0]

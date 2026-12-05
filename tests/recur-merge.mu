; The whole of either list, as plain data, by naming the node each recursion is at
let merge xs ys = recur merge(&xl as xs <- xs, ys = ys) do xl [#nil -> ys, #cons (x, xt) -> recur inner(&yl as rest <- ys) do yl [#nil -> xs, #cons (y, yt) -> (x, y) [(#lo, _) -> &#cons (x, merge xt rest), _ -> &#cons (y, inner yt)]]] in merge (&#cons (#lo, &#cons (#hi, &#nil))) (&#cons (#mid, &#nil))

; Removing keys in an order other than they were added, through each case of
; filling in a removed node
let m = map nat in
let add_all keys mp = recur add_all(&l <- keys, mp = mp) do l [#nil -> mp, #cons (k, rest) -> add_all rest (m.add k () mp)] in
let remove_all keys mp = recur remove_all(&l <- keys, mp = mp) do l [#nil -> mp, #cons (k, rest) -> remove_all rest (m.remove k mp)] in
let full = add_all (&#cons (5, &#cons (2, &#cons (8, &#cons (1, &#cons (9, &#cons (3, &#cons (7, &#cons (4, &#cons (6, &#cons (0, &#nil))))))))))) m.empty in
let some = remove_all (&#cons (5, &#cons (0, &#cons (8, &#cons (3, &#nil))))) full in
(m.entries some, m.entries (remove_all (&#cons (1, &#cons (2, &#cons (4, &#cons (6, &#cons (7, &#cons (9, &#nil))))))) some))

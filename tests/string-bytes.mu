; bytes reads a string as its UTF-8 bytes, a list of them
let s = "héllo" in
(s, s [&#cons (\h, _) -> #h, _ -> #other],
 recur length(&l <- s, n = 0 using nat) do l [#nil -> n, #cons (_, l) -> length l (&#succ n)])

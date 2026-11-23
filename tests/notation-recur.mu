; Values built from a numeral are shown in its notation
recur go(&n <- 2, acc = 3 using nat) do n [#zero -> acc, #succ(m) -> go(m, &#succ(acc))]

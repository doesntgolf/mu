; Values built from a numeral are shown in its notation
recur (n <- 2, acc = 3) do n [#zero -> acc, #succ(m) -> continue(m, &#succ(acc))]

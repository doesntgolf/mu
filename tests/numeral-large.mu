; A numeral is a machine integer, so a large one is as quick as a small one,
; and so is the successor of one
recur (n <- 3, acc = 1000000000 using nat) do n [#zero -> acc, #succ(m) -> continue(m, &#succ(acc))]

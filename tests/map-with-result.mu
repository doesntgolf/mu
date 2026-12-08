; find gives #ok or #none, for the result builder
let m = map nat in
let env = m.add 1 10 (m.add 2 20 m.empty) in
let sum a b = with result do let x <- m.find a env in let y <- m.find b env in pure nat.add x y in
(sum 1 2, sum 1 3)

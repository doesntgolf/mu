; A set has a compare of its own, so there can be sets of sets
let s = set nat in
let ss = set s in
let a = s.add 1 (s.add 2 s.empty) in
let b = s.add 2 (s.add 1 s.empty) in
(s.equal a b, s.compare a (s.add 0 a), ss.size (ss.add a (ss.add b ss.empty)))

let s = set nat in
let a = s.add 3 (s.add 1 (s.add 2 (s.add 3 s.empty))) in
let b = s.add 4 (s.add 3 s.empty) in
(
	s.elements a, s.size a, s.mem 2 a, s.mem 4 a,
	s.elements (s.union a b), s.elements (s.inter a b),
	s.elements (s.diff a b), s.elements (s.remove 2 a)
)

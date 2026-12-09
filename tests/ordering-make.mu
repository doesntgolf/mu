; New orders, made from others, which maps, sets and sorting take
let down = ordering.reverse nat in
let p = ordering.pair nat down in
let s = set down in
(
	down.compare (1 using nat) 2,
	p.compare (1 using nat, 5 using nat) (1, 3),
	(ordering.on (fun (x, _) -> x) nat).compare (2 using nat, #a) (2, #b),
	list.sort down.compare (&#cons (1 using nat, &#cons (3, &#cons (2, &#nil)))),
	s.elements (s.add 1 (s.add 3 (s.add 2 s.empty)))
)

let r = range nat in
let a = r.make 1 5 in
let b = r.make 3 8 in
(
	r.contains 1 a, r.contains 5 a,
	r.intersect a b, r.span a b,
	r.overlaps a (r.make 5 6), r.within (r.make 2 4) a, r.within a b,
	; Ranges whose upper isn't greater than their lower are empty, and equal
	r.is_empty (r.make 4 4), r.equal (r.make 4 4) (r.make 7 2), r.span (r.make 4 4) b
)

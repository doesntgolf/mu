let iv = interval int in
let a = iv.make 2 (-1) in
let b = iv.make 3 5 in
(
	a, iv.add a b, iv.sub a b, iv.mul a b,
	; Squaring knows it's the same number both times
	iv.mul a a, iv.square a,
	iv.abs a, iv.abs (iv.make (-5) (-2)), iv.negate b, iv.width b,
	iv.contains 0 a, iv.intersect a b, iv.intersect a (iv.make 1 9), iv.hull a b,
	iv.within (iv.point 4) b, iv.equal a (iv.make (-1) 2)
)

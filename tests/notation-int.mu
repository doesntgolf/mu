; Integers, read from numerals' signs and magnitudes before the program runs
let int = {
	.read(n) = #ok(n [#plus(m) -> #nonneg(m), #minus(0) -> #nonneg(0), #minus(&#succ(m)) -> #neg(m)]),
	.show(i) = i [#nonneg(m) -> #plus(m), #neg(m) -> #minus(&#succ(m))]
} in
let negate(i) = i [#nonneg(0) -> #nonneg(0), #nonneg(&#succ(m)) -> #neg(m), #neg(m) -> #nonneg(&#succ(m))] in
{-3 using int, 4 using int, negate(-0 using int), negate(2 using int)}

; A numeral pattern in a notation matches what the notation reads it as,
; and its patterns are checked for exhaustiveness as what they're read as
let bit = {
	.read(n) = n [#plus(0) -> #ok(#off), #plus(_) -> #ok(#on), #minus(_) -> #negative],
	.show(b) = b [#off -> #plus(0), #on -> #plus(1)]
} in
let flip(b) = b [0 using bit -> #on, 1 using bit -> #off] in
let int = {
	.read(n) = #ok(n [#plus(m) -> #nonneg(m), #minus(0) -> #nonneg(0), #minus(&#succ(m)) -> #neg(m)]),
	.show(i) = i [#nonneg(m) -> #plus(m), #neg(m) -> #minus(&#succ(m))]
} in
let sign(i) = i [0 using int -> #zero, #nonneg(_) -> #positive, #neg(_) -> #negative] in
let small(i) = i [-1 using int -> #minus_one, 0 using int -> #zero, 1 using int -> #one, _ -> #other] in
{flip(#on), sign(-3 using int), sign(0 using int), small(5 using int), small(-1 using int)}

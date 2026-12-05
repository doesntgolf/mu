; The prelude's rationals, kept in lowest terms
let r n d = rational.make n d in
let parts x = (int.show (rational.num x), positive.show (rational.den x)) in
let half = r (1 using int) (2 using positive) in
let third = r (-1 using int) (3 using positive) in
let quotient = rational.div half third in
(
	half,
	parts (r (2 using int) (4 using positive)),
	parts (rational.add half third),
	parts (rational.sub half half),
	quotient [#ok q -> #ok (parts q), #zero_division -> #zero_division],
	rational.div half (rational.of_int (0 using int)),
	rational.compare (rational.add half half) (rational.of_int (1 using int)),
	positive.gcd (4 using positive) (6 using positive)
)

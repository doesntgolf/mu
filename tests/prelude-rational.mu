; The prelude's rationals, kept in lowest terms
let r(n, d) = rational.make(n, d) in
let half = r(1 using int, 2 using positive) in
let third = r(-1 using int, 3 using positive) in
{
	r(2 using int, 4 using positive),
	rational.add(half, third),
	rational.sub(half, half),
	rational.div(half, third),
	rational.div(half, rational.of_int(0 using int)),
	rational.compare(rational.add(half, half), rational.of_int(1 using int)),
	positive.gcd(4 using positive, 6 using positive)
}

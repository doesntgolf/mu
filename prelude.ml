(* The prelude: a Mu record, whose fields are in scope in every program *)
let source = {|
; The naturals, from zero, the positive naturals, from one, and the integers
type Nat = rec 'n. [#succ('n), #zero] in
type Positive = rec 'p. [#succ('p), #one] in
type Int = [#neg(Positive), #zero, #pos(Positive)] in
; Bytes, as their bits, most significant first
type Bit = [#0, #1] in
type Byte = {Bit, Bit, Bit, Bit, Bit, Bit, Bit, Bit} in
type Bytes = rec 'l. [#cons(Byte, 'l), #nil] in

let nat =
	let add(the Nat a, the Nat b) =
		the Nat (
			recur add(&a <- a, b = b) do
			a [
				#zero -> b,
				#succ(a) -> add(a, &#succ(b))
			]
		)
	in
	let mul(the Nat a, the Nat b) =
		the Nat (
			recur mul(&a <- a, acc = the Nat &#zero) do
			a [
				#zero -> acc,
				#succ(a) ->
					let acc = add(acc, b) in
					mul(a, acc)
			]
		)
	in
	let compare(the Nat a, the Nat b) =
		recur compare(&a <- a, b = b) do
		a [
			#zero -> b [
				&#zero -> #equal,
				&#succ(_) -> #less
			],
			#succ(a) -> b [
				&#zero -> #greater,
				&#succ(b) -> compare(a, b)
			]
		]
	in
	; So nat is a notation, the naturals' own: numerals as themselves
	let read(n) = n [
		#plus(m) -> #ok(the Nat m),
		#minus(_) -> #negative
	] in
	let show(the Nat m) = #plus(m) in
	{.add = add, .mul = mul, .compare = compare, .read = read, .show = show}
in

; Strings of bytes, as themselves
let bytes = {
	.read(s) = s [#string(b) -> #ok(the Bytes b)],
	.show(the Bytes b) = #string(b)
} in

let byte =
	; n / 2, and what's left, as a bit
	let halve(the Nat n) =
		recur halve(&n <- n, half = the Nat 0, odd = the Bit #0) do
		n [
			#zero -> {half, odd},
			#succ(n) -> odd [
				#0 -> halve(n, half, #1),
				#1 -> halve(n, &#succ(half), #0)
			]
		]
	in
	; The byte n, if it's less than 256
	let of_nat(the Nat n) =
		nat.compare(n, 256) [
			#less ->
				let {n, h} = halve(n) in
				let {n, g} = halve(n) in
				let {n, f} = halve(n) in
				let {n, e} = halve(n) in
				let {n, d} = halve(n) in
				let {n, c} = halve(n) in
				let {n, b} = halve(n) in
				let {_, a} = halve(n) in
				#ok(the Byte {a, b, c, d, e, f, g, h}),
			_ -> #too_large
		]
	in
	let to_nat(the Byte {a, b, c, d, e, f, g, h}) =
		let bit(n, x) =
			let n = nat.add(n, n) in
			x [#0 -> n, #1 -> &#succ(n)]
		in
		bit(bit(bit(bit(bit(bit(bit(bit(0, a), b), c), d), e), f), g), h)
	in
	; Numerals from 0 to 255, and ASCII characters, as themselves
	let read(n) = n [
		#plus(n) -> of_nat(n),
		#minus(_) -> #negative,
		#char(c) -> of_nat(c) [
			#ok({#0, ..} as b) -> #ok(b),
			_ -> #not_ascii
		]
	] in
	; As a character if it's printable, or a space, tab, or newline, or else
	; as a numeral
	let show(the Byte b) =
		let n = to_nat(b) in
		b [
			{#0, #0, #0, _, _, _, _, _} -> n [
				9 or 10 or 13 -> #char(n),
				_ -> #plus(n)
			],
			{#0, #1, #1, #1, #1, #1, #1, #1} or {#1, ..} -> #plus(n),
			_ -> #char(n)
		]
	in
	{.of_nat = of_nat, .to_nat = to_nat, .read = read, .show = show}
in

let positive =
	; The positive n + 1, for a natural n
	let of_succ(the Nat n) =
		the Positive (
			recur of_succ(&n <- n, acc = the Positive &#one) do
			n [
				#zero -> acc,
				#succ(n) -> of_succ(n, &#succ(acc))
			]
		)
	in
	let to_nat(the Positive p) =
		the Nat (
			recur to_nat(&p <- p, acc = 1) do
			p [
				#one -> acc,
				#succ(p) -> to_nat(p, &#succ(acc))
			]
		)
	in
	let add(the Positive a, the Positive b) =
		the Positive (
			recur add(&a <- a, b = b) do
			a [
				#one -> &#succ(b),
				#succ(a) -> add(a, &#succ(b))
			]
		)
	in
	let mul(the Positive a, the Positive b) =
		the Positive (
			recur mul(&a <- a, acc = b) do
			a [
				#one -> acc,
				#succ(a) -> mul(a, add(acc, b))
			]
		)
	in
	let compare(the Positive a, the Positive b) =
		recur compare(&a <- a, b = b) do
		a [
			#one -> b [
				&#one -> #equal,
				&#succ(_) -> #less
			],
			#succ(a) -> b [
				&#one -> #greater,
				&#succ(b) -> compare(a, b)
			]
		]
	in
	; a - b
	let difference(the Positive a, the Positive b) =
		the Int (
			recur difference(&a <- a, b = b) do
			a [
				#one -> b [
					&#one -> #zero,
					&#succ(b) -> #neg(b)
				],
				#succ(a) -> b [
					&#one -> #pos(a),
					&#succ(b) -> difference(a, b)
				]
			]
		)
	in
	; The greatest common divisor, by subtracting the lesser from the greater
	; until they're equal, which takes fewer steps than their sum
	let gcd(the Positive a, the Positive b) =
		the Positive (
			recur gcd(&steps <- nat.add(to_nat(a), to_nat(b)), a = a, b = b) do
			steps [
				#zero -> a,
				#succ(steps) -> difference(a, b) [
					#zero -> a,
					#pos(d) -> gcd(steps, d, b),
					#neg(d) -> gcd(steps, a, d)
				]
			]
		)
	in
	let read(n) = n [
		#plus(&#succ(m)) -> #ok(of_succ(m)),
		#plus(&#zero) -> #not_positive,
		#minus(_) -> #negative
	] in
	let show(the Positive p) = #plus(to_nat(p)) in
	{
		.of_succ = of_succ, .to_nat = to_nat, .add = add, .mul = mul, .compare = compare,
		.difference = difference, .gcd = gcd, .read = read, .show = show
	}
in

let int =
	let of_nat(the Nat n) =
		the Int (n [
			&#zero -> #zero,
			&#succ(m) -> #pos(positive.of_succ(m))
		])
	in
	let negate(the Int a) =
		the Int (a [
			#neg(p) -> #pos(p),
			#zero -> #zero,
			#pos(p) -> #neg(p)
		])
	in
	let add(the Int a, the Int b) =
		the Int (a [
			#zero -> b,
			#pos(x) -> b [
				#zero -> a,
				#pos(y) -> #pos(positive.add(x, y)),
				#neg(y) -> positive.difference(x, y)
			],
			#neg(x) -> b [
				#zero -> a,
				#pos(y) -> positive.difference(y, x),
				#neg(y) -> #neg(positive.add(x, y))
			]
		])
	in
	let sub(the Int a, the Int b) = add(a, negate(b)) in
	let mul(the Int a, the Int b) =
		the Int (a [
			#zero -> #zero,
			#pos(x) -> b [
				#zero -> #zero,
				#pos(y) -> #pos(positive.mul(x, y)),
				#neg(y) -> #neg(positive.mul(x, y))
			],
			#neg(x) -> b [
				#zero -> #zero,
				#pos(y) -> #neg(positive.mul(x, y)),
				#neg(y) -> #pos(positive.mul(x, y))
			]
		])
	in
	; -0 is zero
	let read(n) = n [
		#plus(m) -> #ok(of_nat(m)),
		#minus(m) -> #ok(negate(of_nat(m)))
	] in
	let show(the Int a) = a [
		#neg(p) -> #minus(positive.to_nat(p)),
		#zero -> #plus(0),
		#pos(p) -> #plus(positive.to_nat(p))
	] in
	{.of_nat = of_nat, .negate = negate, .add = add, .sub = sub, .mul = mul, .read = read, .show = show}
in

; The rationals, abstract so they're always in lowest terms
let rational =
	abstract Rational in
	; Only for num and den with no common factor
	let lowest(the Int num, the Positive den) = the Rational {.num = num, .den = den} in
	; a / b, for b dividing a, by subtracting b until it's all gone, which
	; takes no more steps than a
	let divide(the Positive a, the Positive b) =
		the Positive (
			recur divide(&steps <- positive.to_nat(a), rest = a, quotient = the Positive &#one) do
			steps [
				#zero -> quotient,
				#succ(steps) -> positive.difference(rest, b) [
					#pos(rest) -> divide(steps, rest, &#succ(quotient)),
					_ -> quotient
				]
			]
		)
	in
	; num / den, in lowest terms
	let make(the Int num, the Positive den) =
		num [
			#zero -> lowest(#zero, &#one),
			#pos(n) -> let g = positive.gcd(n, den) in lowest(#pos(divide(n, g)), divide(den, g)),
			#neg(n) -> let g = positive.gcd(n, den) in lowest(#neg(divide(n, g)), divide(den, g))
		]
	in
	let of_int(the Int n) = lowest(n, &#one) in
	let num(the Rational a) = a.num in
	let den(the Rational a) = a.den in
	let negate(the Rational a) = lowest(int.negate(a.num), a.den) in
	let add(the Rational a, the Rational b) =
		make(int.add(int.mul(a.num, #pos(b.den)), int.mul(b.num, #pos(a.den))), positive.mul(a.den, b.den))
	in
	let sub(a, b) = add(a, negate(b)) in
	let mul(the Rational a, the Rational b) = make(int.mul(a.num, b.num), positive.mul(a.den, b.den)) in
	; 1 / a, unless a is zero
	let inverse(the Rational a) =
		a.num [
			#zero -> #zero_division,
			#pos(n) -> #ok(lowest(#pos(a.den), n)),
			#neg(n) -> #ok(lowest(#neg(a.den), n))
		]
	in
	; a / b, unless b is zero
	let div(a, b) =
		inverse(b) [
			#ok(c) -> #ok(mul(a, c)),
			#zero_division -> #zero_division
		]
	in
	let compare(a, b) =
		num(sub(a, b)) [
			#neg(_) -> #less,
			#zero -> #equal,
			#pos(_) -> #greater
		]
	in
	{
		.make = make, .of_int = of_int, .num = num, .den = den, .negate = negate,
		.add = add, .sub = sub, .mul = mul, .inverse = inverse, .div = div, .compare = compare
	}
in

; Text, as UTF-8 bytes
let utf8 =
	abstract Text in
	; Whether bytes are UTF-8: each character in one to four of them, the first
	; saying how many, and the rest each starting with #1, #0. The character
	; must be in as few as it can be, and at most U+10FFFF, but not a surrogate,
	; from U+D800 to U+DFFF.
	let valid(the Bytes bytes) =
		recur valid(&l <- bytes) do
		l [
			#nil -> #true,
			#cons({#0, ..}, rest) -> valid(rest),
			#cons({#1, #1, #0, #0, #0, #0, #0, _}, _) -> #false,
			#cons({#1, #1, #0, ..}, &#cons({#1, #0, ..}, rest)) -> valid(rest),
			#cons({#1, #1, #1, #0, #0, #0, #0, #0}, &#cons({#1, #0, #0, ..}, _)) -> #false,
			#cons({#1, #1, #1, #0, #1, #1, #0, #1}, &#cons({#1, #0, #1, ..}, _)) -> #false,
			#cons({#1, #1, #1, #0, ..}, &#cons({#1, #0, ..}, &#cons({#1, #0, ..}, rest))) -> valid(rest),
			#cons({#1, #1, #1, #1, #0, #0, #0, #0}, &#cons({#1, #0, #0, #0, ..}, _)) -> #false,
			#cons({#1, #1, #1, #1, #0, #1, #0, #0}, &#cons({#1, #0, #0, #1, ..} or {#1, #0, #1, ..}, _)) -> #false,
			#cons(
				{#1, #1, #1, #1, #0, #0, ..} or {#1, #1, #1, #1, #0, #1, #0, #0},
				&#cons({#1, #0, ..}, &#cons({#1, #0, ..}, &#cons({#1, #0, ..}, rest)))
			) -> valid(rest),
			_ -> #false
		]
	in
	let of_bytes(the Bytes b) =
		valid(b) [
			#true -> #ok(the Text b),
			#false -> #not_utf8
		]
	in
	let bytes(the Text t) = t in
	let append(the Text a, the Text b) =
		the Text (
			recur append(&l <- a) do
			l [
				#nil -> b,
				#cons(x, rest) -> &#cons(x, append(rest))
			]
		)
	in
	; Strings that are UTF-8, as themselves
	let read(s) = s [#string(b) -> of_bytes(b)] in
	let show(the Text t) = #string(t) in
	{.of_bytes = of_bytes, .bytes = bytes, .append = append, .read = read, .show = show}
in

; Builders, for `with`: an optional value, and a value or the error
; that stopped it
let option = {
	.bind(x, k) = x [#some(a) -> k(a), #none -> #none],
	.pure(a) = #some(a)
} in
let result = {
	.bind(x, k) = x [#ok(a) -> k(a), #error(e) -> #error(e)],
	.pure(a) = #ok(a)
} in

; Documents, as themselves: lists of blocks, of inline text
let doc = {.show(d) = #doc(d)} in

{
	.nat = nat, .byte = byte, .bytes = bytes, .utf8 = utf8, .positive = positive, .int = int, .rational = rational,
	.option = option, .result = result, .doc = doc
}
|}

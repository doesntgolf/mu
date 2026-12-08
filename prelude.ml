(* The prelude: a Mu record, whose fields are in scope in every program *)
let source = {|
; The naturals, from zero, the positive naturals, from one, and the integers
type Nat = rec 'n. [#succ 'n, #zero] in
type Positive = rec 'p. [#succ 'p, #one] in
type Int = [#neg Positive, #zero, #pos Positive] in
; Bytes, as their bits, most significant first
type Bit = [#0, #1] in
type Byte = (Bit, Bit, Bit, Bit, Bit, Bit, Bit, Bit) in
type Bytes = rec 'l. [#cons (Byte, 'l), #nil] in

let nat =
	let add (the Nat a) (the Nat b) =
		the Nat (
			recur add(&a <- a, b = b) do
			a [
				#zero -> b,
				#succ a -> add a (&#succ b)
			]
		)
	in
	let mul (the Nat a) (the Nat b) =
		the Nat (
			recur mul(&a <- a, acc = the Nat &#zero) do
			a [
				#zero -> acc,
				#succ a ->
					let acc = add acc b in
					mul a acc
			]
		)
	in
	let compare (the Nat a) (the Nat b) =
		recur compare(&a <- a, b = b) do
		a [
			#zero -> b [
				&#zero -> #equal,
				&#succ _ -> #less
			],
			#succ a -> b [
				&#zero -> #greater,
				&#succ b -> compare a b
			]
		]
	in
	; So nat is a notation, the naturals' own: numerals as themselves
	let read n = n [
		#plus m -> #ok (the Nat m),
		#minus _ -> #negative
	] in
	let show (the Nat m) = #plus m in
	{add, mul, compare, read, show}
in

; Strings of bytes, as themselves
let bytes = {
	read s = s [#string b -> #ok (the Bytes b)],
	show (the Bytes b) = #string b
} in

let byte =
	; n / 2, and what's left, as a bit
	let halve (the Nat n) =
		recur halve(&n <- n, half = the Nat 0, odd = the Bit #0) do
		n [
			#zero -> (half, odd),
			#succ n -> odd [
				#0 -> halve n half #1,
				#1 -> halve n (&#succ half) #0
			]
		]
	in
	; The byte n, if it's less than 256
	let of_nat (the Nat n) =
		nat.compare n 256 [
			#less ->
				let (n, h) = halve n in
				let (n, g) = halve n in
				let (n, f) = halve n in
				let (n, e) = halve n in
				let (n, d) = halve n in
				let (n, c) = halve n in
				let (n, b) = halve n in
				let (_, a) = halve n in
				#ok (the Byte (a, b, c, d, e, f, g, h)),
			_ -> #too_large
		]
	in
	let to_nat (the Byte (a, b, c, d, e, f, g, h)) =
		let bit n x =
			let n = nat.add n n in
			x [#0 -> n, #1 -> &#succ n]
		in
		bit (bit (bit (bit (bit (bit (bit (bit 0 a) b) c) d) e) f) g) h
	in
	; Numerals from 0 to 255, and ASCII characters, as themselves
	let read n = n [
		#plus n -> of_nat n,
		#minus _ -> #negative,
		#char c -> of_nat c [
			#ok ((#0, _, _, _, _, _, _, _) as b) -> #ok b,
			_ -> #not_ascii
		]
	] in
	; As a character if it's printable, or a space, tab, or newline, or else
	; as a numeral
	let show (the Byte b) =
		let n = to_nat b in
		b [
			(#0, #0, #0, _, _, _, _, _) -> n [
				9 or 10 or 13 -> #char n,
				_ -> #plus n
			],
			(#0, #1, #1, #1, #1, #1, #1, #1) or (#1, _, _, _, _, _, _, _) -> #plus n,
			_ -> #char n
		]
	in
	{of_nat, to_nat, read, show}
in

let positive =
	; The positive n + 1, for a natural n
	let of_succ (the Nat n) =
		the Positive (
			recur of_succ(&n <- n, acc = the Positive &#one) do
			n [
				#zero -> acc,
				#succ n -> of_succ n (&#succ acc)
			]
		)
	in
	let to_nat (the Positive p) =
		the Nat (
			recur to_nat(&p <- p, acc = 1) do
			p [
				#one -> acc,
				#succ p -> to_nat p (&#succ acc)
			]
		)
	in
	let add (the Positive a) (the Positive b) =
		the Positive (
			recur add(&a <- a, b = b) do
			a [
				#one -> &#succ b,
				#succ a -> add a (&#succ b)
			]
		)
	in
	let mul (the Positive a) (the Positive b) =
		the Positive (
			recur mul(&a <- a, acc = b) do
			a [
				#one -> acc,
				#succ a -> mul a (add acc b)
			]
		)
	in
	let compare (the Positive a) (the Positive b) =
		recur compare(&a <- a, b = b) do
		a [
			#one -> b [
				&#one -> #equal,
				&#succ _ -> #less
			],
			#succ a -> b [
				&#one -> #greater,
				&#succ b -> compare a b
			]
		]
	in
	; a - b
	let difference (the Positive a) (the Positive b) =
		the Int (
			recur difference(&a <- a, b = b) do
			a [
				#one -> b [
					&#one -> #zero,
					&#succ b -> #neg b
				],
				#succ a -> b [
					&#one -> #pos a,
					&#succ b -> difference a b
				]
			]
		)
	in
	; The greatest common divisor, by subtracting the lesser from the greater
	; until they're equal, which takes fewer steps than their sum
	let gcd (the Positive a) (the Positive b) =
		the Positive (
			recur gcd(&steps <- nat.add (to_nat a) (to_nat b), a = a, b = b) do
			steps [
				#zero -> a,
				#succ steps -> difference a b [
					#zero -> a,
					#pos d -> gcd steps d b,
					#neg d -> gcd steps a d
				]
			]
		)
	in
	let read n = n [
		#plus (&#succ m) -> #ok (of_succ m),
		#plus (&#zero) -> #not_positive,
		#minus _ -> #negative
	] in
	let show (the Positive p) = #plus (to_nat p) in
	{
		of_succ, to_nat, add, mul, compare,
		difference, gcd, read, show
	}
in

let int =
	let of_nat (the Nat n) =
		the Int (n [
			&#zero -> #zero,
			&#succ m -> #pos (positive.of_succ m)
		])
	in
	let negate (the Int a) =
		the Int (a [
			#neg p -> #pos p,
			#zero -> #zero,
			#pos p -> #neg p
		])
	in
	let add (the Int a) (the Int b) =
		the Int (a [
			#zero -> b,
			#pos x -> b [
				#zero -> a,
				#pos y -> #pos (positive.add x y),
				#neg y -> positive.difference x y
			],
			#neg x -> b [
				#zero -> a,
				#pos y -> positive.difference y x,
				#neg y -> #neg (positive.add x y)
			]
		])
	in
	let sub (the Int a) (the Int b) = add a (negate b) in
	let mul (the Int a) (the Int b) =
		the Int (a [
			#zero -> #zero,
			#pos x -> b [
				#zero -> #zero,
				#pos y -> #pos (positive.mul x y),
				#neg y -> #neg (positive.mul x y)
			],
			#neg x -> b [
				#zero -> #zero,
				#pos y -> #neg (positive.mul x y),
				#neg y -> #pos (positive.mul x y)
			]
		])
	in
	; -0 is zero
	let read n = n [
		#plus m -> #ok (of_nat m),
		#minus m -> #ok (negate (of_nat m))
	] in
	let show (the Int a) = a [
		#neg p -> #minus (positive.to_nat p),
		#zero -> #plus 0,
		#pos p -> #plus (positive.to_nat p)
	] in
	{of_nat, negate, add, sub, mul, read, show}
in

; The rationals, abstract so they're always in lowest terms
let rational =
	abstract Rational in
	; Only for num and den with no common factor
	let lowest (the Int num) (the Positive den) = the Rational {num, den} in
	; a / b, for b dividing a, by subtracting b until it's all gone, which
	; takes no more steps than a
	let divide (the Positive a) (the Positive b) =
		the Positive (
			recur divide(&steps <- positive.to_nat a, rest = a, quotient = the Positive &#one) do
			steps [
				#zero -> quotient,
				#succ steps -> positive.difference rest b [
					#pos rest -> divide steps rest (&#succ quotient),
					_ -> quotient
				]
			]
		)
	in
	; num / den, in lowest terms
	let make (the Int num) (the Positive den) =
		num [
			#zero -> lowest #zero (&#one),
			#pos n -> let g = positive.gcd n den in lowest (#pos (divide n g)) (divide den g),
			#neg n -> let g = positive.gcd n den in lowest (#neg (divide n g)) (divide den g)
		]
	in
	let of_int (the Int n) = lowest n (&#one) in
	let num (the Rational a) = a.num in
	let den (the Rational a) = a.den in
	let negate (the Rational a) = lowest (int.negate a.num) a.den in
	let add (the Rational a) (the Rational b) =
		make (int.add (int.mul a.num (#pos b.den)) (int.mul b.num (#pos a.den))) (positive.mul a.den b.den)
	in
	let sub a b = add a (negate b) in
	let mul (the Rational a) (the Rational b) = make (int.mul a.num b.num) (positive.mul a.den b.den) in
	; 1 / a, unless a is zero
	let inverse (the Rational a) =
		a.num [
			#zero -> #zero_division,
			#pos n -> #ok (lowest (#pos a.den) n),
			#neg n -> #ok (lowest (#neg a.den) n)
		]
	in
	; a / b, unless b is zero
	let div a b =
		inverse b [
			#ok c -> #ok (mul a c),
			#zero_division -> #zero_division
		]
	in
	let compare a b =
		num (sub a b) [
			#neg _ -> #less,
			#zero -> #equal,
			#pos _ -> #greater
		]
	in
	{
		make, of_int, num, den, negate,
		add, sub, mul, inverse, div, compare
	}
in

; Text, as UTF-8 bytes
let utf8 =
	abstract Text in
	; Whether bytes are UTF-8: each character in one to four of them, the first
	; saying how many, and the rest each starting with #1, #0. The character
	; must be in as few as it can be, and at most U+10FFFF, but not a surrogate,
	; from U+D800 to U+DFFF.
	let valid (the Bytes bytes) =
		recur valid(&l <- bytes) do
		l [
			#nil -> #true,
			#cons ((#0, _, _, _, _, _, _, _), rest) -> valid rest,
			#cons ((#1, #1, #0, #0, #0, #0, #0, _), _) -> #false,
			#cons ((#1, #1, #0, _, _, _, _, _), &#cons ((#1, #0, _, _, _, _, _, _), rest)) -> valid rest,
			#cons ((#1, #1, #1, #0, #0, #0, #0, #0), &#cons ((#1, #0, #0, _, _, _, _, _), _)) -> #false,
			#cons ((#1, #1, #1, #0, #1, #1, #0, #1), &#cons ((#1, #0, #1, _, _, _, _, _), _)) -> #false,
			#cons ((#1, #1, #1, #0, _, _, _, _), &#cons ((#1, #0, _, _, _, _, _, _), &#cons ((#1, #0, _, _, _, _, _, _), rest))) -> valid rest,
			#cons ((#1, #1, #1, #1, #0, #0, #0, #0), &#cons ((#1, #0, #0, #0, _, _, _, _), _)) -> #false,
			#cons ((#1, #1, #1, #1, #0, #1, #0, #0), &#cons ((#1, #0, #0, #1, _, _, _, _) or (#1, #0, #1, _, _, _, _, _), _)) -> #false,
			#cons (
				(#1, #1, #1, #1, #0, #0, _, _) or (#1, #1, #1, #1, #0, #1, #0, #0),
				&#cons ((#1, #0, _, _, _, _, _, _), &#cons ((#1, #0, _, _, _, _, _, _), &#cons ((#1, #0, _, _, _, _, _, _), rest)))
			) -> valid rest,
			_ -> #false
		]
	in
	let of_bytes (the Bytes b) =
		valid b [
			#true -> #ok (the Text b),
			#false -> #not_utf8
		]
	in
	let bytes (the Text t) = t in
	let append (the Text a) (the Text b) =
		the Text (
			recur append(&l <- a) do
			l [
				#nil -> b,
				#cons (x, rest) -> &#cons (x, append rest)
			]
		)
	in
	; Strings that are UTF-8, as themselves
	let read s = s [#string b -> of_bytes b] in
	let show (the Text t) = #string t in
	{of_bytes, bytes, append, read, show}
in

; Red-black trees, which the maps and sets below are made of: a tree is a
; #leaf, or a #node of a color, a tree on the left, an entry, and a tree on the
; right, with the entries in order. No red node has a red child, and there are
; as many black nodes on the way down to each leaf, so the way down is never
; more than twice as long as it needs to be. Each operation is given order,
; which says where what it's after is, from an entry: #less, #equal, or
; #greater.
let tree =
	let red l x r = &#node (#red, l, x, r) in
	let black l x r = &#node (#black, l, x, r) in
	let blacken t = t [&#node (_, l, x, r) -> black l x r, &#leaf -> t] in
	; The way down to where order leads: the steps taken, from the top, each
	; with the node it went through, but for the child it went into, and the
	; node it got to, or the leaf
	let descend order tree =
		recur descend(&t as here <- tree) do
		t [
			#leaf -> (&#nil, here),
			#node (c, l, x, r) -> order x [
				#less -> let (path, found) = descend l in (&#cons (#left (c, x, r), path), found),
				#greater -> let (path, found) = descend r in (&#cons (#right (c, l, x), path), found),
				#equal -> (&#nil, here)
			]
		]
	in
	; The way down to the least entry, and its node
	let leftmost tree =
		recur leftmost(&t as here <- tree) do
		t [
			#leaf -> (&#nil, here),
			#node (c, l, x, r) -> l [
				&#leaf -> (&#nil, here),
				_ -> let (path, found) = leftmost l in (&#cons (#left (c, x, r), path), found)
			]
		]
	in
	; The tree built back up from the bottom of a path, by step, which puts
	; what's below a step back into it
	let rise step path bottom =
		recur rise(&p <- path) do
		p [
			#nil -> bottom,
			#cons (s, rest) -> step s (rise rest)
		]
	in
	let put s child = s [
		#left (c, x, r) -> &#node (c, child, x, r),
		#right (c, l, x) -> &#node (c, l, x, child)
	] in
	; A black node with a red child with a red child, made into a red node with
	; two black children, after Okasaki
	let balance color l x r =
		(color, l, x, r) [
			(#black, &#node (#red, &#node (#red, a, x, b), y, c), z, d)
			or (#black, &#node (#red, a, x, &#node (#red, b, y, c)), z, d)
			or (#black, a, x, &#node (#red, &#node (#red, b, y, c), z, d))
			or (#black, a, x, &#node (#red, b, y, &#node (#red, c, z, d))) ->
				red (black a x b) y (black c z d),
			_ -> &#node (color, l, x, r)
		]
	in
	let insert order x tree =
		let (path, found) = descend order tree in
		let bottom = found [
			&#leaf -> red found x found,
			&#node (c, l, _, r) -> &#node (c, l, x, r)
		] in
		blacken (rise (fun s child -> s [
			#left (c, y, r) -> balance c child y r,
			#right (c, l, y) -> balance c l y child
		]) path bottom)
	in
	; After a removal, a node with color, a on the left, x, and s on the right,
	; where a has one black node fewer on the way down than s: the node made
	; up again, and whether it's still a black node short
	let short_left color a x s =
		; s is black, so it isn't a leaf
		let black_sibling color a x s = s [
			&#node (#black, b, y, &#node (#red, c, z, d))
			or &#node (#black, &#node (#red, b, y, c), z, d) ->
				(&#node (color, black a x b, y, black c z d), #false),
			&#node (#black, b, y, c) ->
				(black a x (red b y c), color [#red -> #false, #black -> #true]),
			_ -> (&#node (color, a, x, s), #true)
		] in
		s [
			&#node (#red, b, y, c) ->
				let (a, _) = black_sibling #red a x b in
				(black a y c, #false),
			_ -> black_sibling color a x s
		]
	in
	; The same, with the short tree d on the right
	let short_right color s x d =
		let black_sibling color s z d = s [
			&#node (#black, &#node (#red, a, x, b), y, c)
			or &#node (#black, a, x, &#node (#red, b, y, c)) ->
				(&#node (color, black a x b, y, black c z d), #false),
			&#node (#black, a, y, b) ->
				(black (red a y b) z d, color [#red -> #false, #black -> #true]),
			_ -> (&#node (color, s, z, d), #true)
		] in
		s [
			&#node (#red, a, y, b) ->
				let (b, _) = black_sibling #red b x d in
				(black a y b, #false),
			_ -> black_sibling color s x d
		]
	in
	let shorten s (child, short) = short [
		#false -> (put s child, #false),
		#true -> s [
			#left (c, y, r) -> short_left c child y r,
			#right (c, l, y) -> short_right c l y child
		]
	] in
	; A node of color with at most one child, taken out for it, and whether
	; that's a black node short
	let unlink color child = (color, child) [
		(#red, _) -> (child, #false),
		(#black, &#node (_, a, x, b)) -> (black a x b, #false),
		(#black, &#leaf) -> (child, #true)
	] in
	; A node with two children is replaced by the least entry on its right,
	; which has at most one
	let remove order tree =
		let (path, found) = descend order tree in
		found [
			&#leaf -> tree,
			&#node (c, l, _, r) ->
				let bottom = (l, r) [
					(&#leaf, _) -> unlink c r,
					(_, &#leaf) -> unlink c l,
					_ ->
						let (lower, least) = leftmost r in
						; r isn't a leaf, so neither is its least node
						least [
							&#node (lc, _, y, lr) ->
								shorten (#right (c, l, y)) (rise shorten lower (unlink lc lr)),
							&#leaf -> (found, #false)
						]
				] in
				let (t, _) = rise shorten path bottom in
				blacken t
		]
	in
	let find order tree =
		recur find(&t <- tree) do
		t [
			#leaf -> #none,
			#node (_, l, x, r) -> order x [
				#less -> find l,
				#greater -> find r,
				#equal -> #ok x
			]
		]
	in
	; f applied to each entry and what it gave for the one before, from the
	; least, starting with init
	let fold f tree init =
		recur fold(&t <- tree, acc = init) do
		t [
			#leaf -> acc,
			#node (_, l, x, r) -> fold r (f x (fold l acc))
		]
	in
	; The entries in a list, from the least
	let entries tree =
		recur entries(&t <- tree, rest = &#nil) do
		t [
			#leaf -> rest,
			#node (_, l, x, r) -> entries l (&#cons (x, entries r rest))
		]
	in
	let size tree = fold (fun _ n -> &#succ n) tree (0 using nat) in
	{empty = &#leaf, insert, remove, find, fold, entries, size}
in

; Maps from keys to values, ordered by the compare of what they're given, like
; nat, which says whether one key is #less than, #equal to, or #greater than
; another. Each map makes a new type of maps, so maps ordered by one compare
; can't be mixed up with another's.
let map {compare, ..} =
	abstract Map in
	let at k (k2, _) = compare k k2 in
	let find k (the Map m) = tree.find (at k) m [#ok (_, v) -> #ok v, #none -> #none] in
	{
		empty = the Map tree.empty,
		add k v (the Map m) = the Map (tree.insert (at k) (k, v) m),
		remove k (the Map m) = the Map (tree.remove (at k) m),
		find,
		mem k m = find k m [#ok _ -> #true, #none -> #false],
		fold f (the Map m) init = tree.fold (fun (k, v) acc -> f k v acc) m init,
		entries (the Map m) = tree.entries m,
		size (the Map m) = tree.size m
	}
in

; Sets, ordered by the compare of what they're given, as with maps
let set {compare, ..} =
	abstract Set in
	let empty = the Set tree.empty in
	let add x (the Set s) = the Set (tree.insert (compare x) x s) in
	let remove x (the Set s) = the Set (tree.remove (compare x) s) in
	let mem x (the Set s) = tree.find (compare x) s [#ok _ -> #true, #none -> #false] in
	let fold f (the Set s) init = tree.fold f s init in
	{
		empty, add, remove, mem, fold,
		union a b = fold add b a,
		inter a b = fold (fun x c -> mem x b [#true -> add x c, #false -> c]) a empty,
		diff a b = fold remove b a,
		elements (the Set s) = tree.entries s,
		size (the Set s) = tree.size s
	}
in

; A builder, for `with`: a value, #ok a, or whatever else stopped it, like
; #none or #error e, which is passed on as it is
let result = {
	bind x k = x [#ok a -> k a, other -> other],
	pure a = #ok a
} in

; Documents, as themselves: lists of blocks, of inline text
let doc = {show d = #doc d} in

{
	nat, byte, bytes, utf8, positive, int, rational,
	map, set, result, doc
}
|}

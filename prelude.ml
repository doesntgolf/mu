(* The prelude: a Mu record, whose fields are in scope in every program *)
let source = {|
let nat =
	let add(a, b) =
		recur (a <- a, b = b) do
		a [
			#zero -> b,
			#succ(a) -> continue(a, &#succ(b))
		]
	in
	let mul(a, b) =
		recur (a <- a, acc = 0) do
		a [
			#zero -> acc,
			#succ(a) ->
				let acc = add(acc, b) in
				continue(a, acc)
		]
	in
	; So nat is a notation, the naturals' own: numerals as themselves
	let read(n) = n [
		#plus(m) -> #ok(m),
		#minus(_) -> #negative
	] in
	let show(m) = #plus(m) in
	{.add = add, .mul = mul, .read = read, .show = show}
in

{.nat = nat}
|}

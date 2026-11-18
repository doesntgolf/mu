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
	{.add = add, .mul = mul}
in

{.nat = nat}
|}

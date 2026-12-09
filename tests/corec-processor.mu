; A stream processor reads some of its input, finitely many at a time, then
; writes one, forever: the sum of each two
let pairs =
	corecur pairs() do
	&#get (fun a -> &#get (fun b -> &#put (nat.add a b, pairs)))
in
let run sp input =
	corecur run(sp = sp, input = input) do
	sp [
		~p ->
			recur step(&q <- p, input = input) do
			q [
				#put (b, rest) -> {head = b, tail = run rest input},
				#get k -> input [~{head, tail} -> step (k head) tail]
			]
	]
in
let from = corecur from(n = 0 using nat) do {head = n, tail = from (&#succ n)} in
run pairs from

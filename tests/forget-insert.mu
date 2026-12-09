; A subterm left as it is in what the recursion makes is forgotten, so it has
; the same type as the new nodes around it
let ins compare k t =
	recur ins(&t <- t) do
	t [
		#leaf -> &#node (&#leaf, k, &#leaf),
		#node (l, k2, r) -> compare k k2 [
			#less -> &#node (ins l, k2, forget r),
			#greater -> &#node (forget l, k2, ins r),
			#equal -> &#node (forget l, k, forget r)
		]
	]
in
ins nat.compare 2 (ins nat.compare 3 (ins nat.compare 1 (&#leaf)))

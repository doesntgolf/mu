; Okasaki's insertion, which keeps the subtrees it doesn't go into
let red l x r = &#node (#red, l, x, r) in
let black l x r = &#node (#black, l, x, r) in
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
let insert compare x tree =
	let t = recur ins(&t <- tree) do
		t [
			#leaf -> red (&#leaf) x (&#leaf),
			#node (c, l, y, r) -> compare x y [
				#less -> balance c (ins l) y (forget r),
				#greater -> balance c (forget l) y (ins r),
				#equal -> &#node (c, forget l, x, forget r)
			]
		]
	in
	t [&#node (_, l, y, r) -> black l y r, &#leaf -> t]
in
let add x t = insert nat.compare x t in
add 5 (add 4 (add 3 (add 2 (add 1 (&#leaf)))))

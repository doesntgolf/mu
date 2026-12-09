let l = &#cons (3 using nat, &#cons (1, &#cons (4, &#cons (1, &#cons (5, &#cons (9, &#cons (2, &#cons (6, &#nil)))))))) in
(
	list.reverse l, list.length l, list.take 3 l, list.drop 6 l,
	list.filter (fun x -> nat.compare x 3 [#greater -> #true, _ -> #false]) l,
	list.find (fun x -> nat.equal x 4) l, list.any (fun x -> nat.equal x 7) l,
	list.all (fun x -> nat.compare x 10 [#less -> #true, _ -> #false]) l,
	list.map (fun x -> nat.add x 1) l, list.fold nat.add l 0,
	list.zip l (list.drop 1 l), list.head l, list.tail (&#nil),
	list.concat (&#cons (list.take 2 l, &#cons (list.take 1 l, &#nil)))
)

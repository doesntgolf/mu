; Sorting keeps items that are equal in the order they were
(
	list.sort (fun (a, _) (b, _) -> nat.compare a b)
		(&#cons ((2 using nat, #a), &#cons ((1, #b), &#cons ((2, #c), &#cons ((1, #d), &#cons ((0, #e), &#nil)))))),
	list.sort nat.compare (&#nil),
	list.sort nat.compare (&#cons (1 using nat, &#nil))
)

(
	list.equal nat.equal (&#cons (1 using nat, &#nil)) (&#cons (1, &#nil)),
	list.compare nat.compare (&#cons (1 using nat, &#nil)) (&#cons (1, &#cons (0, &#nil))),
	list.compare nat.compare (&#cons (2 using nat, &#nil)) (&#cons (1, &#cons (0, &#nil)))
)

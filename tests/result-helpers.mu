(
	result.map (fun x -> nat.add x 1) (#ok (1 using nat)), result.map (fun x -> x) #none,
	result.default (0 using nat) #none,
	result.or_else (fun _ -> #ok #fallback) #nope,
	result.all (&#cons (#ok #a, &#cons (#ok #b, &#nil))),
	result.all (&#cons (#ok #a, &#cons (#bad, &#cons (#worse, &#nil))))
)

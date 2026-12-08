; Clauses together can match every #ok, given its payload's closed
fun (the [#ok [#a, #b], ..'r] x) -> x [#ok #a -> #ok (), #ok #b -> #ok (), other -> other]

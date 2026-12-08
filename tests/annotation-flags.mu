; -x is absent, and x? and x?'p are flags, present or absent
(the {a?, ..'r} -> {a : [#x], ..'r} (fun r -> {a = #x, ..r}),
 the {-a, ..'r} -> {a : [#x], ..'r} (fun r -> {a = #x, ..r}),
 the [-#ok, ..'r] -> [-#ok, ..'r] (fun x -> x),
 the [#ok?'p, #err 'e] -> ([#ok?'p, #err 'e], 'e) (fun x -> (x, x [#err e -> e])))

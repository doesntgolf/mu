; What gets past #ok _ can be matched again without #ok
fun x -> x [#ok _ -> #zero, other -> other [#err e -> e]]

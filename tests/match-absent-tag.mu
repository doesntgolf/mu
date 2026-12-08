; An absent tag needn't be matched
fun (the [-#ok, #err 'e] x) -> x [#err e -> e]

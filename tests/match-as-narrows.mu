; e can only be #err, so the result's #ok is the first clause's
let map f x = x [#ok a -> #ok (f a), #err _ as e -> e] in
(map, map (fun a -> (a, a)) (#err #x))

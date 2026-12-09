; What's known of a recur's input is known in its body, so its items can be
; functions with existential types, applied there
let rect () = abstract T in {state = the T (2 using nat), area (the T d) = nat.mul d d} in
let pair () = abstract T in {state = the T (2 using nat, 3 using nat), area (the T (w, h)) = nat.mul w h} in
recur go(&l <- &#cons (rect, &#cons (pair, &#nil))) do
l [#nil -> &#nil, #cons (make, t) -> (let s = make () in &#cons (s.area s.state, go t))]

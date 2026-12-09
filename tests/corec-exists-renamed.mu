; codata whose layers make types is the same type up to renaming them
let rects = corecur go() do {head = abstract T in {state = the T (2 using nat), area (the T d) = nat.mul d d}, tail = go} in
let pairs = corecur go() do {head = abstract T in {state = the T (2 using nat, 3 using nat), area (the T (w, h)) = nat.mul w h}, tail = go} in
let s = #c [#c -> rects, #d -> pairs] in
let both = &#cons (rects, &#cons (pairs, &#nil)) in
s [~{head, ..} -> head.area head.state]

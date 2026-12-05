; A function of several parameters takes them one at a time, so it can be
; given some of them, and the rest later
let pair a b = (a, b) in
let with_a = pair #a in
(with_a #b, with_a #c, (fun x y z -> (z, y, x)) #1 #2 #3)

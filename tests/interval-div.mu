; Division needs the numbers' inverse, so it's given rational
let iv = interval rational in
let r n d = rational.make n d in
let parts x = (rational.num x using int, rational.den x using positive) in
let shown i = (parts i.lower, parts i.upper) in
let a = iv.make (r 1 2) (r 3 1) in
(
	iv.div rational a (iv.make (r 2 1) (r 4 1)) [#ok i -> #ok (shown i), other -> other],
	iv.div rational a (iv.make (r (-1) 1) (r 1 1)) [#ok i -> #ok (shown i), other -> other]
)

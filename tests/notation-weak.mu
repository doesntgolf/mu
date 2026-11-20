; A numeral's type isn't generalized, so how it's used anywhere, even
; through a function, decides its notation
let x = 5 in
let f(y) = y [0 -> #zero, _ -> #other] in
{x, nat.add(x, x), f(int.negate(1 using int))}

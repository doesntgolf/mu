; Numerals are patterns too, whose notation, like any numeral's, is inferred
; from what else they're used with
let f(x) = x [0 -> #zero, 1 -> #one, _ -> #more] in {f(0 using nat), f(1), f(5)}

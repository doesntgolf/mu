; Each use of a let-bound name has its own notations, like its own type
; variables, so unifying one with a numeral doesn't change the others
let either(a, b) = #l [#l -> a, #r -> b] in
let z = the (rec 'n. [#succ('n), #zero]) &#zero in
{z, either(z, 1), z}

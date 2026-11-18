; A notation must read numerals and show values of one type, and the
; naturals' own can't read negative numerals
let bit = {.read(n) = #ok(#on), .show(b) = #plus(1)} in
let half = {.read(n) = #ok(n)} in
{1 using bit.read, 2 using half, 3 using nothing, -4, 5 [-0 -> #zero, _ -> #other]}

; A notation must read numerals and show values of one type
let bit = {.read(n) = #ok(#on), .show(b) = #plus(1 using nat)} in
let half = {.read(n) = #ok(n)} in
{1 using bit.read, 2 using half, 3 using nothing}

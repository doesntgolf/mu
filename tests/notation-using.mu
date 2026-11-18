; A numeral can be read by a notation a variable holds, or a field within
; it, whose type is the numeral's
let bit = {
	.read(n) = n [#plus(0) -> #ok(#off), #plus(_) -> #ok(#on), #minus(_) -> #negative],
	.show(b) = b [#off -> #plus(0), #on -> #plus(1)]
} in
let notations = {.bit = bit} in
{1 using bit, 0 using notations.bit, -0}

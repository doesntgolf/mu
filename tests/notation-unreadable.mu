; A numeral that its notation reads as something other than #ok is an
; error, which says what it read it as
let digit = {
	.read(n) = n [
		#plus(m) -> m [0 -> #ok(#d0), 1 -> #ok(#d1), 2 -> #ok(#d2), _ -> #too_big({.max = 2 using nat})],
		#minus(_) -> #negative
	],
	.show(d) = d [#d0 -> #plus(0), #d1 -> #plus(1), #d2 -> #plus(2)]
} in
{1 using digit, 7 using digit, -1 using digit}

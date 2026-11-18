; Patterns with numerals in a notation are checked for exhaustiveness once
; they're read, wherever patterns are
let bit = {
	.read(n) = n [#plus(0) -> #ok(#off), #plus(_) -> #ok(#on), #minus(_) -> #negative],
	.show(b) = b [#off -> #plus(0), #on -> #plus(1)]
} in
let on(b) = b [1 using bit -> #yes] in
let param(1 using bit) = #yes in
let 0 using bit = #on in
#done

; A notation can be found by running code before the program does, and the
; numerals in what it runs are read first. A let within a function is known
; if everything it uses is.
let bit = {
	.read(n) = n [#plus(0) -> #ok(#off), #plus(_) -> #ok(#on), #minus(_) -> #negative],
	.show(b) = b [#off -> #plus(0), #on -> #plus(1)]
} in
let constant(value) = {.read(n) = #ok(value), .show(x) = #plus(0)} in
let off = constant(0 using bit) in
let f(x) = let k = off in {x, 1 using k, 1 using bit} in
f(#a)

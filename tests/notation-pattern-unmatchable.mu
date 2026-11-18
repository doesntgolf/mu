; A numeral pattern can't be read as a function, which can't be matched,
; or as something its notation doesn't read as #ok
let fn = {.read(n) = #ok(fun() -> n), .show(f) = f()} in
let bit = {
	.read(n) = n [#plus(0) -> #ok(#off), #plus(_) -> #ok(#on), #minus(_) -> #negative],
	.show(b) = b [#off -> #plus(0), #on -> #plus(1)]
} in
let f(x) = x [1 using fn -> #one, _ -> #other] in
let g(b) = b [-1 using bit -> #what, _ -> #other] in
#done

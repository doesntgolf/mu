; A notation must be known before the program runs: not a parameter, or
; anything that uses one or a dependency. A let of what's known is known.
let bit = {
	.read(n) = n [#plus(0) -> #ok(#off), #plus(_) -> #ok(#on), #minus(_) -> #negative],
	.show(b) = b [#off -> #plus(0), #on -> #plus(1)]
} in
let known(n) = let k = bit in 1 using k in
let param(n) = 1 using n in
let derived(n) = let k = {.bit = n} in 1 using k.bit in
let deps(using d) = let k = @bit in 1 using k in
let matched(n) = n [k -> 1 using k] in
known

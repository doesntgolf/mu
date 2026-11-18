; What a pattern's notation reads isn't known before running, so its
; numerals cover nothing, and a match on them needs a catch-all
let bit = {
	.read(n) = n [#plus(0) -> #ok(#off), #plus(_) -> #ok(#on), #minus(_) -> #negative],
	.show(b) = b [#off -> #plus(0), #on -> #plus(1)]
} in
let flip(b) = b [0 using bit -> #on, 1 using bit -> #off] in
let flip_or(b) = b [0 using bit -> #on, _ -> #off] in
flip_or

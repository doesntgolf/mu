; The rest of a bind sees the enclosing function's dependencies
let f(x, using d) = with option do let a <- x in pure {a, @k} in
f(#some(#x), using {.k = #dep})

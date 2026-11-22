; The builder decides what a bind does: here, stops at #none
with option do
let a <- #some(#x) in
let b <- the [#some({}), #none] #none in
pure {a, b}

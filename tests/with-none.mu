; The builder decides what a bind does: here, stops at #none
with result do
let a <- #ok #x in
let b <- the [#ok (), #none] #none in
pure (a, b)

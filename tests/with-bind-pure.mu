; Each bind and pure instantiates the builder's type, so binds can be at different types
with option do
let a <- #some(#x) in
let b <- #some({}) in
pure {a, b}

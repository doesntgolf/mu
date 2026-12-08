; Each bind and pure instantiates the builder's type, so binds can be at different types
with result do
let a <- #ok #x in
let b <- #ok () in
pure (a, b)

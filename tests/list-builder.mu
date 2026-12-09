; A list is a builder, whose pures are each way it can go
with list do
let x <- &#cons (#a, &#cons (#b, &#nil)) in
let y <- &#cons (1 using nat, &#cons (2, &#nil)) in
pure (x, y)

; Pairs with #ok first get past (#ok a, #z), so other can be #ok of a,
; which isn't #ok (a, a)
fun x -> x [(#ok a, #z) -> #ok (a, a), (other, y) -> other]

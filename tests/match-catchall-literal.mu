; A literal isn't known while checking, so its clause isn't counted, and the
; catch-all's #ok is the scrutinee's
fun x -> x [#ok (0 using nat) -> #ok #a, other -> other]

; #ok #a doesn't match every #ok, so the catch-all's #ok is the scrutinee's
fun x -> x [#ok #a -> #ok #b, other -> other]

; Every pair with #ok first is matched before, so other isn't #ok
fun x -> x [(#ok a, _) -> #ok (a, a), (other, y) -> other]

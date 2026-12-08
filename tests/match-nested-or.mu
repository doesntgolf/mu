; A variable on each side of an or is narrowed on each
fun x -> x [(#ok v, _) -> #ok (v, v), (_, #ok v) -> #ok (v, v), (other, _) or (_, other) -> other]

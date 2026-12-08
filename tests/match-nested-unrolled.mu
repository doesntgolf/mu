fun x -> x [&#cons (#ok v, _) -> #ok (v, v), &#cons (other, _) -> other, &#nil -> #none]

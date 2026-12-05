; An accumulator can take subterms in, like a continuation: after #mark,
; skip past two #sp, then see what's left
let xs = &#cons (#mark, &#cons (#a, &#cons (#sp, &#cons (#b, &#cons (#sp, &#cons (#c, &#nil)))))) in
recur skip(&l <- xs, k = fun rest -> rest [&#cons (#c, _) -> #yes, _ -> #no]) do
  l [#nil -> #no,
     #cons (#sp, t) -> k t,
     #cons (#mark, t) -> skip t (fun t2 -> skip t2 k),
     #cons (_, t) -> skip t k]

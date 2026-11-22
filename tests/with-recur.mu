; Binds within a recursion: each element, then the rest, so the first #none stops it
let traverse(f, xs) =
  recur (l <- xs) do l [
    #nil -> with option do pure &#nil,
    #cons(x, t) -> with option do let y <- f(x) in let ys <- continue(t) in pure &#cons(y, ys)]
in
let less_two(n) = nat.add(n, 0) [&#succ(&#succ(m)) -> #some(m), _ -> #none] in
{traverse(less_two, &#cons(4, &#cons(2, &#nil))), traverse(less_two, &#cons(4, &#cons(1, &#nil)))}

; The node a recursion is at is plain data, so it can go in an accumulator
recur tails(&l as here <- &#cons (#a, &#cons (#b, &#nil)), acc = &#nil) do l [
  #nil -> &#cons (here, acc),
  #cons (_, t) -> tails t (&#cons (here, acc))]

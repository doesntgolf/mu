; `as` names the whole of what a pattern matches, as well as its parts
&#cons (#a, &#nil) [&#cons (x, _) as l -> (x, l), &#nil -> (#none, &#nil)]

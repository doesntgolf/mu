; `using` takes in what's before it, as a match does: a roll, a literal in
; parentheses, whose notation is then inferred, and an argument
let id x = x in
(&#nil using bytes, (5) using int, id (-2 using int), id (-3 using int using int))

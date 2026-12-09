; A function that looks at codata needs it all there
let head s = s [~{head, ..} -> head] in
corecur go(n = 0 using nat) do {head = n, tail = go (head (go n))}

; A layer's existentials are opened by each unfold, so each layer can be a different implementation
let s = corecur go(n = 0 using nat) do {head = abstract T in {state = the T n, show (the T m) = nat.add m m}, tail = go (&#succ n)} in
s [~{head = p, tail} -> (p.show p.state, tail [~{head = q, ..} -> q.show q.state])]

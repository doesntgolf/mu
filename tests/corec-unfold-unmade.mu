; What the corecur hasn't made yet can't be looked at, which would never end
corecur bad(n = 0 using nat) do {head = n, tail = bad n [~{tail, ..} -> tail]}

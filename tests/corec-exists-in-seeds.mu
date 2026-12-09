; An iteration's abstract types can't go on to the next in its seeds
corecur go(f = fun x -> x) do (let y = abstract T in the T #a in {head = f y, tail = go f})

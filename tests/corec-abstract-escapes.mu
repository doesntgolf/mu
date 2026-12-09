; Each iteration's abstract types are its own, so they can't be in the layer
corecur go(x = #a) do (let y = abstract T in the T x in {head = y, tail = go x})

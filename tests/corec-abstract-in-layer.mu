; Each layer's abstract types are its existentials
corecur go(x = #a) do (let y = abstract T in the T x in {head = y, tail = go x})

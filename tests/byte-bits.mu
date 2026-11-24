; A byte is its bits, most significant first, which it can be built from
; and taken apart as
let b = {#0, #1, #1, #0, #0, #0, #0, #1} in
let upper({a, b, _, d, e, f, g, h}) = {a, b, #0, d, e, f, g, h} in
{b, byte.to_nat(b), upper(\q), b [{#0, #1, #1, ..} -> #lower, _ -> #other], b.8}

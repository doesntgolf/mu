; Any expression can be shown in a notation, with `using`, though no literal
; is read in it, and the notation needn't read anything
let bit = {.show(b) = b [#off -> #plus(0), #on -> #plus(1)]} in
{#on using bit, &#cons(\h, &#cons(\i, &#nil)) using bytes}

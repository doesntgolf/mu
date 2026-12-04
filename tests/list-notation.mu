; A notation given for a list is preferred to showing it as one, and a list
; that's never met a list literal is shown as what it's made of
let built = the rec 'l. [#cons(rec 'n. [#succ('n), #zero], 'l), #nil] &#cons(1 using nat, &#nil) in
{[\h, \i], [\h, \i] using bytes, built}

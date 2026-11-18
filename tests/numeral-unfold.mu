; A numeral's value is taken apart like the rolls and tags it stands for, and
; a numeral pattern matches those too
let two = the (rec 'n. [#succ('n), #zero]) &#succ(&#succ(&#zero)) in
{3 [&#succ(n) -> n, &#zero -> 0], two [2 -> #two, _ -> #other]}

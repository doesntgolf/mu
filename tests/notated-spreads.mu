; A value's type is noted wherever it goes, so what it's unified with is
; shown in the notation too: here, the other items of a list
let bit = {show b = b [#off -> #plus 0, #on -> #plus 1]} in
the (rec 'l. [#cons ('b, 'l), #nil]) &#cons (#on using bit, &#cons (#off, &#nil))

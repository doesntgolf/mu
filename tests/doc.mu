; The prelude's doc shows a list of blocks as a document. Blocks and inlines
; are recursive, so each is rolled.
let t s = &#text s in
let one x = &#cons (x, &#nil) in
let two x y = &#cons (x, one y) in
&#cons (&#heading (1, one (t "Hello")),
&#cons (&#para (&#cons (t "Some ", &#cons (&#emph (one (t "words")), &#cons (t ", and ", two (&#code "code") (t "."))))),
&#cons (&#items (two (&#para (one (t "one"))) (&#para (one (&#strong (one (t "two")))))),
two (&#para (one (&#link ("https://example.com", one (t "a link"))))) (&#code "let x = 1 in x"))))
using doc

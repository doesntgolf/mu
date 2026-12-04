; The prelude's doc shows a list of blocks as a document. Blocks and inlines
; are recursive, so each is rolled.
let t(s) = &#text(s) in
[
	&#heading(1, [t("Hello")]),
	&#para([t("Some "), &#emph([t("words")]), t(", and "), &#code("code"), t(".")]),
	&#items([&#para([t("one")]), &#para([&#strong([t("two")])])]),
	&#para([&#link("https://example.com", [t("a link")])]),
	&#code("let x = 1 in x")
] using doc

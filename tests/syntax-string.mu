; A string is written in double quotes, with escapes for a quote, a
; backslash, a newline, a tab, a return, a backspace, and a form feed, \u and
; a code point in four hex digits, and \x and a byte in two. It's shown with
; its printable characters as themselves, and bytes that aren't UTF-8 escaped.
("hello" using bytes, "a\"b\\c\nd\te\r\b\f" using bytes, "" using bytes, "caf\u00e9" using bytes, "café" using bytes, "\xff\x00" using bytes, "\u0007\x7f" using bytes,
 "multiple
lines" using bytes)

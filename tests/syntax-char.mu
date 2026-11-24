; A character is written after a backslash: itself, its name, or u and its
; code point in hex. It's shown by name if it has one, as itself if it's
; printable, or else by its code point.
let code = {.read(c) = c [#char(n) -> #ok({n})], .show({n}) = #char(n)} in
{\a using code, \é using code, \u00e9 using code, \tab using code,
 \( using code, \\ using code, \u0007 using code, \u1F600 using code,
 (\A using code).1}

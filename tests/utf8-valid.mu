; Bytes are UTF-8 if each character is in as few as it can be, at most
; U+10FFFF, and not a surrogate
let check(b) = utf8.of_bytes(b) [#ok(_) -> #utf8, e -> e] in
{check("héllo 😀"), check("\xed\x9f\xbf"), check("\xf4\x8f\xbf\xbf"),
 check("\xc0\x80"), check("\xe0\x80\x80"), check("\xf0\x80\x80\x80"),
 check("\xed\xa0\x80"), check("\xf4\x90\x80\x80"), check("\xf8\x80\x80\x80"),
 check("\xe2\x82"), check("\x80")}

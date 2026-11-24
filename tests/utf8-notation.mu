; utf8 reads strings that are UTF-8 as text, and shows text as a string
let t = "héllo" using utf8 in
{t, utf8.bytes(t), utf8.append(t, " wörld" using utf8)}

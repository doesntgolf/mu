; A builder that's a parameter isn't generalized, so each of its fields is used at one type
let twice(x, using m) = with m do let a <- x in let b <- x in pure {a, b} in
let pair(x, y, using m) = with m do let a <- x in let b <- y in pure {a, b} in
{twice(#some(#x), using option), pair(#some(#x), #some({}), using option)}

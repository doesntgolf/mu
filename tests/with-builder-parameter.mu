; A builder that's a parameter isn't generalized, so each of its fields is used at one type
let twice m x = with m do let a <- x in let b <- x in pure (a, b) in
let pair m x y = with m do let a <- x in let b <- y in pure (a, b) in
(twice option (#some #x), pair option (#some #x) (#some ()))

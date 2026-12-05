let f () = abstract t in abstract u in (the t #a, the u #b, the t #a) in let g () = abstract t in abstract u in (the t #a, the u #b, the u #b) in #c [#c -> f, #d -> g]

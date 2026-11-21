let mk1(x) = abstract t in the t x in let mk2(x) = abstract t in the t x in let f = #c [#c -> mk1, #d -> mk2] in let same = fun(a, b) -> #c [#c -> a, #d -> b] in same(f(#a), f(#a))

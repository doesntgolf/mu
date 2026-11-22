; A bind's pattern must be exhaustive
with option do let #a <- the [#some([#a, #b]), #none] #some(#a) in pure #ok

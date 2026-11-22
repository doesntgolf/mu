; The rest of a bind may run more than once, so its abstract types can't escape it
with option do let a <- #some(#x) in abstract T in pure (the T a)

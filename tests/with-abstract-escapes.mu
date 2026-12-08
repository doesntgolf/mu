; The rest of a bind may run more than once, so its abstract types can't escape it
with result do let a <- #ok #x in abstract T in pure (the T a)

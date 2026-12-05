; A bind's pattern can take apart what it binds
with option do
let {a = a, b = #yes b} <- #some {a = #x, b = #yes #y} in
pure (b, a)

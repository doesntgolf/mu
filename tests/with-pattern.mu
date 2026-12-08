; A bind's pattern can take apart what it binds
with result do
let {a = a, b = #yes b} <- #ok {a = #x, b = #yes #y} in
pure (b, a)

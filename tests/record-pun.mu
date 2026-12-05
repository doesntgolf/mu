; A field alone is named after the variable it is, in a record or in a
; pattern, where it binds one
let a = #x in
let swap {a, b} = {a = b, b = a} in
(swap {a, b = #y}, {a, ..{b = #z, a = #w}})

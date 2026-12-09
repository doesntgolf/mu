; A file is run once, however many import it, so its abstract types are
; the same each time
let a = import 635f0c013b509a6c264dcc3e824dc5eaff2dda2d30243a5c6c622d5233d04041 in
let b = import 635f0c013b509a6c264dcc3e824dc5eaff2dda2d30243a5c6c622d5233d04041 in
b.open (a.make #a)

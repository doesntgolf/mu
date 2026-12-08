; Each map makes its own type of maps
let m = map nat in
let n = map nat in
m.find 1 (n.add 1 #a n.empty)

; A list literal is a roll of #cons for each item, ending in #nil, or in
; what's after `..`, and lists of its type are shown as lists
let xs = [1 using nat, 2, 3] in
{xs, [0, ..xs], [], [[1 using nat], []]}

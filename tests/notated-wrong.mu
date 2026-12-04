; A notation must show values of the type, and be known before running
let bit = {.show(b) = b [#off -> #plus(0), #on -> #plus(1)]} in
let reads = {.read(n) = #ok(n)} in
let param(n) = #on using n in
{#maybe using bit, #on using reads, #on using nothing, param}

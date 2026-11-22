; A builder needs only the fields used, but those it does need
let bind_only = {.bind(x, k) = x [#some(a) -> k(a), #none -> #none]} in
{with bind_only do let a <- #some(#x) in #some(a),
 with bind_only do let a <- #some(#x) in pure a}

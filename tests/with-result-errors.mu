; Errors from each step are joined into one variant type
let parse(s) = s [#one -> #ok(1), #junk -> #error(#bad_digit)] in
let recip(n) = n [0 -> #error(#divide_by_zero), _ -> #ok(n)] in
let f(s) = with result do let n <- parse(s) in let d <- recip(n) in pure nat.add(d, d) in
{f(#one), f(#junk)}

; () is the tuple of nothing, which a tag without a payload carries
let f () = #done in
(f (), #a [#a -> ()], #b () [#b -> #ok])

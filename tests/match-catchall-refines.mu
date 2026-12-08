; A catch-all's #ok isn't the scrutinee's, as #ok a matches every #ok
let bind x k = x [#ok a -> k a, other -> other] in
(bind, bind (#ok #a) (fun _ -> #ok (#b, #c)))

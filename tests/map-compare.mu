let m = map nat in
let a = m.add 1 #x m.empty in
(m.equal (fun x y -> #true) a (m.add 1 #y m.empty), m.equal (fun x y -> #false) a (m.add 1 #y m.empty), m.compare (fun _ _ -> #equal) a m.empty)

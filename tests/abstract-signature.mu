let m = abstract t in the {make : () -> t, get : t -> [#a]} {make () = #a, get x = x} in m.get (m.make ())

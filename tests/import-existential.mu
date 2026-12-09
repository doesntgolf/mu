; A function a file gives makes a new abstract type each time it's called
let f = import d0a36a9866d9c2b1cf5da64aafbaf65bea26e4a7282386bbbf3468a3cada177b in
let a = f.make (1 using nat) in
let b = f.make (2 using nat) in
a.get b.value

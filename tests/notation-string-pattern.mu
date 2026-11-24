; A string in a pattern matches as what it's read as, which other strings used
; as the same type decide
let greet(s) = s ["hi" -> #short, "hello" -> #long, _ -> #other] in
{greet("hi" using bytes), greet("hello"), greet("hey")}

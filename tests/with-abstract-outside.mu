; An abstract type introduced outside the bind is the same each time
abstract T in with option do let a <- #some(the T #x) in let b <- #some(a) in pure {a, b}

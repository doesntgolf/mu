; An abstract type introduced outside the bind is the same each time
abstract T in with result do let a <- #ok (the T #x) in let b <- #ok a in pure (a, b)

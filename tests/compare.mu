(
	nat.equal (3 using nat) 3,
	int.compare (-3 using int) 2, int.equal (-3 using int) (-3),
	positive.equal (2 using positive) 3,
	rational.equal (rational.make (2 using int) (4 using positive)) (rational.make (1 using int) (2 using positive)),
	byte.compare \a \b, bytes.compare "abc" "abd", bytes.equal "ab" "ab",
	utf8.compare ("é" using utf8) ("z" using utf8)
)

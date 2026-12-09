let s = set bool in
(
	bool.not #true, bool.and #true #false, bool.or #false #true, bool.xor #true #true,
	bool.compare #false #true, bool.equal #true #true,
	s.elements (s.add #true (s.add #false s.empty))
)

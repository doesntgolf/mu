; Adding a key that's there replaces its value, and removing one that isn't
; leaves the map as it was
let m = map nat in
let a = m.add 3 #c (m.add 1 #a (m.add 2 #b (m.add 1 #z m.empty))) in
(
	m.entries a,
	m.find 1 a, m.find 4 a, m.mem 2 (m.remove 2 a),
	m.entries (m.remove 4 a), m.size a,
	m.fold (fun k _ sum -> nat.add k sum) a 0
)

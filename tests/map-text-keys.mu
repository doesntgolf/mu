let m = map utf8 in
let ages = m.add ("bo" using utf8) (3 using nat) (m.add ("ada" using utf8) 5 m.empty) in
(m.find ("ada" using utf8) ages, m.entries ages)

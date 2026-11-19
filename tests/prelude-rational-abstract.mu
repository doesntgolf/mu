; Rationals are abstract, so one can't be made other than in lowest terms
let half = rational.make(1 using int, 2 using positive) in
{half.num, rational.add(half, {.num = 2 using int, .den = 4 using positive})}

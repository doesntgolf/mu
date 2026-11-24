; A character in a pattern matches as what it's read as
let kind(c) = c [\a or \e or \i or \o or \u -> #vowel, \space -> #space, _ -> #other] in
{kind(\e), kind(\space), kind(\z)}

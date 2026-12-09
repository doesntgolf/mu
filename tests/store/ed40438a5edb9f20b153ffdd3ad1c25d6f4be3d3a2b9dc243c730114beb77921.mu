; On and off, as 0 and 1
{read n = n [#plus 0 using nat -> #ok #off, #plus 1 using nat -> #ok #on, _ -> #not_a_bit], show b = b [#off -> #plus (0 using nat), #on -> #plus (1 using nat)]}

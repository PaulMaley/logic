import NatDeduct

{-
 - Test code for natural deduction
 -}


-- Define a couple of propositions
a = P 'A'
b = P 'B'
c = P 'C'
ab = And a b

ta = monot (axiom (sequent [a] a)) b
tb = monot (axiom (sequent [b] b)) a

tab = and_i ta tb
tl = and_el tab
tr = and_er tab

-- Or elimination
aorb = Or a b
taorb = axiom (sequent [aorb] aorb)
taorba = monot taorb a

-- Example 1.3.5 (p 32)
iab = Ifthen a b
ica = Ifthen c a
icb = Ifthen c b

-- Lists of formula
g = [Or ica icb, c]
g' = ica : g
g'' = icb : g

tax1 = axiom (sequent g' ica)
tax2 = axiom (sequent g' c)
tax3 = axiom (sequent g'' icb)
tax4 = axiom (sequent g'' c)
 

t5 = ifthen_e tax1 tax2
t6 = ifthen_e tax3 tax4

t7 = axiom (sequent g (Or ica icb))
t8 = or_ir t5 b
t9 = or_il t6 a

t10 = or_e t7 t8 t9
t11 = ifthen_i t10 c

-- t12 is the desired theorem !!
t12 = ifthen_i t11 (Or ica icb)

-- Not insertion and elimination
na = Not a

t101 = axiom (sequent [a,na] na)
t102 = axiom (sequent [a,na] a)

t103 = not_e t101 t102 

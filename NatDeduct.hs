module NatDeduct where

{-
 - Implementation of natural deduction as described in 
 - David, Nour, Rafalli "Introduction  la logique
 -}

import qualified Data.Set as Set

type Ident = Char
data Formula = P Ident
             | Absurd
             | And Formula Formula 
             | Or Formula Formula 
             | Not Formula 
             | Ifthen Formula Formula 
             deriving (Ord)

instance Show Formula where
  show (P c) = [c]
  show Absurd = "Absurd"
  show (And p q) = concat ["(",show(p),"&",show(q),")"]
  show (Or p q) = concat ["(",show(p),"v",show(q),")"]
  show (Not p) = concat ["~",show(p)]
  show (Ifthen p q) = concat ["(",show(p),"->",show(q),")"]

instance Eq Formula where
  (==) (P a) (P b) = a==b
  (==) Absurd Absurd = True
  (==) (And a b) (And c d) = a==c && b==d 
  (==) (Or a b) (Or c d) = a==c && b==d 
  (==) (Not a) (Not b) = a==b
  (==) (Ifthen a b) (Ifthen c d) = a==c && b==d 
  (==) _ _ = False 

-- Use of Set to avoid multiple occurences of a formulas
data Sequent = S (Set.Set Formula) Formula

sequent :: [Formula] -> Formula -> Sequent
sequent fs f = S (Set.fromList fs) f

conclusion :: Sequent -> Formula
conclusion (S fs f) = f

context :: Sequent -> (Set.Set Formula)
context (S fs f) = fs

instance Show Sequent where
  show (S fs f) = concat ["(",show (Set.toList fs)," |- ",show f,")"]



{-
 - A theorem is a demonstrated sequent
 - We must hide the constructor ...
 - Is this needed ? 
 - Sequents, i.e. potentially unproved Theorems
 - are useful for goal oriented proof searching
 -}

newtype Theorem = Theorem {getTheorem :: Sequent} 

instance Show Theorem where
  show  = show . getTheorem

{-
 - Rules : Generate Theorems from Theorems 
 -         use of elem vs Set.member ?
 -}

axiom :: Sequent -> Theorem
axiom s = let conc = conclusion s
              cont = context s
          in
            if elem conc cont then 
              Theorem s  
            else
              error "Conclusion not in context"


{-
 - WARNING : What about adding a formula that is 
 - already there ? If we have multiple occurences 
 - of a formula, discharging will not be correct.
 - The formula will still be in the context !! 
 -}
monot :: Theorem -> Formula -> Theorem
monot t f = let S cont conc = getTheorem t
            in
              if not (elem f cont) then
                Theorem (S (Set.insert f cont) conc)
              else 
                error "Formula already in context"

ifthen_i :: Theorem -> Formula -> Theorem
ifthen_i t f = 
             let S cont conc = getTheorem t
             in
               if elem f cont then
                 Theorem (S (Set.delete f cont) (Ifthen f conc))
               else
                 error "Formula not in context"
{-
 - ti must be an implication 
 - the two contexts must be the same
 -}
ifthen_e :: Theorem -> Theorem -> Theorem
ifthen_e ti t = 
  let S conti conci = getTheorem ti
      S cont conc = getTheorem t
  in
    if conti == cont then
      let f = case conci of
                (Ifthen a b) -> if a == conc then
                                   b 
                                else 
                                   error "Mismatch with antecedant"
                otherwise -> error "Formula not an implication"
      in  
        Theorem (S cont f)
    else
      error "Contexts unequal"

{- And insertion -}
and_i :: Theorem -> Theorem -> Theorem
and_i tl tr = 
  let S contl concl = getTheorem tl 
      S contr concr = getTheorem tr
  in
    if contl == contr then
      Theorem (S contl (And concl concr)) 
    else 
      error "Contexts unequal"
                 
{- And elimination -}
and_e :: Theorem -> ((Formula,Formula)->Formula) -> Theorem
and_e t sel = 
  let 
    S cont conc = getTheorem t
    f = case conc of
          (And fl fr) -> (fl,fr)
          otherwise -> error "Formula not a conjunction"
  in
    Theorem (S cont (sel f))

and_el :: Theorem -> Theorem
and_el t = and_e t fst

and_er :: Theorem -> Theorem
and_er t = and_e t snd 

{- Or insertion -}
or_il :: Theorem -> Formula -> Theorem
or_il t f = let S cont conc = getTheorem t
            in
              Theorem (S cont (Or f conc))

or_ir :: Theorem -> Formula -> Theorem
or_ir t f = let S cont conc = getTheorem t
            in
              Theorem (S cont (Or conc f))

{- 
 - Or elimination 
 - Must have : conca == concb
 -             conta == cont,A
 -             contb == cont,B
 -             conc == Or A B
 -}
or_e :: Theorem -> Theorem -> Theorem -> Theorem
or_e tab ta tb = 
  let 
    S cont conc = getTheorem tab
    S conta conca = getTheorem ta
    S contb concb = getTheorem tb
  in 
    case conc of
      (Or a b) ->
                if conca == concb &&
                   conta == Set.insert a cont &&
                   contb == Set.insert b cont  
                then
                   Theorem (S cont conca)             
                else
                  error "Mismatch between theorems"
      otherwise -> error "Not a disjunction"

{- Not insertion -}
not_i :: Theorem -> Formula -> Theorem
not_i t f = 
  let S cont conc = getTheorem t
  in 
    if elem f cont then
      case conc of
        Absurd -> Theorem (S (Set.delete f cont) (Not f))  
        otherwise -> error "Conclusion is not Absurd"
    else
      error "Formula not in context"              

{- 
 - Not elimination 
 - Could make this symmetric !?
 -}
not_e :: Theorem -> Theorem -> Theorem
not_e tn t = 
  let S contn concn = getTheorem tn
      S cont conc = getTheorem t
  in 
    if contn == cont then
      case concn of
        (Not a) -> if a == conc then
                     Theorem (S cont Absurd)
                   else
                     error "Second conclusion does not match" 
        otherwise -> error "First conclusion is not a negation"
    else
      error "Contexts do not match"

{- Classical absurdity -}
absurd_c :: Theorem -> Formula -> Theorem
absurd_c t f =
  let S cont conc = getTheorem t
  in
    case conc of 
      Absurd -> case f of 
                  Not a -> if elem f cont then
                             Theorem (S (Set.delete f cont) a)
                           else
                             error "Formula not in context"
                  otherwise -> error "Formula is not a negation"
      otherwise -> error "Conclusion is not absurdity"


-- Original implementation

{-
mp :: Formula -> Formula -> Formula
mp fi f = case fi of
            (Ifthen a b) -> (if a == f then
                               b 
                             else 
                               error "Mismatch with antecedant")
            _ -> error "Formula not an implication"


ifthen_e :: Theorem -> Theorem -> Theorem
ifthen_e ti t = let S conti conci = getTheorem ti
                    S cont conc = getTheorem t
                in
                  if conti == cont then
                    Theorem (S cont (mp conci conc))
                  else
                    error "Contexts unequal"
-}




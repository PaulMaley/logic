module NatDeduct where

{-
 - Implementation of natural deduction as described in 
 - David, Nour, Rafalli "Introduction  la logique
 - 
 - Replace proposition by Atom and introduce variables
 - and relations
 -}

import qualified Data.Set as Set

-- A Relation has a name and arity
data Relation = R String Int deriving (Eq, Ord)
--instance Eq  Relation where 
--  (==) (R n1 a1) (R n2 a2) = n1 == n2 && a1 == a2
   
-- A function has a name and an arity
data Function = F String Int deriving (Eq, Ord)
--instance Eq  Function where 
--  (==) (F n1 a1) (F n2 a2) = n1 == n2 && a1 == a2

-- A Variable is a name
data Variable = V String deriving (Eq, Ord, Show)

-- A Term is a variable or (eventually) an applied function
data Term = Var Variable
          | FunT Function [Term]
          deriving (Eq, Ord)
--instance Eq Term where
--  (==) (Var )

type Ident = Char
data Formula = Atom Relation [Term]
             | P Ident
             | Absurd
             | And Formula Formula 
             | Or Formula Formula 
             | Not Formula 
             | Ifthen Formula Formula 
-- Quantifiers
             | Forall Variable Formula
             | Exists Variable Formula
             deriving (Ord)

{- Implement show -}
show_complex name ts =
  let n = length ts
      args = name : (map show ts)
      seps = "(" : (replicate (n-1) ",") ++ [")"]
  in 
    concat $ map (\(a,b)->a++b) $ zip args seps 

instance Show Term where
  show (Var (V name)) = name 
  show (FunT (F name _) ts) = show_complex name ts

instance Show Formula where
  show (Atom (R name _) ts) = show_complex name ts
  show (P c) = [c]
  show Absurd = "Absurd"
  show (And p q) = concat ["(",show(p)," & ",show(q),")"]
  show (Or p q) = concat ["(",show(p)," v ",show(q),")"]
  show (Not p) = concat ["~",show(p)]
  show (Ifthen p q) = concat ["(",show(p)," -> ",show(q),")"]
  show (Forall (V name) f) = concat ["ForAll ", name, ".", show f]
  show (Exists (V name) f) = concat ["Exists ", name, ".", show f]

-- Can this be just derived ?
instance Eq Formula where
  (==) (Atom (R n1 _) ts1) (Atom (R n2 _) ts2) 
         = n1 == n2 && ts1 == ts2
  (==) (P a) (P b) = a==b
  (==) Absurd Absurd = True
  (==) (And a b) (And c d) = a==c && b==d 
  (==) (Or a b) (Or c d) = a==c && b==d 
  (==) (Not a) (Not b) = a==b
  (==) (Ifthen a b) (Ifthen c d) = a==c && b==d 
-- Quantifiers : Alpha equivalence .....
-- same free variables in same position, but alpha equiv
-- of tied variables ... 
  (==) _ _ = False 

{-
 - Identifying free variables
 -}
class Variables a where
  free :: a -> Set.Set Variable 

instance Variables Term where
  free (Var v) = Set.singleton v
  free (FunT _ ts) = 
    foldr (Set.union . free) Set.empty ts 

instance Variables Formula where
  free (Atom _ ts) = 
    foldr (Set.union . free) Set.empty ts 
  free Absurd = Set.empty
  free (And p q) = Set.union (free p) (free q)
  free (Or p q) = Set.union (free p) (free q)
  free (Not p) = free p
  free (Ifthen p q) = Set.union (free p) (free q)
-- Quantifiers : Does ForAll z P(x) give {z,x} or just {x} ?
  free (Forall v f) = Set.delete v (free f) 
  free (Exists v f) = Set.delete v (free f) 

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
 - Creation of theorems for testing 
 - Obviously dangerous .. flag fake theorems ?
 -}
cheat :: [Formula] -> Formula -> Theorem
cheat fs f = Theorem (S (Set.fromList fs) f)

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
 -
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

{-
 - Rules for insertion and elimination of quantifiers
 - Requires substitution
 - subst substitues a term for a variable in both Terms 
 - and Formulas
 - We also require renaming of bound variables to avoid
 - capture
 -}

forall_i :: Theorem -> Variable -> Theorem
forall_i t v = 
  let (S cont conc) = getTheorem t
  in 
    -- v cannot be free in any formula of cont 
    if any ((elem v) . free) cont then
      error "Variable is free in context"
    else
      Theorem (S cont (Forall v conc))

{-
 - Substitution for Terms and Atomic formulas
 - Reminder : Variable is (V String)
 -}
class Sub a where  
  subst :: a -> (Variable, Term) -> a

instance Sub Term where
  subst (FunT ft ts) (v,t) = 
    FunT ft (map (flip subst (v,t)) ts)
  subst (Var v') (v,t) = if v' /= v then (Var v') else t  

instance Sub Formula where
  subst (Atom rt ts) (v,t) = 
    Atom rt  (map (flip subst (v,t)) ts)
  subst (P c) (v,t) = (P c) 
  subst Absurd (v,t) = Absurd
  subst (And p q) (v,t) = 
    And (subst p (v,t)) (subst q (v,t))
  subst (Or p q) (v,t) = 
    Or (subst p (v,t)) (subst q (v,t))
  subst (Not p) (v,t) = Not (subst p (v,t))
  subst (Ifthen p q) (v,t) = 
    Ifthen (subst p (v,t)) (subst q (v,t))
-- Quantifiers : only substitut variable if it is free
  subst (Forall (V name) f) ((V v),t) 
    | v == name = error "Cannot substitute quantifier variable"
    | elem (V name) (free t) = error "Formula requires renaming"
    | otherwise = Forall (V name) (subst f ((V v),t))   
  subst (Exists (V name) f) ((V v),t) 
    | v == name = error "Cannot substitute quantifier variable"
    | elem (V name) (free t) = error "Formula requires renaming"
    | otherwise = Exists (V name) (subst f ((V v),t))   

-- WARNING : Incomplete implementation : avoid capture
-- renaming not implemented : using a term which would 
-- result in capture throws an error
forall_e :: Theorem -> Term -> Theorem
forall_e th t = 
  let S cont conc = getTheorem th 
      vars = free t
  in 
    case conc of 
      (Forall v f) -> if elem v vars then
                        error "Quantifier variable is free in t"
                      else 
                        Theorem (S cont (subst f (v,t)))
      otherwise -> error "Not a universally qualified formula"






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




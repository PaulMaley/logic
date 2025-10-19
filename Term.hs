module Term where 

{-
 - Terms are Variables or Functions 
 - A Variable has a name
 -
 -}

import qualified Data.Set as Set

-- A function has a name and an arity
data Function = F String Int

-- Relations
data Relation = R String Int

-- FunT (RelT) is an applied finction (relation) 
data Term = Var Char 
          | FunT Function [Term]

-- THIS IS WRONG .... Relations are not terms !!!!

          | RelT Relation [Term]

{- Implement show -}
show_complex name ts =
  let n = length ts
      args = name : (map show ts)
      seps = "(" : (replicate (n-1) ",") ++ [")"]
  in 
    concat $ map (\(a,b)->a++b) $ zip args seps 

instance Show Term where
  show (Var name) = [name] -- Because name is Char !! Change ? 
  show (FunT (F name _) ts) = show_complex name ts
  show (RelT (R name _) ts) = show_complex name ts

{-
 - Enforce creation of FunT and RelT objects by only 
 - exporting this function 
 -}
class Apply pt where
  apply :: pt -> [Term] -> Term

instance Apply Function where
  apply (F name arity) ts 
    | arity == length ts = FunT (F name arity) ts
    | otherwise = error "Incorrect number of arguments"

instance Apply Relation where
  apply (R name arity) ts 
    | arity == length ts = RelT (R name arity) ts
    | otherwise = error "Incorrect number of arguments"


{-
 - Form the set of variables in a term
 -}
variables :: Term -> Set.Set Term
variables t = error "Not yet implemented"



{--------- OLD CODE --------}


{-
instance Show Term where
  show (Var name) = [name] 
  show (FunT (F fn _) ts) = 
    let n = length ts
        args = fn : (map show ts)
        seps = "(" : (replicate (n-1) ",") ++ [")"]
    in 
      concat $ map (\(a,b)->a++b) $ zip args seps 
-}

{-
arity :: Term -> Int
arity t =
  case t of 
    (F _ arity) => arity
    (R _ arity) => arity
    (Var _) => error "Variables have no arity"

apply :: Term -> [Term] -> Term
apply t ts = 
  if arity t == length ts then
    case t of 
      (F name arity) => FunT (F name arity) ts
      (R name arity) => RelT (R name arity) ts
      _ => error "apply: first argument must be function or relation"
  else  
    error "Incorrect number of arguments"
-}


{-
applyF :: Function -> [Term] -> Term
applyF (F name arity) ts 
  | arity == length ts = FunT (F name arity) ts
  | otherwise = error "Incorrect number of arguments"

applyR :: Relation -> [Term] -> Term
applyR (R name arity) ts 
  | arity == length ts = RelT (R name arity) ts
  | otherwise = error "Incorrect number of arguments"
-}


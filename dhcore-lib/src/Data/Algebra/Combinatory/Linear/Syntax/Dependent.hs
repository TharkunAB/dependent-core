{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Plain algebraic term syntax and Girard Kleisli application for the
exponential linear combinatory calculus (Abramsky, Haghverdi, and Scott,
MSCS 2002).

Kept in a plain-ADT module so 'lcaKleisliApp' exports a compiled source table
before "Data.Algebra.Combinatory.Linear.Dependent" uses it in the type of
'lcaTermKleisliCA'.
-}
module Data.Algebra.Combinatory.Linear.Syntax.Dependent (
    LCATerm (..),
    lcaKleisliApp (..),
) where

import Data.Nat.Dependent (Nat)

-- | Terms of the syntactic exponential linear combinatory calculus (Abramsky–Haghverdi–Scott 2002).
data LCATerm
    = LVar Nat
    | LB
    | LC
    | LI
    | LK
    | LW
    | LD
    | LDelta
    | LF
    | LBang LCATerm
    | LApp LCATerm LCATerm
    deriving (Eq, Show)

-- | Girard call-by-name Kleisli application @x \@ y = x (!y)@ on 'LCATerm'.
lcaKleisliApp :: LCATerm -> LCATerm -> LCATerm
lcaKleisliApp x y = LApp x (LBang y)

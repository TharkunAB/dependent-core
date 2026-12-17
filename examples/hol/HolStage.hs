{-# LANGUAGE DependentTypes #-}

module HolStage (closesAfterExists (..), closesResidual (..)) where

import Data.Logic.Adjoint.HOL.Dependent (LinForm (..), LinTerm (..), substLinForm (..))
import Data.Nat.Dependent (Nat (..))

-- | Compare natural-number indices or constants.
sameNat :: Nat -> Nat -> Bool
sameNat Zero Zero = True
sameNat (Succ a) (Succ b) = sameNat a b
sameNat _ _ = False

-- | Compare the terms of a residual axiom in the fragment without epsilon.
sameTerm :: LinTerm -> LinTerm -> Bool
sameTerm (LTVar a) (LTVar b) = sameNat a b
sameTerm (LTConst a) (LTConst b) = sameNat a b
sameTerm _ _ = False

-- | Test the axiom after one existential instantiation, one eigenbinder and par.
closesAfterExists :: LinTerm -> LinForm -> Bool
closesAfterExists witness body = closesResidual (substLinForm Zero witness body)

-- | Inspect the residual with the same pattern and fallback.
closesResidual :: LinForm -> Bool
closesResidual (LFForall (LFPar (LFNegAtom lhs) (LFAtom rhs))) = sameTerm lhs rhs
closesResidual _ = False

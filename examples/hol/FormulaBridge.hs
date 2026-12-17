{-# LANGUAGE DependentTypes #-}

-- | Lift both finite term equalities to the exact source formula.
module FormulaBridge (formulaBridge) where

import Data.Logic.Adjoint.HOL.Dependent (LinForm (..), substLinForm (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (..))
import FiniteBridge
import FiniteHol

-- | Both residues agree inside the actual provider's forall and par.
formulaBridge ::
    forall w a b.
    Witness w ->
    Literal a ->
    Literal b ->
    substLinForm Zero (denote w) (LFForall (LFPar (LFNegAtom (denote a)) (LFAtom (denote b))))
        :~: LFForall (LFPar (LFNegAtom (denote (residual w a))) (LFAtom (denote (residual w b))))
formulaBridge witness a b = case termBridge witness a of
    Refl -> case termBridge witness b of
        Refl -> Refl

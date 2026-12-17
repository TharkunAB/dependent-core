{-# LANGUAGE DependentTypes #-}

-- | Connect the bounded comparison to the exact source substitution.
module RankedProof (rankedAgreement) where

import Data.Logic.Adjoint.HOL.Dependent (LinForm (..))
import Data.Type.Equality ((:~:) (..))
import FiniteBridge (Literal (..), Witness (..))
import FiniteHol (denote (..), residual (..), sameAtom (..))
import FormulaBridge (formulaBridge)
import HolStage (closesAfterExists (..), closesResidual (..))
import RankedHOL (closesAtoms (..))

-- | Carry literal evidence through the selected witness lift.
residualLiteral :: forall w a. Witness w -> Literal a -> Literal (residual w a)
residualLiteral _ LitV0 = LitV0
residualLiteral WitV0 LitV1 = LitV1
residualLiteral WitV1 LitV1 = LitV2
residualLiteral WitC0 LitV1 = LitC0
residualLiteral WitC1 LitV1 = LitC1
residualLiteral _ LitV2 = LitV1
residualLiteral _ LitV3 = LitV2
residualLiteral _ LitC0 = LitC0
residualLiteral _ LitC1 = LitC1

-- | Compare actual term equality with finite atom equality.
sameResiduals ::
    forall a b.
    Literal a ->
    Literal b ->
    closesResidual (LFForall (LFPar (LFNegAtom (denote a)) (LFAtom (denote b)))) :~: sameAtom a b
sameResiduals LitV0 LitV0 = Refl
sameResiduals LitV0 LitV1 = Refl
sameResiduals LitV0 LitV2 = Refl
sameResiduals LitV0 LitV3 = Refl
sameResiduals LitV0 LitC0 = Refl
sameResiduals LitV0 LitC1 = Refl
sameResiduals LitV1 LitV0 = Refl
sameResiduals LitV1 LitV1 = Refl
sameResiduals LitV1 LitV2 = Refl
sameResiduals LitV1 LitV3 = Refl
sameResiduals LitV1 LitC0 = Refl
sameResiduals LitV1 LitC1 = Refl
sameResiduals LitV2 LitV0 = Refl
sameResiduals LitV2 LitV1 = Refl
sameResiduals LitV2 LitV2 = Refl
sameResiduals LitV2 LitV3 = Refl
sameResiduals LitV2 LitC0 = Refl
sameResiduals LitV2 LitC1 = Refl
sameResiduals LitV3 LitV0 = Refl
sameResiduals LitV3 LitV1 = Refl
sameResiduals LitV3 LitV2 = Refl
sameResiduals LitV3 LitV3 = Refl
sameResiduals LitV3 LitC0 = Refl
sameResiduals LitV3 LitC1 = Refl
sameResiduals LitC0 LitV0 = Refl
sameResiduals LitC0 LitV1 = Refl
sameResiduals LitC0 LitV2 = Refl
sameResiduals LitC0 LitV3 = Refl
sameResiduals LitC0 LitC0 = Refl
sameResiduals LitC0 LitC1 = Refl
sameResiduals LitC1 LitV0 = Refl
sameResiduals LitC1 LitV1 = Refl
sameResiduals LitC1 LitV2 = Refl
sameResiduals LitC1 LitV3 = Refl
sameResiduals LitC1 LitC0 = Refl
sameResiduals LitC1 LitC1 = Refl

-- | For every finite pair, compare the actual source residual of both fields.
rankedAgreement ::
    forall w l r.
    Witness w ->
    Literal l ->
    Literal r ->
    closesAfterExists (denote w) (LFForall (LFPar (LFNegAtom (denote l)) (LFAtom (denote r)))) :~: closesAtoms w l r
rankedAgreement witness left right = case formulaBridge witness left right of
    Refl -> sameResiduals (residualLiteral witness left) (residualLiteral witness right)

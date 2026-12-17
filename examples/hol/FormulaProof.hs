{-# LANGUAGE DependentTypes #-}

-- | Relate the smaller code to the finite provider proof and source observer.
module FormulaProof (residualAgreement) where

import Data.Logic.Adjoint.HOL.Dependent (LinForm (..), substLinForm (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (..))
import FiniteBridge (Literal (..), Witness (..))
import FormulaBridge (formulaBridge)
import Residual (liftWitness (..), operand (..))
import SmallSource (Bit (..), sourceBody (..), sourceIndex (..), sourceWitness (..))

-- | Exact provider equality for the residual formula and its two fields.
residualAgreement ::
    forall w ambient high.
    Bit w ->
    Bit ambient ->
    Bit high ->
    substLinForm Zero (sourceWitness w) (sourceBody ambient high)
        :~: LFForall (LFPar (LFNegAtom (sourceIndex (liftWitness w))) (LFAtom (sourceIndex (operand (liftWitness w) ambient high))))
residualAgreement B0 B0 B0 = formulaBridge WitV0 LitV1 LitV0
residualAgreement B0 B0 B1 = formulaBridge WitV0 LitV1 LitV1
residualAgreement B0 B1 B0 = formulaBridge WitV0 LitV1 LitV2
residualAgreement B0 B1 B1 = formulaBridge WitV0 LitV1 LitV3
residualAgreement B1 B0 B0 = formulaBridge WitV1 LitV1 LitV0
residualAgreement B1 B0 B1 = formulaBridge WitV1 LitV1 LitV1
residualAgreement B1 B1 B0 = formulaBridge WitV1 LitV1 LitV2
residualAgreement B1 B1 B1 = formulaBridge WitV1 LitV1 LitV3

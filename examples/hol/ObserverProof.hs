{-# LANGUAGE DependentTypes #-}

-- | Compare the unchanged source observation with the small executable.
module ObserverProof (closureAgreement) where

import Data.Type.Equality ((:~:) (..))
import HolStage (closesAfterExists (..))
import Residual (closesSmall (..))
import SmallSource (Bit (..), sourceBody (..), sourceWitness (..))

-- | The eight total input tuples have the same residual comparison.
closureAgreement ::
    forall w ambient high.
    Bit w ->
    Bit ambient ->
    Bit high ->
    closesAfterExists (sourceWitness w) (sourceBody ambient high) :~: closesSmall w ambient high
closureAgreement B0 B0 B0 = Refl
closureAgreement B0 B0 B1 = Refl
closureAgreement B0 B1 B0 = Refl
closureAgreement B0 B1 B1 = Refl
closureAgreement B1 B0 B0 = Refl
closureAgreement B1 B0 B1 = Refl
closureAgreement B1 B1 B0 = Refl
closureAgreement B1 B1 B1 = Refl

{-# LANGUAGE DependentTypes #-}

-- | Exclude the other provider's conclusion on the unchanged historical input.
module WrongResidual (wrongResidual) where

import Data.Type.Equality ((:~:) (..))
import HolStage (closesAfterExists (..))
import SmallSource (sourceBody (..), sourceWitness (..))

-- | The other provider's conclusion must fail.
wrongResidual :: closesAfterExists (sourceWitness False) (sourceBody True True) :~: True
wrongResidual = Refl

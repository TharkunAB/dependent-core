{-# LANGUAGE DependentTypes #-}

-- | Replacing only the selected real outer operand changes this source result.
module WrongOperand (wrongOperand) where

import Data.Type.Equality ((:~:) (..))
import HolStage (closesAfterExists (..))
import SmallSource (sourceBody (..), sourceWitness (..))

-- | Changing the free operand must fail.
wrongOperand ::
    closesAfterExists (sourceWitness False) (sourceBody True True)
        :~: closesAfterExists (sourceWitness False) (sourceBody True False)
wrongOperand = Refl

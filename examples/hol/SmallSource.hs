{-# LANGUAGE DependentTypes #-}

-- | Decode the eight input tuples into the exact HOL source terms.
module SmallSource (sourceWitness (..), sourceBody (..), sourceIndex (..), selectOperand (..), Bit (..)) where

import Data.Kind (Type)
import Data.Logic.Adjoint.HOL.Dependent (LinForm (..), LinTerm (..))
import Data.Nat.Dependent (Nat (..))
import Residual (Index (..))

-- | Evidence for a total runtime bit.
type Bit :: Bool -> Type
data Bit b where
    B0 :: Bit False
    B1 :: Bit True

-- | Choose one of the two outer variables.
sourceWitness :: Bool -> LinTerm
sourceWitness False = LTVar Zero
sourceWitness True = LTVar (Succ Zero)

-- | Interpret a finite index as a HOL term.
sourceIndex :: Index -> LinTerm
sourceIndex I0 = LTVar Zero
sourceIndex I1 = LTVar (Succ Zero)
sourceIndex I2 = LTVar (Succ (Succ Zero))
sourceIndex I3 = LTVar (Succ (Succ (Succ Zero)))

-- | Put the selected variable under the source formula's lazy field.
sourceBody :: Bool -> Bool -> LinForm
sourceBody ambient high = LFForall (LFPar (LFNegAtom (LTVar (Succ Zero))) (LFAtom (sourceIndex (selectOperand ambient high))))

-- | Decode the four possible operands in source order.
selectOperand :: Bool -> Bool -> Index
selectOperand False False = I0
selectOperand False True = I1
selectOperand True False = I2
selectOperand True True = I3

{-# LANGUAGE DependentTypes #-}

-- | Compare the transformed variables of the fixed forall/par source shape.
module Residual (Index (..), liftWitness (..), operand (..), closesSmall (..)) where

{- | An index in the retained binder and two ambient binders. Historical
substitution can also produce the index just beyond that scope.
-}
data Index = I0 | I1 | I2 | I3

-- | Lift the chosen outer variable as the exact provider does.
liftWitness :: Bool -> Index
liftWitness False = I1
liftWitness True = I2

-- | Keep the eigenvariable, replace the existential, or lower an outer slot.
operand :: Index -> Bool -> Bool -> Index
operand shifted False high = case high of
    False -> I0
    True -> shifted
operand _ True high = case high of
    False -> I1
    True -> I2

-- | Compare two residual variable indices without interpreting HOL syntax.
sameIndex :: Index -> Index -> Bool
sameIndex I0 I0 = True
sameIndex I1 I1 = True
sameIndex I2 I2 = True
sameIndex I3 I3 = True
sameIndex _ _ = False

-- | The three inputs carry witness, scope class and member within that class.
closesSmall :: Bool -> Bool -> Bool -> Bool
closesSmall witness outside high = sameIndex shifted (operand shifted outside high)
  where
    shifted = liftWitness witness

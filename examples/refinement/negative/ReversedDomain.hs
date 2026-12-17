{-# LANGUAGE DependentTypes #-}

module ReversedDomain where

import RefinedSubtyping

-- The old contract accepts only zero. Widening its domain needs
-- AnyNat -> IsZero, the direction refuted by noReverse.
wrongDomain :: Arrow AnyNat AnyNat ConstantZero ConstantZero
wrongDomain = subtype zeroToNat (\_ p -> p) restrictedZero

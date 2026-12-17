{-# LANGUAGE DependentTypes #-}

module RestrictedAsFull where

import RefinedArrow

-- The second field requires NatSKPER for every input pair.
-- The given proof only accepts ZeroPER.
wrongDomain :: RefinedArrow Identity ConstantZero
wrongDomain = Both agreeAtZero agreeAtZero

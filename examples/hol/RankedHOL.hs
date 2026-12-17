{-# LANGUAGE DependentTypes #-}

-- | Compare the two source residuals after instantiating the existential.
module RankedHOL (queryAtom (..), closesRanks (..), closesAtoms (..)) where

import FiniteHol (Atom (..), residual (..), sameAtom (..))
import Rank (Digit (..), Query (..), RankBits, decodeRank)

-- | Interpret the grammar's leaf order as HOL literals.
queryAtom :: Digit -> Atom
queryAtom D0 = C1
queryAtom D1 = C0
queryAtom D2 = V0
queryAtom D3 = V1
queryAtom D4 = V2
queryAtom D5 = V3

-- | Compare both instantiated terms. The caller supplies scoped atoms.
closesAtoms :: Atom -> Atom -> Atom -> Bool
closesAtoms w l r = sameAtom (residual w l) (residual w r)

-- | Test the axiom for the runtime rank.
closesRanks :: RankBits -> Bool
closesRanks bits = case decodeRank bits of
    Outside -> False
    Query w l r -> closesAtoms (queryAtom w) (queryAtom l) (queryAtom r)

{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Wno-incomplete-patterns #-}

-- | A projection of the index of a case on an application.
module DepAppliedIndex where

import Data.Type.Equality ((:~:) (Refl))

-- | The first field records the remaining arguments.
data Spine = MkSpine (Maybe [Bool]) Bool

-- | Select the index.
tag :: Spine -> Maybe [Bool]
tag (MkSpine t _) = t

-- | At Just [], both Over and Matched can occur.
data Result (t :: Maybe [Bool]) where
    Plain :: Bool -> Result Nothing
    Over :: Bool -> Result (Just '[])
    Matched :: Bool -> Result (Just rs)

-- | Each of the three indices has a witness.
next :: Maybe Bool -> Spine
next Nothing = MkSpine Nothing True
next (Just False) = MkSpine (Just []) False
next (Just True) = MkSpine (Just [True]) True

-- | The equality rules out both constructors at Just.
plain :: foreach (b :: Maybe Bool) -> next b :~: MkSpine Nothing True -> (Bool -> Result (tag (next b))) -> Bool
plain _ Refl result = case result True of
    Plain x -> x

-- | The nonempty list also rules out Over.
nonempty :: foreach (b :: Maybe Bool) -> next b :~: MkSpine (Just '[True]) True -> (Bool -> Result (tag (next b))) -> Bool
nonempty _ Refl result = case result True of
    Matched x -> x

-- | The missing Over arm is reachable.
missingOver :: foreach (b :: Maybe Bool) -> next b :~: MkSpine (Just '[]) False -> (Bool -> Result (tag (next b))) -> Bool
missingOver _ Refl result = case result True of
    Matched x -> x

-- | The missing Matched arm is reachable.
missingMatched :: foreach (b :: Maybe Bool) -> next b :~: MkSpine (Just '[]) False -> (Bool -> Result (tag (next b))) -> Bool
missingMatched _ Refl result = case result True of
    Over x -> x

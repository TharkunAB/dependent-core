{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Wno-incomplete-patterns #-}

module DepNominalDefault (Endpoint (..), Tag (..), sameEndpoint, missingEndpoint, appliedEndpoint, missingAppliedEndpoint) where

import Data.Type.Equality ((:~:) (Refl))

-- | Endpoints have one of two tags.
data Tag = TagA | TagB

-- | The tag determines the endpoint type, even when two constructors share it.
data Endpoint (tag :: Tag) a where
    A0 :: Bool -> Endpoint 'TagA Bool
    A1 :: Bool -> Endpoint 'TagA Bool
    B :: Bool -> Endpoint 'TagB ()

-- | Two witnesses with the same tag have equal endpoint types.
sameEndpoint :: Endpoint tag a -> Endpoint tag b -> a :~: b
sameEndpoint x y = case x of
    A0 _ -> case y of
        A0 _ -> Refl
        A1 _ -> Refl
    A1 _ -> case y of
        A0 _ -> Refl
        A1 _ -> Refl
    B _ -> case y of
        B _ -> Refl
{-# NOINLINE sameEndpoint #-}

-- | The missing A1 arm is reachable.
missingEndpoint :: Endpoint tag a -> Endpoint tag b -> a :~: b
missingEndpoint x y = case x of
    A0 _ -> case y of
        A0 _ -> Refl
    A1 _ -> case y of
        A0 _ -> Refl
        A1 _ -> Refl
    B _ -> case y of
        B _ -> Refl
{-# NOINLINE missingEndpoint #-}

-- | The inner case scrutinizes an application with the same tag.
appliedEndpoint :: Endpoint tag a -> (Bool -> Endpoint tag b) -> a :~: b
appliedEndpoint x next = case x of
    A0 _ -> case next True of
        A0 _ -> Refl
        A1 _ -> Refl
    A1 _ -> case next False of
        A0 _ -> Refl
        A1 _ -> Refl
    B _ -> case next True of
        B _ -> Refl
{-# NOINLINE appliedEndpoint #-}

-- | The application can return A1 in the first arm.
missingAppliedEndpoint :: Endpoint tag a -> (Bool -> Endpoint tag b) -> a :~: b
missingAppliedEndpoint x next = case x of
    A0 _ -> case next True of
        A0 _ -> Refl
    A1 _ -> case next False of
        A0 _ -> Refl
        A1 _ -> Refl
    B _ -> case next True of
        B _ -> Refl
{-# NOINLINE missingAppliedEndpoint #-}

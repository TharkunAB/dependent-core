{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The natural-number assembly and its successor over the combinator term model.
module Data.Realizability.Assembly.Nat.Dependent (
    NatRealizesAt,
    NatAssembly (..),
    TrackedNatMap (..),
    natAssembly,
    trackNatSuccessor,
    natSuccessor,
) where

import Data.Combinator.Confluence.Dependent (CombConv (..), combConvAppR, combConvTrans)
import Data.Combinator.Dependent (CombTerm (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Realizability.SystemT.Dependent (numeralC (..))
import Data.Sigma.Dependent (Sigma (Pair))
import GHC.Matchability (Matchability)

-- | A term realizes @n@ when it converts to the chosen numeral for @n@.
type NatRealizesAt :: CombTerm -> CombTerm -> Nat -> CombTerm -> Type
type NatRealizesAt z sc n r = CombConv r (numeralC z sc n)

-- | Every natural number has a realizer, and each set of realizers is closed under conversion.
type NatAssembly :: CombTerm -> CombTerm -> Type
data NatAssembly z sc = MkNatAssembly
    { natInhabited :: foreach (n :: Nat) -> (some (r :: CombTerm) | NatRealizesAt z sc n r)
    , natSaturated ::
        forall {r :: CombTerm} {r' :: CombTerm}.
        foreach (n :: Nat) ->
        CombConv r r' ->
        NatRealizesAt z sc n r' ->
        NatRealizesAt z sc n r
    }

{- | A map @f@ of the natural-number assembly with a term that tracks it.
The map is the function index. The retained tracker and its law witness
existence of a tracker for that function.
-}
type TrackedNatMap :: forall {m :: Matchability}. CombTerm -> CombTerm -> (Nat %m -> Nat) -> Type
data TrackedNatMap z sc f where
    MkTrackedNatMap ::
        forall {m :: Matchability} (z :: CombTerm) (sc :: CombTerm) (f :: Nat %m -> Nat).
        foreach (tracker :: CombTerm) ->
        ( forall {r :: CombTerm}.
          foreach (n :: Nat) ->
          NatRealizesAt z sc n r ->
          NatRealizesAt z sc (f n) (CApp tracker r)
        ) ->
        TrackedNatMap z sc f

-- | Use the canonical numeral as a witness, and compose conversions for closure.
natAssembly :: foreach (z :: CombTerm) (sc :: CombTerm) -> NatAssembly z sc
natAssembly z sc =
    MkNatAssembly
        (\n -> Pair (numeralC z sc n) CCRefl)
        (\_ -> combConvTrans)

-- | Application of @sc@ sends a realizer of @n@ to a realizer of @Succ n@.
trackNatSuccessor ::
    forall (z :: CombTerm) {r :: CombTerm}.
    foreach (sc :: CombTerm) (n :: Nat) ->
    NatRealizesAt z sc n r ->
    NatRealizesAt z sc (Succ n) (CApp sc r)
trackNatSuccessor sc _ = combConvAppR sc

-- | The successor map is tracked by the successor term of the numeral system.
natSuccessor :: forall (z :: CombTerm). foreach (sc :: CombTerm) -> TrackedNatMap z sc Succ
natSuccessor sc = MkTrackedNatMap sc (trackNatSuccessor @z sc)

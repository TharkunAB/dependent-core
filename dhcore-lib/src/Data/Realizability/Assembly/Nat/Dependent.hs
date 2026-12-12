{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeAbstractions #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The natural-number assembly and its maps over the combinator term model.
module Data.Realizability.Assembly.Nat.Dependent (
    NatRealizesAt,
    NatAssembly (..),
    TrackedNatMap (..),
    IdNat,
    ComposeNat,
    composeNatMaps,
    natIdentity,
    natMapLeftUnit,
    natMapRightUnit,
    natMapAssociative,
    natAssembly,
    trackNatSuccessor,
    natSuccessor,
) where

import Data.Combinator.Confluence.Dependent (CombConv (..), CombStep (CStepB, CStepI), combConvAppR, combConvTrans)
import Data.Combinator.Dependent (CombOp (CB, CI), CombTerm (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Realizability.SystemT.Dependent (numeralC (..))
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality ((:~:) (Refl))
import GHC.Matchability (Matchability, U)

{- | A term realizes @n@ when it converts to the chosen numeral for @n@.
If @sc@ is @CComb CI@, the same term @z@ realizes @Zero@ and @Succ Zero@.
The second conversion uses the identity step backwards.
-}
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
        ( forall (n :: Nat).
          foreach (r :: CombTerm) ->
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
    forall (z :: CombTerm).
    foreach (sc :: CombTerm) ->
    forall (n :: Nat) {r :: CombTerm}.
    NatRealizesAt z sc n r ->
    NatRealizesAt z sc (Succ n) (CApp sc r)
trackNatSuccessor sc = combConvAppR sc

-- | The successor map is tracked by the successor term of the numeral system.
natSuccessor :: forall (z :: CombTerm). foreach (sc :: CombTerm) -> TrackedNatMap z sc Succ
natSuccessor sc = MkTrackedNatMap sc (\ @n _ -> trackNatSuccessor @z sc @n)

-- | The second map applied to the first result.
type ComposeNat :: forall {mf :: Matchability} {mg :: Matchability}. (Nat %mg -> Nat) -> (Nat %mf -> Nat) -> Nat %U -> Nat
type ComposeNat g f = \n -> g (f n)

-- | Use B to apply the trackers in the order of the represented maps.
composeNatMaps ::
    forall
        {mf :: Matchability}
        {mg :: Matchability}
        {z :: CombTerm}
        {sc :: CombTerm}
        (f :: Nat %mf -> Nat)
        (g :: Nat %mg -> Nat).
    TrackedNatMap z sc f -> TrackedNatMap z sc g -> TrackedNatMap z sc (ComposeNat g f)
composeNatMaps (MkTrackedNatMap rf runF) (MkTrackedNatMap rg runG) =
    MkTrackedNatMap
        (CApp (CApp (CComb CB) rg) rf)
        (\ @n r proof -> CCFwd (CApp rg (CApp rf r)) CStepB (runG @(f n) (CApp rf r) (runF @n r proof)))

-- | The identity function on natural numbers.
type IdNat :: Nat %U -> Nat
type IdNat = \n -> n

-- | The identity map is tracked by CI.
natIdentity :: TrackedNatMap z sc IdNat
natIdentity = MkTrackedNatMap (CComb CI) (\ @n r proof -> CCFwd r CStepI proof)

-- | Left identity at a natural number.
natMapLeftUnit ::
    forall {m :: Matchability} (f :: Nat %m -> Nat) (n :: Nat).
    ComposeNat IdNat f n :~: f n
natMapLeftUnit = Refl

-- | Right identity at a natural number.
natMapRightUnit ::
    forall {m :: Matchability} (f :: Nat %m -> Nat) (n :: Nat).
    ComposeNat f IdNat n :~: f n
natMapRightUnit = Refl

-- | Associativity at a natural number.
natMapAssociative ::
    forall
        {mf :: Matchability}
        {mg :: Matchability}
        {mh :: Matchability}
        (f :: Nat %mf -> Nat)
        (g :: Nat %mg -> Nat)
        (h :: Nat %mh -> Nat)
        (n :: Nat).
    ComposeNat h (ComposeNat g f) n :~: ComposeNat (ComposeNat h g) f n
natMapAssociative = Refl

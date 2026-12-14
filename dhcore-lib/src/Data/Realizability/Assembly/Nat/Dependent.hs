{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeAbstractions #-}
{-# LANGUAGE NoListTuplePuns #-}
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

    -- * Bridge to general assemblies and modest sets
    NatRealRel (..),
    natGenAssembly,
    trackedNatToAsmMap,
    scottNumeralNoStep,
    scottNumeralInj,
    scottNatIsModest,
    degenerateNatNotModest,
    NatSKRealRel (..),
    natSKGenAssembly,
) where

import Data.Algebra.Combinatory.Lowering.Dependent (SKEq (..))
import Data.Algebra.Combinatory.Morphism.Dependent (Exists (..))
import Data.Combinator.Confluence.Dependent (
    CombConv (..),
    CombStep (..),
    combChurchRosser,
    combConvAppR,
    combConvSym,
    combConvTrans,
 )
import Data.Combinator.Dependent (CombOp (CB, CI, CJ, CK), CombTerm (..))
import Data.Combinator.Nontrivial.Dependent (combNoStep)
import Data.Decision (absurd)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Realizability.Assembly.Dependent (
    AsmMap (..),
    Assembly (..),
    TrackedBy (..),
    discreteSetoid,
 )
import Data.Realizability.Assembly.Modest.Dependent (IsModest (..))
import Data.Realizability.SystemT.Dependent (numeralC (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..))
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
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
natIdentity = MkTrackedNatMap (CComb CI) (\ @_n r proof -> CCFwd r CStepI proof)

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

-- ---------------------------------------------------------------------------
-- Bridge to general assemblies and modest sets
-- ---------------------------------------------------------------------------

-- | Matchable wrapper around 'NatRealizesAt' for use as a general 'Assembly' relation.
type NatRealRel :: CombTerm -> CombTerm -> Nat -> CombTerm -> Type
data NatRealRel z sc n r where
    MkNatRealRel :: forall (z :: CombTerm) (sc :: CombTerm) (n :: Nat) (r :: CombTerm). NatRealizesAt z sc n r -> NatRealRel z sc n r

-- | The natural-number assembly as a general 'Assembly' over the combinator term model.
natGenAssembly ::
    foreach (z :: CombTerm) (sc :: CombTerm) ->
    Assembly CombTerm CombConv Nat (:~:) (NatRealRel z sc)
natGenAssembly z sc =
    MkAssembly
        { asmSetoid = discreteSetoid
        , asmInhabited = \n -> MkExists (numeralC z sc n) (MkNatRealRel CCRefl)
        , asmSaturated = \_ eq (MkNatRealRel p) -> MkNatRealRel (combConvTrans eq p)
        , asmRespectsEq = \_ _ Refl p -> p
        }

-- | Embed any 'TrackedNatMap' into an explicit 'AsmMap' on 'natGenAssembly'.
trackedNatToAsmMap ::
    forall {m :: Matchability} (z :: CombTerm) (sc :: CombTerm) (f :: Nat %m -> Nat).
    TrackedNatMap z sc f ->
    AsmMap CombTerm CApp Nat (:~:) (NatRealRel z sc) Nat (:~:) (NatRealRel z sc) f
trackedNatToAsmMap (MkTrackedNatMap tr run) =
    MkAsmMap
        (\_ _ Refl -> Refl)
        (MkExists tr (MkTrackedBy (\n r (MkNatRealRel p) -> MkNatRealRel (run @n r p))))

-- | Every MicroHs Scott numeral @numeralC K J n@ is in combinator normal form.
scottNumeralNoStep ::
    foreach (n :: Nat) ->
    forall (y :: CombTerm).
    CombStep (numeralC (CComb CK) (CComb CJ) n) y ->
    Void
scottNumeralNoStep Zero st = combNoStep st
scottNumeralNoStep (Succ n) st = case st of
    CAppL stL -> combNoStep stL
    CAppR stR -> scottNumeralNoStep n stR

-- | The MicroHs Scott numeral encoding @numeralC K J@ is injective on 'Nat'.
scottNumeralInj ::
    foreach (m :: Nat) (n :: Nat) ->
    numeralC (CComb CK) (CComb CJ) m :~: numeralC (CComb CK) (CComb CJ) n ->
    m :~: n
scottNumeralInj Zero Zero Refl = Refl
scottNumeralInj Zero (Succ _) eq = case eq of {}
scottNumeralInj (Succ _) Zero eq = case eq of {}
scottNumeralInj (Succ m) (Succ n) Refl = case scottNumeralInj m n Refl of
    Refl -> Refl

-- | The MicroHs Scott-numeral assembly is modest: distinct naturals share no realizer.
scottNatIsModest :: IsModest CombTerm Nat (:~:) (NatRealRel (CComb CK) (CComb CJ))
scottNatIsModest =
    MkIsModest
        ( \m n r (MkNatRealRel pm) (MkNatRealRel pn) ->
            case combChurchRosser (combConvTrans (combConvSym r pm) pn) of
                MkJoin StarRefl StarRefl -> scottNumeralInj m n Refl
                MkJoin (StarStep st _) _ -> absurd (scottNumeralNoStep m st)
                MkJoin StarRefl (StarStep st _) -> absurd (scottNumeralNoStep n st)
        )

-- | The degenerate assembly with @sc = CI@ is not modest: @z@ realizes both @Zero@ and @Succ Zero@.
degenerateNatNotModest ::
    foreach (z :: CombTerm) ->
    IsModest CombTerm Nat (:~:) (NatRealRel z (CComb CI)) ->
    Void
degenerateNatNotModest z (MkIsModest modN) =
    let rZero = MkNatRealRel CCRefl
        rOne = MkNatRealRel (CCBwd (CApp (CComb CI) z) CStepI CCRefl)
     in case modN Zero (Succ Zero) z rZero rOne of {}

-- | Realizability relation for natural numbers over the @{S, K}@ algebra ('SKEq').
type NatSKRealRel :: CombTerm -> CombTerm -> Nat -> CombTerm -> Type
data NatSKRealRel z sc n r where
    MkNatSKRealRel :: forall (z :: CombTerm) (sc :: CombTerm) (n :: Nat) (r :: CombTerm). SKEq r (numeralC z sc n) -> NatSKRealRel z sc n r

-- | Natural-number assembly over the @{S, K}@ combinatory algebra.
natSKGenAssembly ::
    foreach (z :: CombTerm) (sc :: CombTerm) ->
    Assembly CombTerm SKEq Nat (:~:) (NatSKRealRel z sc)
natSKGenAssembly z sc =
    MkAssembly
        { asmSetoid = discreteSetoid
        , asmInhabited = \n -> MkExists (numeralC z sc n) (MkNatSKRealRel (MkSKEq CCRefl))
        , asmSaturated = \_ (MkSKEq eq) (MkNatSKRealRel (MkSKEq p)) -> MkNatSKRealRel (MkSKEq (combConvTrans eq p))
        , asmRespectsEq = \_ _ Refl p -> p
        }

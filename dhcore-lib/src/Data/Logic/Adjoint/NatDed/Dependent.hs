{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Bidirectional adjoint natural deduction ('Check', 'Synth') following
Jang, Roshal, Pfenning, and Pientka (FSCD 2024, @arXiv:2402.01428@),
parameterized by an arbitrary intuitionistic adjoint 'ModeTheory':

  * Context merge and splitting ('CtxMerge', 'ctxMergeSym', 'ctxMergeAssoc',
    'ctxMergeInterchange'), insertion positions ('CtxInsert'), and
    weakening-gated hypothesis lookup ('HypIn').
  * Mode independence preservation ('checkIndependence', 'synthIndependence')
    and admissibility of weakening ('weakenCheck', 'weakenSynth'), substitution
    ('substCheck', 'substSynth', Theorem 10), and contraction ('contractCheck',
    'contractSynth').
  * Soundness and translation into the adjoint sequent calculus
    ('checkToSeq', 'synthToSeq', Theorem 13; 'verifToSeq' and
    'checkToSeqCutFree' via 'cutAdmissible', Theorem 14).
  * Call-by-value small-step operational semantics preserving types (subject
    reduction, Theorem 15), canonical forms ('ValCheck', Theorem 16), progress
    ('stepCheck', 'stepSynth', Theorem 17), and mode monotonicity / dead-code
    freedom ('StepNext' carries @ge m r@, Theorem 21), plus bounded multi-step
    evaluation ('evalCheckSteps').
  * Resource preservation invariants ('nonWeakHypMustSelect',
    'nonWeakCannotBeWeakened', 'nonContrMergeDisjoint') together with erasure
    to untyped de Bruijn syntax ('RawExp', 'eraseCheck', 'eraseSynth') and
    exact per-branch usage counting ('varBranchCounts').

See Note [Adjoint Natural Deduction and Resource Preservation].
-}
module Data.Logic.Adjoint.NatDed.Dependent (
    -- * Context merge, insertion, indexing, and hypothesis lookup
    CtxMerge (..),
    ctxMergeSym,
    ctxMergeNilL,
    ctxMergeNilR,
    ctxMergeSelf,
    ctxMergeGeL,
    ctxMergeGeR,
    ctxMergeGe,
    ctxMergeHasRule,
    MergeAssoc (..),
    ctxMergeAssoc,
    MergeInterchange (..),
    ctxMergeInterchange,
    CtxInsert (..),
    CtxIdx (..),
    MergeSide (..),
    HypIn (..),
    hypIndependence,

    -- * Bidirectional adjoint natural deduction (Jang et al. FSCD 2024, Fig. 2-3)
    NDKind (..),
    NDPhase (..),
    ND (..),
    Check,
    Synth,
    checkIndependence,
    synthIndependence,

    -- * Admissibility of weakening, substitution, and contraction (Theorem 10)
    weakenCheck,
    weakenSynth,
    substCheck,
    substSynth,
    contractCheck,
    contractSynth,

    -- * Translation to the adjoint sequent calculus (Theorems 13 and 14)
    mergeToDeriv,
    checkToSeq,
    synthToSeq,
    verifToSeq,
    checkToSeqCutFree,
    synthToSeqCutFree,

    -- * Call-by-value operational semantics, progress, and mode monotonicity (Theorems 15-17, 21)
    ValCheck,
    valToCheck,
    StepResult (..),
    SynthStepResult (..),
    stepCheck,
    stepSynth,
    EvalResult (..),
    evalCheckSteps,

    -- * Resource invariants, erased syntax, and branch usage counting
    nonWeakHypMustSelect,
    nonWeakCannotBeWeakened,
    nonContrMergeDisjoint,
    RawExp (..),
    renameRaw,
    eraseCheck,
    eraseSynth,
    varBranchCounts,

    -- * Concrete examples in LNL and Lax mode theories
    ndLinearId,
    ndLinearSwap,
    ndLnlBangIntro,
    ndLnlBangDerelict,
    ndLnlBangDup,
    ndLaxReturn,
    ndLaxJoin,
    ndSampleBetaRedex,
    ndSampleShiftRedex,
) where

import Data.Kind (Type)
import Data.List.Dependent ((++) (..))
import Data.Logic.Adjoint.Mode.Dependent (
    CtxGe (..),
    CtxHasRule (..),
    LNLGe (..),
    LNLHasRule (..),
    LNLMode (..),
    LaxGe (..),
    LaxHasRule (..),
    LaxMode (..),
    ModeAnn (..),
    ModeTheory (..),
    Perm (..),
    StructRule (..),
    ctxGeTrans,
    ctxHasRuleFromGe,
    permSym,
 )
import Data.Logic.Adjoint.Sequent.Dependent (
    CutFlag (..),
    Deriv (..),
    Form (..),
    WfForm (..),
    bangF (..),
    ctxWeaken,
    cutAdmissible,
    derivIndependence,
    idExpand,
    laxF (..),
 )
import Data.Nat.Dependent (Nat (..), eqNat (..), plus (..))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Void (Void, absurd)
import Prelude (Bool (..), Eq, Show)

{- Note [Adjoint Natural Deduction and Resource Preservation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module mechanizes bidirectional adjoint natural deduction over an
arbitrary intuitionistic adjoint mode theory @(M, >=, sigma)@, following:

  * Junyoung Jang, Sophia Roshal, Frank Pfenning, and Brigitte Pientka (2024),
    "Adjoint Natural Deduction", FSCD 2024 (extended version arXiv:2402.01428),
    Sections 2-5, Figures 2-3 (bidirectional typing), Theorem 10 (Substitution
    Property), Theorem 13 (From Natural Deduction to Sequent Calculus),
    Theorem 14 (Existence of Verifications), Theorems 15-17 (Preservation,
    Canonical Forms, Progress), and Theorems 19-21 (Freedom from Garbage,
    Strictness, Dead Code).
  * Klaas Pruiksma, William Chargin, Frank Pfenning, and Jason Reed (2018),
    "Adjoint Logic", CMU manuscript
    (https://www.cs.cmu.edu/~fp/papers/adjoint18b.pdf), Section 2 (sequent
    calculus @ADJ^E@, independence invariant, Theorems 3-5).

Key design choices for constructive totality and strict positivity:

  1. Context entries use 'ModeAnn' @mode (Form mode atom)@, matching
     "Data.Logic.Adjoint.Sequent.Dependent", so every GADT index is a bare
     variable or constructor without type-family calls in constructor fields.
  2. Context merging ('CtxMerge') encodes the partial merge @Delta1 ; Delta2@
     of Jang et al. (2024, Section 2, p. 4): entries may flow left ('CMLeft'),
     right ('CMRight'), or to both premises ('CMBoth') only when
     @SRContr in sigma(m)@. Weakening is localized to hypothesis lookup
     ('HypIn'), multiplicative unit ('ChkUnit'), downshift intro ('ChkDown'),
     and upshift elim ('SynForce').
  3. The flag 'NDKind' separates verifications ('VerifOnly': no annotation
     rule @<=/=>@ and atomic @=>/<=@, corresponding to long cut-free sequent
     proofs) from full bidirectional deductions ('FullND': unrestricted
     annotations carrying 'WfForm' witnesses, corresponding to derivations with
     cut that 'checkToSeqCutFree' eliminates via 'cutAdmissible').
  4. Small-step call-by-value evaluation ('stepCheck', 'stepSynth') acts
     directly on closed intrinsically-typed 'FullND' derivations using
     'substCheck', establishing subject reduction, canonical forms ('ValCheck'),
     progress, and mode monotonicity (every contracted redex carries @ge m r@
     showing its mode is above the result mode @r@) constructively.
  5. Resource invariants ('nonWeakHypMustSelect', 'nonWeakCannotBeWeakened',
     'nonContrMergeDisjoint') prove constructively that non-weakening variables
     cannot be dropped and non-contraction variables split strictly to one side
     of every merge, complemented by erasure to untyped de Bruijn terms
     ('RawExp', 'eraseCheck', 'varBranchCounts').
-}

-- ---------------------------------------------------------------------------
-- 1. Context merge, insertion, indexing, and hypothesis lookup
-- ---------------------------------------------------------------------------

{- | Inductive witness of the adjoint context merge @g1 ; g2 = g@
(Jang et al. 2024, Section 2, p. 4). Shared entries ('CMBoth') require
@SRContr in sigma(m)@.
-}
type CtxMerge ::
    forall (mode :: Type) (atom :: Type) ->
    (StructRule -> mode -> Type) ->
    [ModeAnn mode (Form mode atom)] ->
    [ModeAnn mode (Form mode atom)] ->
    [ModeAnn mode (Form mode atom)] ->
    Type
data CtxMerge mode atom hasRule g1 g2 g where
    CMNil :: CtxMerge mode atom hasRule '[] '[] '[]
    CMLeft ::
        CtxMerge mode atom hasRule g1 g2 g ->
        CtxMerge mode atom hasRule (MkModeAnn m a : g1) g2 (MkModeAnn m a : g)
    CMRight ::
        CtxMerge mode atom hasRule g1 g2 g ->
        CtxMerge mode atom hasRule g1 (MkModeAnn m a : g2) (MkModeAnn m a : g)
    CMBoth ::
        hasRule SRContr m ->
        CtxMerge mode atom hasRule g1 g2 g ->
        CtxMerge mode atom hasRule (MkModeAnn m a : g1) (MkModeAnn m a : g2) (MkModeAnn m a : g)

-- | Symmetry of context merge: @g1 ; g2 = g@ implies @g2 ; g1 = g@.
ctxMergeSym ::
    forall {mode :: Type} {atom :: Type} {hasRule :: StructRule -> mode -> Type} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]}.
    CtxMerge mode atom hasRule g1 g2 g ->
    CtxMerge mode atom hasRule g2 g1 g
ctxMergeSym CMNil = CMNil
ctxMergeSym (CMLeft m) = CMRight (ctxMergeSym m)
ctxMergeSym (CMRight m) = CMLeft (ctxMergeSym m)
ctxMergeSym (CMBoth hc m) = CMBoth hc (ctxMergeSym m)

-- | Empty left identity for context merge: @[] ; g = g@, witnessed from 'CtxGe'.
ctxMergeNilL ::
    forall {mode :: Type} {atom :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {r :: mode} {g :: [ModeAnn mode (Form mode atom)]}.
    CtxGe ge r g ->
    CtxMerge mode atom hasRule '[] g g
ctxMergeNilL CtxGeNil = CMNil
ctxMergeNilL (CtxGeCons _ rest) = CMRight (ctxMergeNilL rest)

-- | Empty right identity for context merge: @g ; [] = g@, witnessed from 'CtxGe'.
ctxMergeNilR ::
    forall {mode :: Type} {atom :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {r :: mode} {g :: [ModeAnn mode (Form mode atom)]}.
    CtxGe ge r g ->
    CtxMerge mode atom hasRule g '[] g
ctxMergeNilR CtxGeNil = CMNil
ctxMergeNilR (CtxGeCons _ rest) = CMLeft (ctxMergeNilR rest)

-- | Diagonal merge @g ; g = g@ when every entry in @g@ admits contraction.
ctxMergeSelf ::
    forall {mode :: Type} {atom :: Type} {hasRule :: StructRule -> mode -> Type} {g :: [ModeAnn mode (Form mode atom)]}.
    CtxHasRule hasRule SRContr g ->
    CtxMerge mode atom hasRule g g g
ctxMergeSelf CtxHasRuleNil = CMNil
ctxMergeSelf (CtxHasRuleCons hc rest) = CMBoth hc (ctxMergeSelf rest)

-- | Project independence onto the left branch of a context merge.
ctxMergeGeL ::
    forall {mode :: Type} {atom :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {r :: mode} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]}.
    CtxMerge mode atom hasRule g1 g2 g ->
    CtxGe ge r g ->
    CtxGe ge r g1
ctxMergeGeL CMNil CtxGeNil = CtxGeNil
ctxMergeGeL (CMLeft m) (CtxGeCons h rest) = CtxGeCons h (ctxMergeGeL m rest)
ctxMergeGeL (CMRight m) (CtxGeCons _ rest) = ctxMergeGeL m rest
ctxMergeGeL (CMBoth _ m) (CtxGeCons h rest) = CtxGeCons h (ctxMergeGeL m rest)

-- | Project independence onto the right branch of a context merge.
ctxMergeGeR ::
    forall {mode :: Type} {atom :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {r :: mode} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]}.
    CtxMerge mode atom hasRule g1 g2 g ->
    CtxGe ge r g ->
    CtxGe ge r g2
ctxMergeGeR m gge = ctxMergeGeL (ctxMergeSym m) gge

-- | Combine independence across a context merge.
ctxMergeGe ::
    forall {mode :: Type} {atom :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {r :: mode} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]}.
    CtxMerge mode atom hasRule g1 g2 g ->
    CtxGe ge r g1 ->
    CtxGe ge r g2 ->
    CtxGe ge r g
ctxMergeGe CMNil CtxGeNil CtxGeNil = CtxGeNil
ctxMergeGe (CMLeft m) (CtxGeCons h g1) g2 = CtxGeCons h (ctxMergeGe m g1 g2)
ctxMergeGe (CMRight m) g1 (CtxGeCons h g2) = CtxGeCons h (ctxMergeGe m g1 g2)
ctxMergeGe (CMBoth _ m) (CtxGeCons h g1) (CtxGeCons _ g2) = CtxGeCons h (ctxMergeGe m g1 g2)

-- | Combine structural permission witnesses across a context merge.
ctxMergeHasRule ::
    forall {mode :: Type} {atom :: Type} {hasRule :: StructRule -> mode -> Type} {r :: StructRule} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]}.
    CtxMerge mode atom hasRule g1 g2 g ->
    CtxHasRule hasRule r g1 ->
    CtxHasRule hasRule r g2 ->
    CtxHasRule hasRule r g
ctxMergeHasRule CMNil CtxHasRuleNil CtxHasRuleNil = CtxHasRuleNil
ctxMergeHasRule (CMLeft m) (CtxHasRuleCons h g1) g2 = CtxHasRuleCons h (ctxMergeHasRule m g1 g2)
ctxMergeHasRule (CMRight m) g1 (CtxHasRuleCons h g2) = CtxHasRuleCons h (ctxMergeHasRule m g1 g2)
ctxMergeHasRule (CMBoth _ m) (CtxHasRuleCons h g1) (CtxHasRuleCons _ g2) = CtxHasRuleCons h (ctxMergeHasRule m g1 g2)

-- | Result of reassociating @(g1 ; g2) ; g3 = gOut@ to @g1 ; (g2 ; g3) = gOut@.
type MergeAssoc ::
    forall (mode :: Type) (atom :: Type) ->
    (StructRule -> mode -> Type) ->
    [ModeAnn mode (Form mode atom)] ->
    [ModeAnn mode (Form mode atom)] ->
    [ModeAnn mode (Form mode atom)] ->
    [ModeAnn mode (Form mode atom)] ->
    Type
data MergeAssoc mode atom hasRule g1 g2 g3 gOut where
    MkMergeAssoc ::
        CtxMerge mode atom hasRule g2 g3 g23 ->
        CtxMerge mode atom hasRule g1 g23 gOut ->
        MergeAssoc mode atom hasRule g1 g2 g3 gOut

-- | Associativity of context merge: @(g1 ; g2) ; g3 = gOut@ yields @g1 ; (g2 ; g3) = gOut@.
ctxMergeAssoc ::
    forall {mode :: Type} {atom :: Type} {hasRule :: StructRule -> mode -> Type} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g12 :: [ModeAnn mode (Form mode atom)]} {g3 :: [ModeAnn mode (Form mode atom)]} {gOut :: [ModeAnn mode (Form mode atom)]}.
    CtxMerge mode atom hasRule g1 g2 g12 ->
    CtxMerge mode atom hasRule g12 g3 gOut ->
    MergeAssoc mode atom hasRule g1 g2 g3 gOut
ctxMergeAssoc CMNil CMNil = MkMergeAssoc CMNil CMNil
ctxMergeAssoc m12 (CMRight m3) =
    case ctxMergeAssoc m12 m3 of
        MkMergeAssoc m23 mOut -> MkMergeAssoc (CMRight m23) (CMRight mOut)
ctxMergeAssoc (CMLeft m12) (CMLeft mOut) =
    case ctxMergeAssoc m12 mOut of
        MkMergeAssoc m23 mAll -> MkMergeAssoc m23 (CMLeft mAll)
ctxMergeAssoc (CMRight m12) (CMLeft mOut) =
    case ctxMergeAssoc m12 mOut of
        MkMergeAssoc m23 mAll -> MkMergeAssoc (CMLeft m23) (CMRight mAll)
ctxMergeAssoc (CMBoth hc m12) (CMLeft mOut) =
    case ctxMergeAssoc m12 mOut of
        MkMergeAssoc m23 mAll -> MkMergeAssoc (CMLeft m23) (CMBoth hc mAll)
ctxMergeAssoc (CMLeft m12) (CMBoth hc mOut) =
    case ctxMergeAssoc m12 mOut of
        MkMergeAssoc m23 mAll -> MkMergeAssoc (CMRight m23) (CMBoth hc mAll)
ctxMergeAssoc (CMRight m12) (CMBoth hc mOut) =
    case ctxMergeAssoc m12 mOut of
        MkMergeAssoc m23 mAll -> MkMergeAssoc (CMBoth hc m23) (CMRight mAll)
ctxMergeAssoc (CMBoth hc m12) (CMBoth _ mOut) =
    case ctxMergeAssoc m12 mOut of
        MkMergeAssoc m23 mAll -> MkMergeAssoc (CMBoth hc m23) (CMBoth hc mAll)

-- | Result of rearranging @(g1 ; g2) ; (g3 ; g4) = gOut@ to @(g1 ; g3) ; (g2 ; g4) = gOut@.
type MergeInterchange ::
    forall (mode :: Type) (atom :: Type) ->
    (StructRule -> mode -> Type) ->
    [ModeAnn mode (Form mode atom)] ->
    [ModeAnn mode (Form mode atom)] ->
    [ModeAnn mode (Form mode atom)] ->
    [ModeAnn mode (Form mode atom)] ->
    [ModeAnn mode (Form mode atom)] ->
    Type
data MergeInterchange mode atom hasRule g1 g2 g3 g4 gOut where
    MkMergeInterchange ::
        CtxMerge mode atom hasRule g1 g3 g13 ->
        CtxMerge mode atom hasRule g2 g4 g24 ->
        CtxMerge mode atom hasRule g13 g24 gOut ->
        MergeInterchange mode atom hasRule g1 g2 g3 g4 gOut

-- | Four-way interchange for context merges.
ctxMergeInterchange ::
    forall {mode :: Type} {atom :: Type} {hasRule :: StructRule -> mode -> Type} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g12 :: [ModeAnn mode (Form mode atom)]} {g3 :: [ModeAnn mode (Form mode atom)]} {g4 :: [ModeAnn mode (Form mode atom)]} {g34 :: [ModeAnn mode (Form mode atom)]} {gOut :: [ModeAnn mode (Form mode atom)]}.
    CtxMerge mode atom hasRule g1 g2 g12 ->
    CtxMerge mode atom hasRule g3 g4 g34 ->
    CtxMerge mode atom hasRule g12 g34 gOut ->
    MergeInterchange mode atom hasRule g1 g2 g3 g4 gOut
ctxMergeInterchange m12 m34 mAll =
    case ctxMergeAssoc m12 mAll of
        MkMergeAssoc m2_34 m1_234 ->
            case ctxMergeAssoc m34 (ctxMergeSym m2_34) of
                MkMergeAssoc m42 m3_42 ->
                    case ctxMergeAssoc (ctxMergeSym m3_42) (ctxMergeSym m1_234) of
                        MkMergeAssoc m31 m42_31 ->
                            MkMergeInterchange (ctxMergeSym m31) (ctxMergeSym m42) (ctxMergeSym m42_31)

-- | Position inserting one entry @x@ into context @g@ to form @gWithX@.
type CtxInsert ::
    forall (mode :: Type) (atom :: Type) ->
    ModeAnn mode (Form mode atom) ->
    [ModeAnn mode (Form mode atom)] ->
    [ModeAnn mode (Form mode atom)] ->
    Type
data CtxInsert mode atom x g gWithX where
    CIHere :: CtxInsert mode atom x g (x : g)
    CIThere ::
        CtxInsert mode atom x g gWithX ->
        CtxInsert mode atom x (y : g) (y : gWithX)

-- | De Bruijn membership index pointing to an entry @x@ in context @g@.
type CtxIdx ::
    forall (mode :: Type) (atom :: Type) ->
    [ModeAnn mode (Form mode atom)] ->
    ModeAnn mode (Form mode atom) ->
    Type
data CtxIdx mode atom g x where
    IdxZ :: CtxIdx mode atom (x : g) x
    IdxS :: CtxIdx mode atom g x -> CtxIdx mode atom (y : g) x

-- | Strictly disjoint placement of a non-contraction variable across a merge.
type MergeSide ::
    forall (mode :: Type) (atom :: Type) ->
    [ModeAnn mode (Form mode atom)] ->
    [ModeAnn mode (Form mode atom)] ->
    ModeAnn mode (Form mode atom) ->
    Type
data MergeSide mode atom g1 g2 x where
    OnLeft :: CtxIdx mode atom g1 x -> MergeSide mode atom g1 g2 x
    OnRight :: CtxIdx mode atom g2 x -> MergeSide mode atom g1 g2 x

{- | Hypothesis lookup @Delta_W ; x : A_m |- x => A_m@ enforcing both
weakening ('SRWeak') and independence (@n >= m@) on every unused entry.
-}
type HypIn ::
    forall (mode :: Type) (atom :: Type) ->
    (mode -> mode -> Type) ->
    (StructRule -> mode -> Type) ->
    [ModeAnn mode (Form mode atom)] ->
    ModeAnn mode (Form mode atom) ->
    Type
data HypIn mode atom ge hasRule g x where
    HypHere ::
        CtxHasRule hasRule SRWeak g ->
        CtxGe ge m g ->
        HypIn mode atom ge hasRule (MkModeAnn m a : g) (MkModeAnn m a)
    HypThere ::
        hasRule SRWeak n ->
        ge n m ->
        HypIn mode atom ge hasRule g (MkModeAnn m a) ->
        HypIn mode atom ge hasRule (MkModeAnn n b : g) (MkModeAnn m a)

-- | Every hypothesis lookup satisfies context independence @g >= m@.
hypIndependence ::
    forall {mode :: Type} {atom :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {g :: [ModeAnn mode (Form mode atom)]} {m :: mode} {a :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    HypIn mode atom ge hasRule g (MkModeAnn m a) ->
    CtxGe ge m g
hypIndependence mt (HypHere _ gge) = CtxGeCons (mtRefl mt) gge
hypIndependence mt (HypThere _ gnm h) = CtxGeCons gnm (hypIndependence mt h)

-- ---------------------------------------------------------------------------
-- 2. Bidirectional adjoint natural deduction (Jang et al. FSCD 2024, Fig. 2-3)
-- ---------------------------------------------------------------------------

{- | Flag distinguishing verifications ('VerifOnly': no annotation rule @<=/=>@
and @=>/<=@ restricted to atoms) from full bidirectional deductions ('FullND').
-}
data NDKind
    = VerifOnly
    | FullND
    deriving (Eq, Show)

{- | Phase tag unifying checking derivations ('PCheck'), synthesis derivations
('PSynth'), and closed canonical values ('PVal') in a single strictly positive
inductive family 'ND'.
-}
data NDPhase
    = PCheck
    | PSynth
    | PVal
    deriving (Eq, Show)

{- | Unified bidirectional adjoint natural deduction family
(Jang et al. 2024, Figures 2-4): checking ('Check'), synthesis ('Synth'), and
closed canonical values ('ValCheck').
-}
type ND ::
    NDPhase ->
    NDKind ->
    forall (mode :: Type) ->
    (mode -> mode -> Type) ->
    (StructRule -> mode -> Type) ->
    forall (atom :: Type) ->
    [ModeAnn mode (Form mode atom)] ->
    ModeAnn mode (Form mode atom) ->
    Type
data ND ph nk mode ge hasRule atom g c where
    -- | Atomic synthesis-to-checking switch (@=>/<=@), valid in verifications.
    ChkSynAtom ::
        ND PSynth nk mode ge hasRule atom g (MkModeAnn m (FAtom m p)) ->
        ND PCheck nk mode ge hasRule atom g (MkModeAnn m (FAtom m p))
    -- | General synthesis-to-checking switch (@=>/<=@), valid in 'FullND'.
    ChkSyn ::
        WfForm ge a m ->
        ND PSynth FullND mode ge hasRule atom g (MkModeAnn m a) ->
        ND PCheck FullND mode ge hasRule atom g (MkModeAnn m a)
    -- | Linear/mode-uniform function introduction (@lolli I@): @\x. e@.
    ChkLam ::
        ND PCheck nk mode ge hasRule atom (MkModeAnn m a : g) (MkModeAnn m b) ->
        ND PCheck nk mode ge hasRule atom g (MkModeAnn m (FLolli m a b))
    -- | Additive product introduction (@& I@): @<e1, e2>@.
    ChkWith ::
        ND PCheck nk mode ge hasRule atom g (MkModeAnn m a) ->
        ND PCheck nk mode ge hasRule atom g (MkModeAnn m b) ->
        ND PCheck nk mode ge hasRule atom g (MkModeAnn m (FWith m a b))
    -- | Additive unit introduction (@Top I@): @<>@.
    ChkTop ::
        CtxGe ge m g ->
        ND PCheck nk mode ge hasRule atom g (MkModeAnn m (FTop m))
    -- | Upshift introduction (@up I@): @susp e@.
    ChkSusp ::
        ge m k ->
        CtxGe ge m g ->
        ND PCheck nk mode ge hasRule atom g (MkModeAnn k a) ->
        ND PCheck nk mode ge hasRule atom g (MkModeAnn m (FUp m k a))
    -- | Multiplicative tensor introduction (@* I@): @(e1, e2)@.
    ChkPair ::
        CtxMerge mode atom hasRule g1 g2 g ->
        ND PCheck nk mode ge hasRule atom g1 (MkModeAnn m a) ->
        ND PCheck nk mode ge hasRule atom g2 (MkModeAnn m b) ->
        ND PCheck nk mode ge hasRule atom g (MkModeAnn m (FTensor m a b))
    -- | Multiplicative tensor elimination (@* E@): @match s ((x1, x2) => e')@.
    ChkMatchPair ::
        CtxMerge mode atom hasRule g1 g2 g ->
        ND PSynth nk mode ge hasRule atom g1 (MkModeAnn m (FTensor m a b)) ->
        ge m r ->
        ND PCheck nk mode ge hasRule atom (MkModeAnn m a : MkModeAnn m b : g2) (MkModeAnn r c) ->
        ND PCheck nk mode ge hasRule atom g (MkModeAnn r c)
    -- | Multiplicative unit introduction (@1 I@): @()@.
    ChkUnit ::
        CtxHasRule hasRule SRWeak g ->
        CtxGe ge m g ->
        ND PCheck nk mode ge hasRule atom g (MkModeAnn m (FOne m))
    -- | Multiplicative unit elimination (@1 E@): @match s (() => e')@.
    ChkMatchUnit ::
        CtxMerge mode atom hasRule g1 g2 g ->
        ND PSynth nk mode ge hasRule atom g1 (MkModeAnn m (FOne m)) ->
        ge m r ->
        ND PCheck nk mode ge hasRule atom g2 (MkModeAnn r c) ->
        ND PCheck nk mode ge hasRule atom g (MkModeAnn r c)
    -- | Additive sum left injection (@+ I1@): @inl e@.
    ChkInl ::
        ND PCheck nk mode ge hasRule atom g (MkModeAnn m a) ->
        ND PCheck nk mode ge hasRule atom g (MkModeAnn m (FPlus m a b))
    -- | Additive sum right injection (@+ I2@): @inr e@.
    ChkInr ::
        ND PCheck nk mode ge hasRule atom g (MkModeAnn m b) ->
        ND PCheck nk mode ge hasRule atom g (MkModeAnn m (FPlus m a b))
    -- | Additive sum elimination (@+ E@): @match s (inl x => e1 | inr y => e2)@.
    ChkMatchPlus ::
        CtxMerge mode atom hasRule g1 g2 g ->
        ND PSynth nk mode ge hasRule atom g1 (MkModeAnn m (FPlus m a b)) ->
        ge m r ->
        ND PCheck nk mode ge hasRule atom (MkModeAnn m a : g2) (MkModeAnn r c) ->
        ND PCheck nk mode ge hasRule atom (MkModeAnn m b : g2) (MkModeAnn r c) ->
        ND PCheck nk mode ge hasRule atom g (MkModeAnn r c)
    -- | Additive falsehood elimination (@0 E@): @abort s@.
    ChkAbort ::
        CtxMerge mode atom hasRule g1 g2 g ->
        ND PSynth nk mode ge hasRule atom g1 (MkModeAnn m (FZero m)) ->
        ge m r ->
        CtxGe ge r g2 ->
        ND PCheck nk mode ge hasRule atom g (MkModeAnn r c)
    -- | Downshift introduction (@down I@): @down e@.
    ChkDown ::
        CtxMerge mode atom hasRule gW g' g ->
        CtxHasRule hasRule SRWeak gW ->
        CtxGe ge k gW ->
        ge m k ->
        ND PCheck nk mode ge hasRule atom g' (MkModeAnn m a) ->
        ND PCheck nk mode ge hasRule atom g (MkModeAnn k (FDown m k a))
    -- | Downshift elimination (@down E@): @match s (down x => e')@.
    ChkMatchDown ::
        CtxMerge mode atom hasRule g1 g2 g ->
        ND PSynth nk mode ge hasRule atom g1 (MkModeAnn k (FDown m k a)) ->
        ge m k ->
        ge k r ->
        ND PCheck nk mode ge hasRule atom (MkModeAnn m a : g2) (MkModeAnn r c) ->
        ND PCheck nk mode ge hasRule atom g (MkModeAnn r c)
    -- | Variable hypothesis rule (@hyp@): @Delta_W ; x : A_m |- x => A_m@.
    SynVar ::
        HypIn mode atom ge hasRule g c ->
        ND PSynth nk mode ge hasRule atom g c
    -- | Type annotation rule (@<=/=>@), valid in 'FullND' (corresponds to cut).
    SynAnn ::
        WfForm ge a m ->
        ND PCheck FullND mode ge hasRule atom g (MkModeAnn m a) ->
        ND PSynth FullND mode ge hasRule atom g (MkModeAnn m a)
    -- | Function elimination (@lolli E@): @s e@.
    SynApp ::
        CtxMerge mode atom hasRule g1 g2 g ->
        ND PSynth nk mode ge hasRule atom g1 (MkModeAnn m (FLolli m a b)) ->
        ND PCheck nk mode ge hasRule atom g2 (MkModeAnn m a) ->
        ND PSynth nk mode ge hasRule atom g (MkModeAnn m b)
    -- | Additive product first projection (@& E1@): @s.fst@.
    SynFst ::
        ND PSynth nk mode ge hasRule atom g (MkModeAnn m (FWith m a b)) ->
        ND PSynth nk mode ge hasRule atom g (MkModeAnn m a)
    -- | Additive product second projection (@& E2@): @s.snd@.
    SynSnd ::
        ND PSynth nk mode ge hasRule atom g (MkModeAnn m (FWith m a b)) ->
        ND PSynth nk mode ge hasRule atom g (MkModeAnn m b)
    -- | Upshift elimination (@up E@): @force s@.
    SynForce ::
        CtxMerge mode atom hasRule gW g' g ->
        CtxHasRule hasRule SRWeak gW ->
        CtxGe ge k gW ->
        ge m k ->
        ND PSynth nk mode ge hasRule atom g' (MkModeAnn m (FUp m k a)) ->
        ND PSynth nk mode ge hasRule atom g (MkModeAnn k a)
    -- | Canonical lambda value.
    VLam ::
        ND PCheck FullND mode ge hasRule atom '[MkModeAnn m a] (MkModeAnn m b) ->
        ND PVal FullND mode ge hasRule atom '[] (MkModeAnn m (FLolli m a b))
    -- | Canonical lazy additive pair value.
    VWith ::
        ND PCheck FullND mode ge hasRule atom '[] (MkModeAnn m a) ->
        ND PCheck FullND mode ge hasRule atom '[] (MkModeAnn m b) ->
        ND PVal FullND mode ge hasRule atom '[] (MkModeAnn m (FWith m a b))
    -- | Canonical additive unit value.
    VTop :: ND PVal FullND mode ge hasRule atom '[] (MkModeAnn m (FTop m))
    -- | Canonical suspended computation value.
    VSusp ::
        ge m k ->
        ND PCheck FullND mode ge hasRule atom '[] (MkModeAnn k a) ->
        ND PVal FullND mode ge hasRule atom '[] (MkModeAnn m (FUp m k a))
    -- | Canonical eager tensor pair value.
    VPair ::
        ND PVal FullND mode ge hasRule atom '[] (MkModeAnn m a) ->
        ND PVal FullND mode ge hasRule atom '[] (MkModeAnn m b) ->
        ND PVal FullND mode ge hasRule atom '[] (MkModeAnn m (FTensor m a b))
    -- | Canonical multiplicative unit value.
    VUnit :: ND PVal FullND mode ge hasRule atom '[] (MkModeAnn m (FOne m))
    -- | Canonical left sum value.
    VInl ::
        ND PVal FullND mode ge hasRule atom '[] (MkModeAnn m a) ->
        ND PVal FullND mode ge hasRule atom '[] (MkModeAnn m (FPlus m a b))
    -- | Canonical right sum value.
    VInr ::
        ND PVal FullND mode ge hasRule atom '[] (MkModeAnn m b) ->
        ND PVal FullND mode ge hasRule atom '[] (MkModeAnn m (FPlus m a b))
    -- | Canonical eager downshift value.
    VDown ::
        ge m k ->
        ND PVal FullND mode ge hasRule atom '[] (MkModeAnn m a) ->
        ND PVal FullND mode ge hasRule atom '[] (MkModeAnn k (FDown m k a))

{- | Checking judgment @Delta |- e <= A_m@ of bidirectional adjoint natural
deduction (Jang et al. 2024, Figure 3).
-}
type Check nk mode ge hasRule atom g c = ND PCheck nk mode ge hasRule atom g c

{- | Synthesis judgment @Delta |- s => A_m@ of bidirectional adjoint natural
deduction (Jang et al. 2024, Figure 3).
-}
type Synth nk mode ge hasRule atom g c = ND PSynth nk mode ge hasRule atom g c

{- | Canonical closed values of 'Check' (Jang et al. 2024, Figure 4 and
Theorem 16, Canonical Forms). Negative connectives (@lolli@, @&@, @Top@, @up@)
are lazy; positive connectives (@*@, @1@, @+@, @down@) evaluate subvalues.
-}
type ValCheck mode ge hasRule atom c = ND PVal FullND mode ge hasRule atom '[] c

-- | Every checking derivation preserves mode independence: @Delta |- e <= A_m@ implies @Delta >= m@.
checkIndependence ::
    forall {nk :: NDKind} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {g :: [ModeAnn mode (Form mode atom)]} {m :: mode} {a :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    Check nk mode ge hasRule atom g (MkModeAnn m a) ->
    CtxGe ge m g
checkIndependence mt (ChkSynAtom s) = synthIndependence mt s
checkIndependence mt (ChkSyn _ s) = synthIndependence mt s
checkIndependence mt (ChkLam e) =
    case checkIndependence mt e of
        CtxGeCons _ rest -> rest
checkIndependence mt (ChkWith e1 _) = checkIndependence mt e1
checkIndependence _ (ChkTop gge) = gge
checkIndependence _ (ChkSusp _ gge _) = gge
checkIndependence mt (ChkPair merge e1 e2) =
    ctxMergeGe merge (checkIndependence mt e1) (checkIndependence mt e2)
checkIndependence mt (ChkMatchPair merge s gmr e') =
    case checkIndependence mt e' of
        CtxGeCons _ (CtxGeCons _ g2ge) ->
            ctxMergeGe merge (ctxGeTrans mt (synthIndependence mt s) gmr) g2ge
checkIndependence _ (ChkUnit _ gge) = gge
checkIndependence mt (ChkMatchUnit merge s gmr e') =
    ctxMergeGe merge (ctxGeTrans mt (synthIndependence mt s) gmr) (checkIndependence mt e')
checkIndependence mt (ChkInl e) = checkIndependence mt e
checkIndependence mt (ChkInr e) = checkIndependence mt e
checkIndependence mt (ChkMatchPlus merge s gmr e1 _) =
    case checkIndependence mt e1 of
        CtxGeCons _ g2ge ->
            ctxMergeGe merge (ctxGeTrans mt (synthIndependence mt s) gmr) g2ge
checkIndependence mt (ChkAbort merge s gmr g2ge) =
    ctxMergeGe merge (ctxGeTrans mt (synthIndependence mt s) gmr) g2ge
checkIndependence mt (ChkDown merge _ gWge gmk e) =
    ctxMergeGe merge gWge (ctxGeTrans mt (checkIndependence mt e) gmk)
checkIndependence mt (ChkMatchDown merge s _ gkr e') =
    case checkIndependence mt e' of
        CtxGeCons _ g2ge ->
            ctxMergeGe merge (ctxGeTrans mt (synthIndependence mt s) gkr) g2ge

-- | Every synthesis derivation preserves mode independence: @Delta |- s => A_m@ implies @Delta >= m@.
synthIndependence ::
    forall {nk :: NDKind} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {g :: [ModeAnn mode (Form mode atom)]} {m :: mode} {a :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    Synth nk mode ge hasRule atom g (MkModeAnn m a) ->
    CtxGe ge m g
synthIndependence mt (SynVar h) = hypIndependence mt h
synthIndependence mt (SynAnn _ e) = checkIndependence mt e
synthIndependence mt (SynApp merge s e) =
    ctxMergeGe merge (synthIndependence mt s) (checkIndependence mt e)
synthIndependence mt (SynFst s) = synthIndependence mt s
synthIndependence mt (SynSnd s) = synthIndependence mt s
synthIndependence mt (SynForce merge _ gWge gmk s) =
    ctxMergeGe merge gWge (ctxGeTrans mt (synthIndependence mt s) gmk)

-- ---------------------------------------------------------------------------
-- 3. Admissibility of weakening, substitution, and contraction (Theorem 10)
-- ---------------------------------------------------------------------------

-- | Merge a weakening-eligible context @gW >= m@ into a hypothesis lookup.
weakenMergeHyp ::
    forall {mode :: Type} {atom :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {gW :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]} {gOut :: [ModeAnn mode (Form mode atom)]} {m :: mode} {a :: Form mode atom}.
    CtxMerge mode atom hasRule gW g gOut ->
    CtxHasRule hasRule SRWeak gW ->
    CtxGe ge m gW ->
    HypIn mode atom ge hasRule g (MkModeAnn m a) ->
    HypIn mode atom ge hasRule gOut (MkModeAnn m a)
weakenMergeHyp CMNil _ _ h = case h of {}
weakenMergeHyp (CMLeft merge) (CtxHasRuleCons hw restW) (CtxGeCons gnm restGe) h =
    HypThere hw gnm (weakenMergeHyp merge restW restGe h)
weakenMergeHyp (CMRight merge) hasW gWge (HypHere tailW tailGe) =
    HypHere (ctxMergeHasRule merge hasW tailW) (ctxMergeGe merge gWge tailGe)
weakenMergeHyp (CMRight merge) hasW gWge (HypThere hw gnm h) =
    HypThere hw gnm (weakenMergeHyp merge hasW gWge h)
weakenMergeHyp (CMBoth _ merge) (CtxHasRuleCons _ restW) (CtxGeCons _ restGe) (HypHere tailW tailGe) =
    HypHere (ctxMergeHasRule merge restW tailW) (ctxMergeGe merge restGe tailGe)
weakenMergeHyp (CMBoth _ merge) (CtxHasRuleCons _ restW) (CtxGeCons _ restGe) (HypThere hw gnm h) =
    HypThere hw gnm (weakenMergeHyp merge restW restGe h)

-- | Admissibility of weakening for checking derivations (Jang et al. 2024, Theorem 1).
weakenCheck ::
    forall {nk :: NDKind} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {gW :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]} {gOut :: [ModeAnn mode (Form mode atom)]} {mc :: mode} {c :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    CtxMerge mode atom hasRule gW g gOut ->
    CtxHasRule hasRule SRWeak gW ->
    CtxGe ge mc gW ->
    Check nk mode ge hasRule atom g (MkModeAnn mc c) ->
    Check nk mode ge hasRule atom gOut (MkModeAnn mc c)
weakenCheck mt merge hasW gWge (ChkSynAtom s) =
    ChkSynAtom (weakenSynth mt merge hasW gWge s)
weakenCheck mt merge hasW gWge (ChkSyn wa s) =
    ChkSyn wa (weakenSynth mt merge hasW gWge s)
weakenCheck mt merge hasW gWge (ChkLam e) =
    ChkLam (weakenCheck mt (CMRight merge) hasW gWge e)
weakenCheck mt merge hasW gWge (ChkWith e1 e2) =
    ChkWith (weakenCheck mt merge hasW gWge e1) (weakenCheck mt merge hasW gWge e2)
weakenCheck _ merge _ gWge (ChkTop gge) =
    ChkTop (ctxMergeGe merge gWge gge)
weakenCheck mt merge hasW gWge (ChkSusp gmk gge e) =
    ChkSusp
        gmk
        (ctxMergeGe merge gWge gge)
        (weakenCheck mt merge hasW (ctxGeTrans mt gWge gmk) e)
weakenCheck mt merge hasW gWge (ChkPair m12 e1 e2) =
    case ctxMergeAssoc (ctxMergeSym m12) (ctxMergeSym merge) of
        MkMergeAssoc m1W m2_1W ->
            ChkPair (ctxMergeSym m2_1W) (weakenCheck mt (ctxMergeSym m1W) hasW gWge e1) e2
weakenCheck mt merge hasW gWge (ChkMatchPair m12 s gmr e') =
    case ctxMergeAssoc m12 (ctxMergeSym merge) of
        MkMergeAssoc m2W m1_2W ->
            ChkMatchPair
                m1_2W
                s
                gmr
                (weakenCheck mt (CMRight (CMRight (ctxMergeSym m2W))) hasW gWge e')
weakenCheck _ merge hasW gWge (ChkUnit gW' gge) =
    ChkUnit (ctxMergeHasRule merge hasW gW') (ctxMergeGe merge gWge gge)
weakenCheck mt merge hasW gWge (ChkMatchUnit m12 s gmr e') =
    case ctxMergeAssoc m12 (ctxMergeSym merge) of
        MkMergeAssoc m2W m1_2W ->
            ChkMatchUnit m1_2W s gmr (weakenCheck mt (ctxMergeSym m2W) hasW gWge e')
weakenCheck mt merge hasW gWge (ChkInl e) =
    ChkInl (weakenCheck mt merge hasW gWge e)
weakenCheck mt merge hasW gWge (ChkInr e) =
    ChkInr (weakenCheck mt merge hasW gWge e)
weakenCheck mt merge hasW gWge (ChkMatchPlus m12 s gmr e1 e2) =
    case ctxMergeAssoc m12 (ctxMergeSym merge) of
        MkMergeAssoc m2W m1_2W ->
            ChkMatchPlus
                m1_2W
                s
                gmr
                (weakenCheck mt (CMRight (ctxMergeSym m2W)) hasW gWge e1)
                (weakenCheck mt (CMRight (ctxMergeSym m2W)) hasW gWge e2)
weakenCheck _ merge _ gWge (ChkAbort m12 s gmr g2ge) =
    case ctxMergeAssoc m12 (ctxMergeSym merge) of
        MkMergeAssoc m2W m1_2W ->
            ChkAbort m1_2W s gmr (ctxMergeGe (ctxMergeSym m2W) gWge g2ge)
weakenCheck _ merge hasW gWge (ChkDown m12 hasW0 gW0ge gmk e) =
    case ctxMergeAssoc (ctxMergeSym m12) (ctxMergeSym merge) of
        MkMergeAssoc mWW m'_WW ->
            ChkDown
                (ctxMergeSym m'_WW)
                (ctxMergeHasRule mWW hasW0 hasW)
                (ctxMergeGe mWW gW0ge gWge)
                gmk
                e
weakenCheck mt merge hasW gWge (ChkMatchDown m12 s gmk gkr e') =
    case ctxMergeAssoc m12 (ctxMergeSym merge) of
        MkMergeAssoc m2W m1_2W ->
            ChkMatchDown m1_2W s gmk gkr (weakenCheck mt (CMRight (ctxMergeSym m2W)) hasW gWge e')

-- | Admissibility of weakening for synthesis derivations.
weakenSynth ::
    forall {nk :: NDKind} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {gW :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]} {gOut :: [ModeAnn mode (Form mode atom)]} {mc :: mode} {c :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    CtxMerge mode atom hasRule gW g gOut ->
    CtxHasRule hasRule SRWeak gW ->
    CtxGe ge mc gW ->
    Synth nk mode ge hasRule atom g (MkModeAnn mc c) ->
    Synth nk mode ge hasRule atom gOut (MkModeAnn mc c)
weakenSynth _ merge hasW gWge (SynVar h) =
    SynVar (weakenMergeHyp merge hasW gWge h)
weakenSynth mt merge hasW gWge (SynAnn wa e) =
    SynAnn wa (weakenCheck mt merge hasW gWge e)
weakenSynth mt merge hasW gWge (SynApp m12 s e) =
    case ctxMergeAssoc (ctxMergeSym m12) (ctxMergeSym merge) of
        MkMergeAssoc m1W m2_1W ->
            SynApp (ctxMergeSym m2_1W) (weakenSynth mt (ctxMergeSym m1W) hasW gWge s) e
weakenSynth mt merge hasW gWge (SynFst s) =
    SynFst (weakenSynth mt merge hasW gWge s)
weakenSynth mt merge hasW gWge (SynSnd s) =
    SynSnd (weakenSynth mt merge hasW gWge s)
weakenSynth _ merge hasW gWge (SynForce m12 hasW0 gW0ge gmk s) =
    case ctxMergeAssoc (ctxMergeSym m12) (ctxMergeSym merge) of
        MkMergeAssoc mWW m'_WW ->
            SynForce
                (ctxMergeSym m'_WW)
                (ctxMergeHasRule mWW hasW0 hasW)
                (ctxMergeGe mWW gW0ge gWge)
                gmk
                s

-- | Result of splitting an inserted entry @x@ across a context merge @h1 ; h2 = gWithX@.
type SplitMergeIns ::
    forall (mode :: Type) (atom :: Type) ->
    (StructRule -> mode -> Type) ->
    ModeAnn mode (Form mode atom) ->
    [ModeAnn mode (Form mode atom)] ->
    [ModeAnn mode (Form mode atom)] ->
    [ModeAnn mode (Form mode atom)] ->
    Type
data SplitMergeIns mode atom hasRule x h1 h2 g where
    SMILeft ::
        CtxInsert mode atom x h1' h1 ->
        CtxMerge mode atom hasRule h1' h2 g ->
        SplitMergeIns mode atom hasRule x h1 h2 g
    SMIRight ::
        CtxInsert mode atom x h2' h2 ->
        CtxMerge mode atom hasRule h1 h2' g ->
        SplitMergeIns mode atom hasRule x h1 h2 g
    SMIBoth ::
        hasRule SRContr m ->
        CtxInsert mode atom (MkModeAnn m a) h1' h1 ->
        CtxInsert mode atom (MkModeAnn m a) h2' h2 ->
        CtxMerge mode atom hasRule h1' h2' g ->
        SplitMergeIns mode atom hasRule (MkModeAnn m a) h1 h2 g

-- | Route an inserted entry @x@ through a context merge @h1 ; h2 = gWithX@.
splitMergeIns ::
    forall {mode :: Type} {atom :: Type} {hasRule :: StructRule -> mode -> Type} {x :: ModeAnn mode (Form mode atom)} {g :: [ModeAnn mode (Form mode atom)]} {gWithX :: [ModeAnn mode (Form mode atom)]} {h1 :: [ModeAnn mode (Form mode atom)]} {h2 :: [ModeAnn mode (Form mode atom)]}.
    CtxInsert mode atom x g gWithX ->
    CtxMerge mode atom hasRule h1 h2 gWithX ->
    SplitMergeIns mode atom hasRule x h1 h2 g
splitMergeIns CIHere (CMLeft m) = SMILeft CIHere m
splitMergeIns CIHere (CMRight m) = SMIRight CIHere m
splitMergeIns CIHere (CMBoth hc m) = SMIBoth hc CIHere CIHere m
splitMergeIns (CIThere ins) (CMLeft m) =
    case splitMergeIns ins m of
        SMILeft ins1 m' -> SMILeft (CIThere ins1) (CMLeft m')
        SMIRight ins2 m' -> SMIRight ins2 (CMLeft m')
        SMIBoth hc ins1 ins2 m' -> SMIBoth hc (CIThere ins1) ins2 (CMLeft m')
splitMergeIns (CIThere ins) (CMRight m) =
    case splitMergeIns ins m of
        SMILeft ins1 m' -> SMILeft ins1 (CMRight m')
        SMIRight ins2 m' -> SMIRight (CIThere ins2) (CMRight m')
        SMIBoth hc ins1 ins2 m' -> SMIBoth hc ins1 (CIThere ins2) (CMRight m')
splitMergeIns (CIThere ins) (CMBoth hc m) =
    case splitMergeIns ins m of
        SMILeft ins1 m' -> SMILeft (CIThere ins1) (CMBoth hc m')
        SMIRight ins2 m' -> SMIRight (CIThere ins2) (CMBoth hc m')
        SMIBoth hcX ins1 ins2 m' -> SMIBoth hcX (CIThere ins1) (CIThere ins2) (CMBoth hc m')

-- | Remove an inserted entry from a 'CtxGe' witness.
extractInsertGe ::
    forall {mode :: Type} {atom :: Type} {ge :: mode -> mode -> Type} {m :: mode} {a :: Form mode atom} {r :: mode} {g :: [ModeAnn mode (Form mode atom)]} {gWithX :: [ModeAnn mode (Form mode atom)]}.
    CtxInsert mode atom (MkModeAnn m a) g gWithX ->
    CtxGe ge r gWithX ->
    (ge m r, CtxGe ge r g)
extractInsertGe CIHere (CtxGeCons gmr rest) = (gmr, rest)
extractInsertGe (CIThere ins) (CtxGeCons gyr rest) =
    case extractInsertGe ins rest of
        (gmr, rest') -> (gmr, CtxGeCons gyr rest')

-- | Remove an inserted entry from a 'CtxHasRule' witness.
extractInsertHasRule ::
    forall {mode :: Type} {atom :: Type} {hasRule :: StructRule -> mode -> Type} {m :: mode} {a :: Form mode atom} {r :: StructRule} {g :: [ModeAnn mode (Form mode atom)]} {gWithX :: [ModeAnn mode (Form mode atom)]}.
    CtxInsert mode atom (MkModeAnn m a) g gWithX ->
    CtxHasRule hasRule r gWithX ->
    (hasRule r m, CtxHasRule hasRule r g)
extractInsertHasRule CIHere (CtxHasRuleCons h rest) = (h, rest)
extractInsertHasRule (CIThere ins) (CtxHasRuleCons hy rest) =
    case extractInsertHasRule ins rest of
        (h, rest') -> (h, CtxHasRuleCons hy rest')

-- | Classification of an inserted entry @MkModeAnn m a@ relative to a hypothesis lookup @HypIn@.
type SplitHypIns ::
    forall (mode :: Type) (atom :: Type) ->
    (mode -> mode -> Type) ->
    (StructRule -> mode -> Type) ->
    mode ->
    Form mode atom ->
    [ModeAnn mode (Form mode atom)] ->
    mode ->
    Form mode atom ->
    Type
data SplitHypIns mode atom ge hasRule m a g mc c where
    SHHit ::
        CtxHasRule hasRule SRWeak g ->
        CtxGe ge m g ->
        SplitHypIns mode atom ge hasRule m a g m a
    SHMiss ::
        hasRule SRWeak m ->
        ge m mc ->
        HypIn mode atom ge hasRule g (MkModeAnn mc c) ->
        SplitHypIns mode atom ge hasRule m a g mc c

-- | Split an inserted entry @MkModeAnn m a@ against a hypothesis lookup @HypIn gWithX (MkModeAnn mc c)@.
splitHypIns ::
    forall {mode :: Type} {atom :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {m :: mode} {a :: Form mode atom} {g :: [ModeAnn mode (Form mode atom)]} {gWithX :: [ModeAnn mode (Form mode atom)]} {mc :: mode} {c :: Form mode atom}.
    CtxInsert mode atom (MkModeAnn m a) g gWithX ->
    HypIn mode atom ge hasRule gWithX (MkModeAnn mc c) ->
    SplitHypIns mode atom ge hasRule m a g mc c
splitHypIns CIHere (HypHere tailW tailGe) = SHHit tailW tailGe
splitHypIns CIHere (HypThere hw gmc h) = SHMiss hw gmc h
splitHypIns (CIThere ins) (HypHere tailW tailGe) =
    case extractInsertHasRule ins tailW of
        (hwM, tailW') ->
            case extractInsertGe ins tailGe of
                (gmc, tailGe') -> SHMiss hwM gmc (HypHere tailW' tailGe')
splitHypIns (CIThere ins) (HypThere hwY gYC hRest) =
    case splitHypIns ins hRest of
        SHHit tailW tailGe -> SHHit (CtxHasRuleCons hwY tailW) (CtxGeCons gYC tailGe)
        SHMiss hwM gmc hRest' -> SHMiss hwM gmc (HypThere hwY gYC hRest')

-- | Substitute a synthesizing term @s => A_m@ into a hypothesis lookup.
substHyp ::
    forall {nk :: NDKind} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g2x :: [ModeAnn mode (Form mode atom)]} {gOut :: [ModeAnn mode (Form mode atom)]} {m :: mode} {a :: Form mode atom} {mc :: mode} {c :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    Synth nk mode ge hasRule atom g1 (MkModeAnn m a) ->
    CtxInsert mode atom (MkModeAnn m a) g2 g2x ->
    CtxMerge mode atom hasRule g1 g2 gOut ->
    HypIn mode atom ge hasRule g2x (MkModeAnn mc c) ->
    Synth nk mode ge hasRule atom gOut (MkModeAnn mc c)
substHyp mt s ins merge h =
    case splitHypIns ins h of
        SHHit g2W g2Ge ->
            weakenSynth mt (ctxMergeSym merge) g2W g2Ge s
        SHMiss hwX gmc h' ->
            let g1GeM = synthIndependence mt s
                g1W = ctxHasRuleFromGe mt g1GeM hwX
                g1GeC = ctxGeTrans mt g1GeM gmc
             in SynVar (weakenMergeHyp merge g1W g1GeC h')

{- | Substitution admissibility for checking derivations
(Jang et al. 2024, Theorem 10, @subst/<=@). Uses mode monotonicity to
propagate both weakening and contraction permissions across @g1 >= m@.
-}
substCheck ::
    forall {nk :: NDKind} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g2x :: [ModeAnn mode (Form mode atom)]} {gOut :: [ModeAnn mode (Form mode atom)]} {m :: mode} {a :: Form mode atom} {mc :: mode} {c :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    Synth nk mode ge hasRule atom g1 (MkModeAnn m a) ->
    CtxInsert mode atom (MkModeAnn m a) g2 g2x ->
    CtxMerge mode atom hasRule g1 g2 gOut ->
    Check nk mode ge hasRule atom g2x (MkModeAnn mc c) ->
    Check nk mode ge hasRule atom gOut (MkModeAnn mc c)
substCheck mt s ins merge (ChkSynAtom syn) =
    ChkSynAtom (substSynth mt s ins merge syn)
substCheck mt s ins merge (ChkSyn wa syn) =
    ChkSyn wa (substSynth mt s ins merge syn)
substCheck mt s ins merge (ChkLam e) =
    ChkLam (substCheck mt s (CIThere ins) (CMRight merge) e)
substCheck mt s ins merge (ChkWith e1 e2) =
    ChkWith (substCheck mt s ins merge e1) (substCheck mt s ins merge e2)
substCheck mt s ins merge (ChkTop gge) =
    case extractInsertGe ins gge of
        (gmc, g2ge) ->
            ChkTop (ctxMergeGe merge (ctxGeTrans mt (synthIndependence mt s) gmc) g2ge)
substCheck mt s ins merge (ChkSusp gmk gge e) =
    case extractInsertGe ins gge of
        (gmm, g2ge) ->
            ChkSusp
                gmk
                (ctxMergeGe merge (ctxGeTrans mt (synthIndependence mt s) gmm) g2ge)
                (substCheck mt s ins merge e)
substCheck mt s ins merge (ChkPair m12 e1 e2) =
    case splitMergeIns ins m12 of
        SMILeft ins1 m12' ->
            case ctxMergeAssoc (ctxMergeSym m12') (ctxMergeSym merge) of
                MkMergeAssoc m1s mOut ->
                    ChkPair (ctxMergeSym mOut) (substCheck mt s ins1 (ctxMergeSym m1s) e1) e2
        SMIRight ins2 m12' ->
            case ctxMergeAssoc m12' (ctxMergeSym merge) of
                MkMergeAssoc m2s mOut ->
                    ChkPair mOut e1 (substCheck mt s ins2 (ctxMergeSym m2s) e2)
        SMIBoth hc ins1 ins2 m12' ->
            let g1C = ctxHasRuleFromGe mt (synthIndependence mt s) hc
             in case ctxMergeInterchange (ctxMergeSelf g1C) m12' merge of
                    MkMergeInterchange m1s m2s mOut ->
                        ChkPair mOut (substCheck mt s ins1 m1s e1) (substCheck mt s ins2 m2s e2)
substCheck mt s ins merge (ChkMatchPair m12 scrut gmr e') =
    case splitMergeIns ins m12 of
        SMILeft ins1 m12' ->
            case ctxMergeAssoc (ctxMergeSym m12') (ctxMergeSym merge) of
                MkMergeAssoc m1s mOut ->
                    ChkMatchPair (ctxMergeSym mOut) (substSynth mt s ins1 (ctxMergeSym m1s) scrut) gmr e'
        SMIRight ins2 m12' ->
            case ctxMergeAssoc m12' (ctxMergeSym merge) of
                MkMergeAssoc m2s mOut ->
                    ChkMatchPair
                        mOut
                        scrut
                        gmr
                        (substCheck mt s (CIThere (CIThere ins2)) (CMRight (CMRight (ctxMergeSym m2s))) e')
        SMIBoth hc ins1 ins2 m12' ->
            let g1C = ctxHasRuleFromGe mt (synthIndependence mt s) hc
             in case ctxMergeInterchange (ctxMergeSelf g1C) m12' merge of
                    MkMergeInterchange m1s m2s mOut ->
                        ChkMatchPair
                            mOut
                            (substSynth mt s ins1 m1s scrut)
                            gmr
                            (substCheck mt s (CIThere (CIThere ins2)) (CMRight (CMRight m2s)) e')
substCheck mt s ins merge (ChkUnit gW gge) =
    case extractInsertHasRule ins gW of
        (hwM, g2W) ->
            case extractInsertGe ins gge of
                (gmc, g2ge) ->
                    let g1GeM = synthIndependence mt s
                        g1W = ctxHasRuleFromGe mt g1GeM hwM
                        g1GeC = ctxGeTrans mt g1GeM gmc
                     in ChkUnit (ctxMergeHasRule merge g1W g2W) (ctxMergeGe merge g1GeC g2ge)
substCheck mt s ins merge (ChkMatchUnit m12 scrut gmr e') =
    case splitMergeIns ins m12 of
        SMILeft ins1 m12' ->
            case ctxMergeAssoc (ctxMergeSym m12') (ctxMergeSym merge) of
                MkMergeAssoc m1s mOut ->
                    ChkMatchUnit (ctxMergeSym mOut) (substSynth mt s ins1 (ctxMergeSym m1s) scrut) gmr e'
        SMIRight ins2 m12' ->
            case ctxMergeAssoc m12' (ctxMergeSym merge) of
                MkMergeAssoc m2s mOut ->
                    ChkMatchUnit mOut scrut gmr (substCheck mt s ins2 (ctxMergeSym m2s) e')
        SMIBoth hc ins1 ins2 m12' ->
            let g1C = ctxHasRuleFromGe mt (synthIndependence mt s) hc
             in case ctxMergeInterchange (ctxMergeSelf g1C) m12' merge of
                    MkMergeInterchange m1s m2s mOut ->
                        ChkMatchUnit mOut (substSynth mt s ins1 m1s scrut) gmr (substCheck mt s ins2 m2s e')
substCheck mt s ins merge (ChkInl e) =
    ChkInl (substCheck mt s ins merge e)
substCheck mt s ins merge (ChkInr e) =
    ChkInr (substCheck mt s ins merge e)
substCheck mt s ins merge (ChkMatchPlus m12 scrut gmr e1 e2) =
    case splitMergeIns ins m12 of
        SMILeft ins1 m12' ->
            case ctxMergeAssoc (ctxMergeSym m12') (ctxMergeSym merge) of
                MkMergeAssoc m1s mOut ->
                    ChkMatchPlus (ctxMergeSym mOut) (substSynth mt s ins1 (ctxMergeSym m1s) scrut) gmr e1 e2
        SMIRight ins2 m12' ->
            case ctxMergeAssoc m12' (ctxMergeSym merge) of
                MkMergeAssoc m2s mOut ->
                    ChkMatchPlus
                        mOut
                        scrut
                        gmr
                        (substCheck mt s (CIThere ins2) (CMRight (ctxMergeSym m2s)) e1)
                        (substCheck mt s (CIThere ins2) (CMRight (ctxMergeSym m2s)) e2)
        SMIBoth hc ins1 ins2 m12' ->
            let g1C = ctxHasRuleFromGe mt (synthIndependence mt s) hc
             in case ctxMergeInterchange (ctxMergeSelf g1C) m12' merge of
                    MkMergeInterchange m1s m2s mOut ->
                        ChkMatchPlus
                            mOut
                            (substSynth mt s ins1 m1s scrut)
                            gmr
                            (substCheck mt s (CIThere ins2) (CMRight m2s) e1)
                            (substCheck mt s (CIThere ins2) (CMRight m2s) e2)
substCheck mt s ins merge (ChkAbort m12 scrut gmr g2ge) =
    case splitMergeIns ins m12 of
        SMILeft ins1 m12' ->
            case ctxMergeAssoc (ctxMergeSym m12') (ctxMergeSym merge) of
                MkMergeAssoc m1s mOut ->
                    ChkAbort (ctxMergeSym mOut) (substSynth mt s ins1 (ctxMergeSym m1s) scrut) gmr g2ge
        SMIRight ins2 m12' ->
            case extractInsertGe ins2 g2ge of
                (gxm, g2ge') ->
                    case ctxMergeAssoc m12' (ctxMergeSym merge) of
                        MkMergeAssoc m2s mOut ->
                            ChkAbort
                                mOut
                                scrut
                                gmr
                                (ctxMergeGe (ctxMergeSym m2s) (ctxGeTrans mt (synthIndependence mt s) gxm) g2ge')
        SMIBoth hc ins1 ins2 m12' ->
            case extractInsertGe ins2 g2ge of
                (gxm, g2ge') ->
                    let g1GeM = synthIndependence mt s
                        g1C = ctxHasRuleFromGe mt g1GeM hc
                     in case ctxMergeInterchange (ctxMergeSelf g1C) m12' merge of
                            MkMergeInterchange m1s m2s mOut ->
                                ChkAbort
                                    mOut
                                    (substSynth mt s ins1 m1s scrut)
                                    gmr
                                    (ctxMergeGe m2s (ctxGeTrans mt g1GeM gxm) g2ge')
substCheck mt s ins merge (ChkDown m12 hasW0 gW0ge gmk e) =
    case splitMergeIns ins m12 of
        SMILeft ins1 m12' ->
            case extractInsertHasRule ins1 hasW0 of
                (hwM, gW0') ->
                    case extractInsertGe ins1 gW0ge of
                        (gxm, gW0ge') ->
                            let g1GeM = synthIndependence mt s
                                g1W = ctxHasRuleFromGe mt g1GeM hwM
                                g1GeK = ctxGeTrans mt g1GeM gxm
                             in case ctxMergeAssoc (ctxMergeSym m12') (ctxMergeSym merge) of
                                    MkMergeAssoc m1s mOut ->
                                        ChkDown
                                            (ctxMergeSym mOut)
                                            (ctxMergeHasRule (ctxMergeSym m1s) g1W gW0')
                                            (ctxMergeGe (ctxMergeSym m1s) g1GeK gW0ge')
                                            gmk
                                            e
        SMIRight ins2 m12' ->
            case ctxMergeAssoc m12' (ctxMergeSym merge) of
                MkMergeAssoc m2s mOut ->
                    ChkDown mOut hasW0 gW0ge gmk (substCheck mt s ins2 (ctxMergeSym m2s) e)
        SMIBoth hc ins1 ins2 m12' ->
            case extractInsertHasRule ins1 hasW0 of
                (hwM, gW0') ->
                    case extractInsertGe ins1 gW0ge of
                        (gxm, gW0ge') ->
                            let g1GeM = synthIndependence mt s
                                g1W = ctxHasRuleFromGe mt g1GeM hwM
                                g1C = ctxHasRuleFromGe mt g1GeM hc
                                g1GeK = ctxGeTrans mt g1GeM gxm
                             in case ctxMergeInterchange (ctxMergeSelf g1C) m12' merge of
                                    MkMergeInterchange m1s m2s mOut ->
                                        ChkDown
                                            mOut
                                            (ctxMergeHasRule m1s g1W gW0')
                                            (ctxMergeGe m1s g1GeK gW0ge')
                                            gmk
                                            (substCheck mt s ins2 m2s e)
substCheck mt s ins merge (ChkMatchDown m12 scrut gmk gkr e') =
    case splitMergeIns ins m12 of
        SMILeft ins1 m12' ->
            case ctxMergeAssoc (ctxMergeSym m12') (ctxMergeSym merge) of
                MkMergeAssoc m1s mOut ->
                    ChkMatchDown (ctxMergeSym mOut) (substSynth mt s ins1 (ctxMergeSym m1s) scrut) gmk gkr e'
        SMIRight ins2 m12' ->
            case ctxMergeAssoc m12' (ctxMergeSym merge) of
                MkMergeAssoc m2s mOut ->
                    ChkMatchDown
                        mOut
                        scrut
                        gmk
                        gkr
                        (substCheck mt s (CIThere ins2) (CMRight (ctxMergeSym m2s)) e')
        SMIBoth hc ins1 ins2 m12' ->
            let g1C = ctxHasRuleFromGe mt (synthIndependence mt s) hc
             in case ctxMergeInterchange (ctxMergeSelf g1C) m12' merge of
                    MkMergeInterchange m1s m2s mOut ->
                        ChkMatchDown
                            mOut
                            (substSynth mt s ins1 m1s scrut)
                            gmk
                            gkr
                            (substCheck mt s (CIThere ins2) (CMRight m2s) e')

{- | Substitution admissibility for synthesis derivations
(Jang et al. 2024, Theorem 10, @subst/=>@).
-}
substSynth ::
    forall {nk :: NDKind} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g2x :: [ModeAnn mode (Form mode atom)]} {gOut :: [ModeAnn mode (Form mode atom)]} {m :: mode} {a :: Form mode atom} {mc :: mode} {c :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    Synth nk mode ge hasRule atom g1 (MkModeAnn m a) ->
    CtxInsert mode atom (MkModeAnn m a) g2 g2x ->
    CtxMerge mode atom hasRule g1 g2 gOut ->
    Synth nk mode ge hasRule atom g2x (MkModeAnn mc c) ->
    Synth nk mode ge hasRule atom gOut (MkModeAnn mc c)
substSynth mt s ins merge (SynVar h) =
    substHyp mt s ins merge h
substSynth mt s ins merge (SynAnn wa e) =
    SynAnn wa (substCheck mt s ins merge e)
substSynth mt s ins merge (SynApp m12 fn arg) =
    case splitMergeIns ins m12 of
        SMILeft ins1 m12' ->
            case ctxMergeAssoc (ctxMergeSym m12') (ctxMergeSym merge) of
                MkMergeAssoc m1s mOut ->
                    SynApp (ctxMergeSym mOut) (substSynth mt s ins1 (ctxMergeSym m1s) fn) arg
        SMIRight ins2 m12' ->
            case ctxMergeAssoc m12' (ctxMergeSym merge) of
                MkMergeAssoc m2s mOut ->
                    SynApp mOut fn (substCheck mt s ins2 (ctxMergeSym m2s) arg)
        SMIBoth hc ins1 ins2 m12' ->
            let g1C = ctxHasRuleFromGe mt (synthIndependence mt s) hc
             in case ctxMergeInterchange (ctxMergeSelf g1C) m12' merge of
                    MkMergeInterchange m1s m2s mOut ->
                        SynApp mOut (substSynth mt s ins1 m1s fn) (substCheck mt s ins2 m2s arg)
substSynth mt s ins merge (SynFst syn) =
    SynFst (substSynth mt s ins merge syn)
substSynth mt s ins merge (SynSnd syn) =
    SynSnd (substSynth mt s ins merge syn)
substSynth mt s ins merge (SynForce m12 hasW0 gW0ge gmk syn) =
    case splitMergeIns ins m12 of
        SMILeft ins1 m12' ->
            case extractInsertHasRule ins1 hasW0 of
                (hwM, gW0') ->
                    case extractInsertGe ins1 gW0ge of
                        (gxm, gW0ge') ->
                            let g1GeM = synthIndependence mt s
                                g1W = ctxHasRuleFromGe mt g1GeM hwM
                                g1GeK = ctxGeTrans mt g1GeM gxm
                             in case ctxMergeAssoc (ctxMergeSym m12') (ctxMergeSym merge) of
                                    MkMergeAssoc m1s mOut ->
                                        SynForce
                                            (ctxMergeSym mOut)
                                            (ctxMergeHasRule (ctxMergeSym m1s) g1W gW0')
                                            (ctxMergeGe (ctxMergeSym m1s) g1GeK gW0ge')
                                            gmk
                                            syn
        SMIRight ins2 m12' ->
            case ctxMergeAssoc m12' (ctxMergeSym merge) of
                MkMergeAssoc m2s mOut ->
                    SynForce mOut hasW0 gW0ge gmk (substSynth mt s ins2 (ctxMergeSym m2s) syn)
        SMIBoth hc ins1 ins2 m12' ->
            case extractInsertHasRule ins1 hasW0 of
                (hwM, gW0') ->
                    case extractInsertGe ins1 gW0ge of
                        (gxm, gW0ge') ->
                            let g1GeM = synthIndependence mt s
                                g1W = ctxHasRuleFromGe mt g1GeM hwM
                                g1C = ctxHasRuleFromGe mt g1GeM hc
                                g1GeK = ctxGeTrans mt g1GeM gxm
                             in case ctxMergeInterchange (ctxMergeSelf g1C) m12' merge of
                                    MkMergeInterchange m1s m2s mOut ->
                                        SynForce
                                            mOut
                                            (ctxMergeHasRule m1s g1W gW0')
                                            (ctxMergeGe m1s g1GeK gW0ge')
                                            gmk
                                            (substSynth mt s ins2 m2s syn)

-- | Admissibility of contraction for checking derivations (corollary of Theorem 10).
contractCheck ::
    forall {nk :: NDKind} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {m :: mode} {a :: Form mode atom} {g :: [ModeAnn mode (Form mode atom)]} {mc :: mode} {c :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    hasRule SRContr m ->
    Check nk mode ge hasRule atom (MkModeAnn m a : MkModeAnn m a : g) (MkModeAnn mc c) ->
    Check nk mode ge hasRule atom (MkModeAnn m a : g) (MkModeAnn mc c)
contractCheck mt hc e =
    case checkIndependence mt e of
        CtxGeCons _ (CtxGeCons _ gge) ->
            substCheck
                mt
                (SynVar (HypHere CtxHasRuleNil CtxGeNil))
                CIHere
                (CMBoth hc (ctxMergeNilL gge))
                e

-- | Admissibility of contraction for synthesis derivations (corollary of Theorem 10).
contractSynth ::
    forall {nk :: NDKind} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {m :: mode} {a :: Form mode atom} {g :: [ModeAnn mode (Form mode atom)]} {mc :: mode} {c :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    hasRule SRContr m ->
    Synth nk mode ge hasRule atom (MkModeAnn m a : MkModeAnn m a : g) (MkModeAnn mc c) ->
    Synth nk mode ge hasRule atom (MkModeAnn m a : g) (MkModeAnn mc c)
contractSynth mt hc s =
    case synthIndependence mt s of
        CtxGeCons _ (CtxGeCons _ gge) ->
            substSynth
                mt
                (SynVar (HypHere CtxHasRuleNil CtxGeNil))
                CIHere
                (CMBoth hc (ctxMergeNilL gge))
                s

-- ---------------------------------------------------------------------------
-- 4. Translation to the adjoint sequent calculus (Theorems 13 and 14)
-- ---------------------------------------------------------------------------

-- | Pull an element past the left list @g1@ of a 'CtxMerge'.
pullPastMergeL ::
    forall {mode :: Type} {atom :: Type} {hasRule :: StructRule -> mode -> Type} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]} (y :: ModeAnn mode (Form mode atom)) (ys :: [ModeAnn mode (Form mode atom)]).
    CtxMerge mode atom hasRule g1 g2 g ->
    Perm (g1 ++ (y : ys)) (y : (g1 ++ ys))
pullPastMergeL CMNil = PermRefl
pullPastMergeL (CMLeft m) = PermTrans (PermSkip (pullPastMergeL @y @ys m)) PermSwap
pullPastMergeL (CMRight m) = pullPastMergeL @y @ys m
pullPastMergeL (CMBoth _ m) = PermTrans (PermSkip (pullPastMergeL @y @ys m)) PermSwap

-- | Pull an element past the right list @g2@ of a 'CtxMerge'.
pullPastMergeR ::
    forall {mode :: Type} {atom :: Type} {hasRule :: StructRule -> mode -> Type} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]} (y :: ModeAnn mode (Form mode atom)) (ys :: [ModeAnn mode (Form mode atom)]).
    CtxMerge mode atom hasRule g1 g2 g ->
    Perm (g2 ++ (y : ys)) (y : (g2 ++ ys))
pullPastMergeR m = pullPastMergeL @y @ys (ctxMergeSym m)

-- | Pull an element past the output list @g@ of a 'CtxMerge'.
pullPastMergeOut ::
    forall {mode :: Type} {atom :: Type} {hasRule :: StructRule -> mode -> Type} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]} (y :: ModeAnn mode (Form mode atom)) (ys :: [ModeAnn mode (Form mode atom)]).
    CtxMerge mode atom hasRule g1 g2 g ->
    Perm (g ++ (y : ys)) (y : (g ++ ys))
pullPastMergeOut CMNil = PermRefl
pullPastMergeOut (CMLeft m) = PermTrans (PermSkip (pullPastMergeOut @y @ys m)) PermSwap
pullPastMergeOut (CMRight m) = PermTrans (PermSkip (pullPastMergeOut @y @ys m)) PermSwap
pullPastMergeOut (CMBoth _ m) = PermTrans (PermSkip (pullPastMergeOut @y @ys m)) PermSwap

-- | Lift a permutation under appending the left list @g1@ of a 'CtxMerge'.
permAppendMergeL ::
    forall {mode :: Type} {atom :: Type} {hasRule :: StructRule -> mode -> Type} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]} {xs :: [ModeAnn mode (Form mode atom)]} {ys :: [ModeAnn mode (Form mode atom)]}.
    CtxMerge mode atom hasRule g1 g2 g ->
    Perm xs ys ->
    Perm (g1 ++ xs) (g1 ++ ys)
permAppendMergeL CMNil p = p
permAppendMergeL (CMLeft m) p = PermSkip (permAppendMergeL m p)
permAppendMergeL (CMRight m) p = permAppendMergeL m p
permAppendMergeL (CMBoth _ m) p = PermSkip (permAppendMergeL m p)

-- | Pull an element past both @g1@ and @g2@ in @g1 ++ (g2 ++ (y : ys))@.
pullPastAppend2 ::
    forall {mode :: Type} {atom :: Type} {hasRule :: StructRule -> mode -> Type} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]} (y :: ModeAnn mode (Form mode atom)) (ys :: [ModeAnn mode (Form mode atom)]).
    CtxMerge mode atom hasRule g1 g2 g ->
    Perm (g1 ++ (g2 ++ (y : ys))) (y : (g1 ++ (g2 ++ ys)))
pullPastAppend2 m = PermTrans (permAppendMergeL m (pullPastMergeR @y @ys m)) (pullPastMergeL @y @(g2 ++ ys) m)

-- | Right identity @g1 ++ [] :~: g1@ witnessed by 'CtxMerge'.
appendNilRMergeL ::
    forall {mode :: Type} {atom :: Type} {hasRule :: StructRule -> mode -> Type} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]}.
    CtxMerge mode atom hasRule g1 g2 g ->
    (g1 ++ '[]) :~: g1
appendNilRMergeL CMNil = Refl
appendNilRMergeL (CMLeft m) =
    case appendNilRMergeL m of
        Refl -> Refl
appendNilRMergeL (CMRight m) = appendNilRMergeL m
appendNilRMergeL (CMBoth _ m) =
    case appendNilRMergeL m of
        Refl -> Refl

-- | Right identity @g2 ++ [] :~: g2@ witnessed by 'CtxMerge'.
appendNilRMergeR ::
    forall {mode :: Type} {atom :: Type} {hasRule :: StructRule -> mode -> Type} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]}.
    CtxMerge mode atom hasRule g1 g2 g ->
    (g2 ++ '[]) :~: g2
appendNilRMergeR m = appendNilRMergeL (ctxMergeSym m)

-- | Right identity @g ++ [] :~: g@ witnessed by 'CtxMerge'.
appendNilRMergeOut ::
    forall {mode :: Type} {atom :: Type} {hasRule :: StructRule -> mode -> Type} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]}.
    CtxMerge mode atom hasRule g1 g2 g ->
    (g ++ '[]) :~: g
appendNilRMergeOut CMNil = Refl
appendNilRMergeOut (CMLeft m) =
    case appendNilRMergeOut m of
        Refl -> Refl
appendNilRMergeOut (CMRight m) =
    case appendNilRMergeOut m of
        Refl -> Refl
appendNilRMergeOut (CMBoth _ m) =
    case appendNilRMergeOut m of
        Refl -> Refl

-- | Left step of 'mergeWithPost' binding the moved head @x@ explicitly.
mergeStepL ::
    forall {cf :: CutFlag} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} (post :: [ModeAnn mode (Form mode atom)]) {x :: ModeAnn mode (Form mode atom)} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    CtxMerge mode atom hasRule g1 g2 g ->
    Deriv cf mode ge hasRule atom (x : (g1 ++ (g2 ++ post))) c ->
    Deriv cf mode ge hasRule atom (x : (g ++ post)) c
mergeStepL m d =
    let d1 = DExch (pullPastAppend2 @x @post m) d
        d2 = mergeWithPost @(x : post) m d1
     in DExch (permSym (pullPastMergeOut @x @post m)) d2

-- | Right step of 'mergeWithPost' binding the moved head @x@ explicitly.
mergeStepR ::
    forall {cf :: CutFlag} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} (post :: [ModeAnn mode (Form mode atom)]) {x :: ModeAnn mode (Form mode atom)} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    CtxMerge mode atom hasRule g1 g2 g ->
    Deriv cf mode ge hasRule atom (g1 ++ (x : (g2 ++ post))) c ->
    Deriv cf mode ge hasRule atom (x : (g ++ post)) c
mergeStepR m d =
    let d1 = DExch (permAppendMergeL m (pullPastMergeR @x @post m)) d
        d2 = mergeWithPost @(x : post) m d1
     in DExch (permSym (pullPastMergeOut @x @post m)) d2

-- | Contraction step of 'mergeWithPost' binding the contracted head @MkModeAnn m0 a0@ explicitly.
mergeStepB ::
    forall {cf :: CutFlag} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} (post :: [ModeAnn mode (Form mode atom)]) {m0 :: mode} {a0 :: Form mode atom} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    hasRule SRContr m0 ->
    CtxMerge mode atom hasRule g1 g2 g ->
    Deriv cf mode ge hasRule atom (MkModeAnn m0 a0 : (g1 ++ (MkModeAnn m0 a0 : (g2 ++ post)))) c ->
    Deriv cf mode ge hasRule atom (MkModeAnn m0 a0 : (g ++ post)) c
mergeStepB hc m d =
    let d1 = DExch (PermSkip (permSym (pullPastMergeL @(MkModeAnn m0 a0) @(g2 ++ post) m))) d
        d2 = DContr hc d1
     in mergeStepL @post m d2

-- | Suffix-generalized merge translation from @g1 ++ (g2 ++ post)@ to @g ++ post@.
mergeWithPost ::
    forall {cf :: CutFlag} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} (post :: [ModeAnn mode (Form mode atom)]) {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    CtxMerge mode atom hasRule g1 g2 g ->
    Deriv cf mode ge hasRule atom (g1 ++ (g2 ++ post)) c ->
    Deriv cf mode ge hasRule atom (g ++ post) c
mergeWithPost CMNil d = d
mergeWithPost (CMLeft m) d = mergeStepL @post m d
mergeWithPost (CMRight m) d = mergeStepR @post m d
mergeWithPost (CMBoth hc m) d = mergeStepB @post hc m d

-- | Contract and permute a concatenated sequent context @g1 ++ g2@ into @g@ via 'CtxMerge'.
mergeToDeriv ::
    forall {cf :: CutFlag} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    CtxMerge mode atom hasRule g1 g2 g ->
    Deriv cf mode ge hasRule atom (g1 ++ g2) c ->
    Deriv cf mode ge hasRule atom g c
mergeToDeriv m d =
    case appendNilRMergeR m of
        Refl ->
            case appendNilRMergeOut m of
                Refl -> mergeWithPost @'[] m d

-- | Translate a hypothesis lookup @HypIn g (MkModeAnn m a)@ into a sequent derivation via weakening.
hypAppendDeriv ::
    forall {cf :: CutFlag} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {g :: [ModeAnn mode (Form mode atom)]} {g' :: [ModeAnn mode (Form mode atom)]} {m :: mode} {a :: Form mode atom} {r :: mode} {c :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    HypIn mode atom ge hasRule g (MkModeAnn m a) ->
    ge m r ->
    Deriv cf mode ge hasRule atom (MkModeAnn m a : g') (MkModeAnn r c) ->
    Deriv cf mode ge hasRule atom (g ++ g') (MkModeAnn r c)
hypAppendDeriv mt (HypHere tailW tailGe) gmr d =
    let dWeak = ctxWeaken tailW (ctxGeTrans mt tailGe gmr) d
     in DExch (permSym (pullPastCtx tailW)) dWeak
hypAppendDeriv mt (HypThere hw gnm h) gmr d =
    DWeak hw (mtTrans mt gnm gmr) (hypAppendDeriv mt h gmr d)

-- | Pull an element past a list witnessed by 'CtxHasRule'.
pullPastCtx ::
    forall {mode :: Type} {atom :: Type} {hasRule :: StructRule -> mode -> Type} {r :: StructRule} {xs :: [ModeAnn mode (Form mode atom)]} {y :: ModeAnn mode (Form mode atom)} {ys :: [ModeAnn mode (Form mode atom)]}.
    CtxHasRule hasRule r xs ->
    Perm (xs ++ (y : ys)) (y : (xs ++ ys))
pullPastCtx CtxHasRuleNil = PermRefl
pullPastCtx (CtxHasRuleCons _ rest) = PermTrans (PermSkip (pullPastCtx rest)) PermSwap

-- | Pull an element past the left context of a 'CtxMerge' inside a derivation.
lolliMergeDeriv ::
    forall {cf :: CutFlag} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {m :: mode} {a :: Form mode atom} {b :: Form mode atom} {g2 :: [ModeAnn mode (Form mode atom)]} {g3 :: [ModeAnn mode (Form mode atom)]} {g23 :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    CtxMerge mode atom hasRule g2 g3 g23 ->
    Deriv cf mode ge hasRule atom g2 (MkModeAnn m a) ->
    Deriv cf mode ge hasRule atom (MkModeAnn m b : g3) c ->
    Deriv cf mode ge hasRule atom (MkModeAnn m (FLolli m a b) : g23) c
lolliMergeDeriv m23 dArg dBody =
    case appendNilRMergeR m23 of
        Refl ->
            case appendNilRMergeOut m23 of
                Refl ->
                    let d0 = DLolliL dArg dBody
                        d1 = DExch (pullPastAppend2 @(MkModeAnn m (FLolli m a b)) @'[] m23) d0
                        d2 = mergeWithPost @'[MkModeAnn m (FLolli m a b)] m23 d1
                     in DExch (permSym (pullPastMergeOut @(MkModeAnn m (FLolli m a b)) @'[] m23)) d2

{- | Soundness translation from full bidirectional natural deduction to the
adjoint sequent calculus with cut (Jang et al. 2024, Theorem 13(i)).
-}
checkToSeq ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {g :: [ModeAnn mode (Form mode atom)]} {r :: mode} {c :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    Check FullND mode ge hasRule atom g (MkModeAnn r c) ->
    Deriv WithCut mode ge hasRule atom g (MkModeAnn r c)
checkToSeq mt (ChkSynAtom s) =
    synthToSeq mt s (ctxMergeNilR (synthIndependence mt s)) DId
checkToSeq mt (ChkSyn wa s) =
    synthToSeq mt s (ctxMergeNilR (synthIndependence mt s)) (idExpand mt wa)
checkToSeq mt (ChkLam e) = DLolliR (checkToSeq mt e)
checkToSeq mt (ChkWith e1 e2) = DWithR (checkToSeq mt e1) (checkToSeq mt e2)
checkToSeq _ (ChkTop gge) = DTopR gge
checkToSeq mt (ChkSusp gmk gge e) = DUpR gmk gge (checkToSeq mt e)
checkToSeq mt (ChkPair merge e1 e2) =
    mergeToDeriv merge (DTensorR (checkToSeq mt e1) (checkToSeq mt e2))
checkToSeq mt (ChkMatchPair merge s _ e') =
    synthToSeq mt s merge (DTensorL (checkToSeq mt e'))
checkToSeq _ (ChkUnit hasW gge) =
    case ctxWeaken hasW gge DOneR of
        d -> case appendNilRHasRule hasW of
            Refl -> d
checkToSeq mt (ChkMatchUnit merge s gmr e') =
    synthToSeq mt s merge (DOneL gmr (checkToSeq mt e'))
checkToSeq mt (ChkInl e) = DPlusR1 (checkToSeq mt e)
checkToSeq mt (ChkInr e) = DPlusR2 (checkToSeq mt e)
checkToSeq mt (ChkMatchPlus merge s _ e1 e2) =
    synthToSeq mt s merge (DPlusL (checkToSeq mt e1) (checkToSeq mt e2))
checkToSeq mt (ChkAbort merge s gmr g2ge) =
    synthToSeq mt s merge (DZeroL gmr g2ge)
checkToSeq mt (ChkDown merge hasW gWge gmk e) =
    mergeToDeriv merge (ctxWeaken hasW gWge (DDownR gmk (checkToSeq mt e)))
checkToSeq mt (ChkMatchDown merge s gmk gkr e') =
    synthToSeq mt s merge (DDownL gmk gkr (checkToSeq mt e'))

-- | Right identity @xs ++ [] :~: xs@ witnessed by 'CtxHasRule'.
appendNilRHasRule ::
    forall {mode :: Type} {atom :: Type} {hasRule :: StructRule -> mode -> Type} {r :: StructRule} {xs :: [ModeAnn mode (Form mode atom)]}.
    CtxHasRule hasRule r xs ->
    (xs ++ '[]) :~: xs
appendNilRHasRule CtxHasRuleNil = Refl
appendNilRHasRule (CtxHasRuleCons _ rest) =
    case appendNilRHasRule rest of
        Refl -> Refl

{- | Soundness translation for synthesis derivations (Jang et al. 2024,
Theorem 13(ii)).
-}
synthToSeq ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {gOut :: [ModeAnn mode (Form mode atom)]} {m :: mode} {a :: Form mode atom} {r :: mode} {c :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    Synth FullND mode ge hasRule atom g1 (MkModeAnn m a) ->
    CtxMerge mode atom hasRule g1 g2 gOut ->
    Deriv WithCut mode ge hasRule atom (MkModeAnn m a : g2) (MkModeAnn r c) ->
    Deriv WithCut mode ge hasRule atom gOut (MkModeAnn r c)
synthToSeq mt (SynVar h) merge d =
    case derivIndependence mt d of
        CtxGeCons gmr _ -> mergeToDeriv merge (hypAppendDeriv mt h gmr d)
synthToSeq mt (SynAnn wa e) merge d =
    mergeToDeriv merge (DCut wa (checkToSeq mt e) d)
synthToSeq mt (SynApp m12 fn arg) merge d =
    case ctxMergeAssoc m12 merge of
        MkMergeAssoc m23 mOut ->
            synthToSeq mt fn mOut (lolliMergeDeriv m23 (checkToSeq mt arg) d)
synthToSeq mt (SynFst s) merge d =
    synthToSeq mt s merge (DWithL1 d)
synthToSeq mt (SynSnd s) merge d =
    synthToSeq mt s merge (DWithL2 d)
synthToSeq mt (SynForce mW hasW gWge gmk s) merge d =
    case derivIndependence mt d of
        CtxGeCons gkr _ ->
            case ctxMergeAssoc mW merge of
                MkMergeAssoc mMid mOut ->
                    mergeToDeriv
                        mOut
                        (ctxWeaken hasW (ctxGeTrans mt gWge gkr) (synthToSeq mt s mMid (DUpL gmk d)))

{- | Verifications ('VerifOnly') translate directly to long cut-free sequent
derivations without using 'DCut' or 'cutAdmissible' (Jang et al. 2024,
Theorems 13 and 14).
-}
verifToSeq ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {g :: [ModeAnn mode (Form mode atom)]} {r :: mode} {c :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    Check VerifOnly mode ge hasRule atom g (MkModeAnn r c) ->
    Deriv CutFree mode ge hasRule atom g (MkModeAnn r c)
verifToSeq mt (ChkSynAtom s) =
    verifSynthToSeq mt s (ctxMergeNilR (synthIndependence mt s)) DId
verifToSeq mt (ChkLam e) = DLolliR (verifToSeq mt e)
verifToSeq mt (ChkWith e1 e2) = DWithR (verifToSeq mt e1) (verifToSeq mt e2)
verifToSeq _ (ChkTop gge) = DTopR gge
verifToSeq mt (ChkSusp gmk gge e) = DUpR gmk gge (verifToSeq mt e)
verifToSeq mt (ChkPair merge e1 e2) =
    mergeToDeriv merge (DTensorR (verifToSeq mt e1) (verifToSeq mt e2))
verifToSeq mt (ChkMatchPair merge s _ e') =
    verifSynthToSeq mt s merge (DTensorL (verifToSeq mt e'))
verifToSeq _ (ChkUnit hasW gge) =
    case ctxWeaken hasW gge DOneR of
        d -> case appendNilRHasRule hasW of
            Refl -> d
verifToSeq mt (ChkMatchUnit merge s gmr e') =
    verifSynthToSeq mt s merge (DOneL gmr (verifToSeq mt e'))
verifToSeq mt (ChkInl e) = DPlusR1 (verifToSeq mt e)
verifToSeq mt (ChkInr e) = DPlusR2 (verifToSeq mt e)
verifToSeq mt (ChkMatchPlus merge s _ e1 e2) =
    verifSynthToSeq mt s merge (DPlusL (verifToSeq mt e1) (verifToSeq mt e2))
verifToSeq mt (ChkAbort merge s gmr g2ge) =
    verifSynthToSeq mt s merge (DZeroL gmr g2ge)
verifToSeq mt (ChkDown merge hasW gWge gmk e) =
    mergeToDeriv merge (ctxWeaken hasW gWge (DDownR gmk (verifToSeq mt e)))
verifToSeq mt (ChkMatchDown merge s gmk gkr e') =
    verifSynthToSeq mt s merge (DDownL gmk gkr (verifToSeq mt e'))

-- | Synthesis companion to 'verifToSeq' for 'VerifOnly' derivations.
verifSynthToSeq ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {gOut :: [ModeAnn mode (Form mode atom)]} {m :: mode} {a :: Form mode atom} {r :: mode} {c :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    Synth VerifOnly mode ge hasRule atom g1 (MkModeAnn m a) ->
    CtxMerge mode atom hasRule g1 g2 gOut ->
    Deriv CutFree mode ge hasRule atom (MkModeAnn m a : g2) (MkModeAnn r c) ->
    Deriv CutFree mode ge hasRule atom gOut (MkModeAnn r c)
verifSynthToSeq mt (SynVar h) merge d =
    case derivIndependence mt d of
        CtxGeCons gmr _ -> mergeToDeriv merge (hypAppendDeriv mt h gmr d)
verifSynthToSeq mt (SynApp m12 fn arg) merge d =
    case ctxMergeAssoc m12 merge of
        MkMergeAssoc m23 mOut ->
            verifSynthToSeq mt fn mOut (lolliMergeDeriv m23 (verifToSeq mt arg) d)
verifSynthToSeq mt (SynFst s) merge d =
    verifSynthToSeq mt s merge (DWithL1 d)
verifSynthToSeq mt (SynSnd s) merge d =
    verifSynthToSeq mt s merge (DWithL2 d)
verifSynthToSeq mt (SynForce mW hasW gWge gmk s) merge d =
    case derivIndependence mt d of
        CtxGeCons gkr _ ->
            case ctxMergeAssoc mW merge of
                MkMergeAssoc mMid mOut ->
                    mergeToDeriv
                        mOut
                        (ctxWeaken hasW (ctxGeTrans mt gWge gkr) (verifSynthToSeq mt s mMid (DUpL gmk d)))

{- | Cut-free soundness translation from full bidirectional natural deduction
to 'CutFree' sequent derivations, eliminating every 'SynAnn' via
'cutAdmissible'.
-}
checkToSeqCutFree ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {g :: [ModeAnn mode (Form mode atom)]} {r :: mode} {c :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    Check FullND mode ge hasRule atom g (MkModeAnn r c) ->
    Deriv CutFree mode ge hasRule atom g (MkModeAnn r c)
checkToSeqCutFree mt (ChkSynAtom s) =
    synthToSeqCutFree mt s (ctxMergeNilR (synthIndependence mt s)) DId
checkToSeqCutFree mt (ChkSyn wa s) =
    synthToSeqCutFree mt s (ctxMergeNilR (synthIndependence mt s)) (idExpand mt wa)
checkToSeqCutFree mt (ChkLam e) = DLolliR (checkToSeqCutFree mt e)
checkToSeqCutFree mt (ChkWith e1 e2) = DWithR (checkToSeqCutFree mt e1) (checkToSeqCutFree mt e2)
checkToSeqCutFree _ (ChkTop gge) = DTopR gge
checkToSeqCutFree mt (ChkSusp gmk gge e) = DUpR gmk gge (checkToSeqCutFree mt e)
checkToSeqCutFree mt (ChkPair merge e1 e2) =
    mergeToDeriv merge (DTensorR (checkToSeqCutFree mt e1) (checkToSeqCutFree mt e2))
checkToSeqCutFree mt (ChkMatchPair merge s _ e') =
    synthToSeqCutFree mt s merge (DTensorL (checkToSeqCutFree mt e'))
checkToSeqCutFree _ (ChkUnit hasW gge) =
    case ctxWeaken hasW gge DOneR of
        d -> case appendNilRHasRule hasW of
            Refl -> d
checkToSeqCutFree mt (ChkMatchUnit merge s gmr e') =
    synthToSeqCutFree mt s merge (DOneL gmr (checkToSeqCutFree mt e'))
checkToSeqCutFree mt (ChkInl e) = DPlusR1 (checkToSeqCutFree mt e)
checkToSeqCutFree mt (ChkInr e) = DPlusR2 (checkToSeqCutFree mt e)
checkToSeqCutFree mt (ChkMatchPlus merge s _ e1 e2) =
    synthToSeqCutFree mt s merge (DPlusL (checkToSeqCutFree mt e1) (checkToSeqCutFree mt e2))
checkToSeqCutFree mt (ChkAbort merge s gmr g2ge) =
    synthToSeqCutFree mt s merge (DZeroL gmr g2ge)
checkToSeqCutFree mt (ChkDown merge hasW gWge gmk e) =
    mergeToDeriv merge (ctxWeaken hasW gWge (DDownR gmk (checkToSeqCutFree mt e)))
checkToSeqCutFree mt (ChkMatchDown merge s gmk gkr e') =
    synthToSeqCutFree mt s merge (DDownL gmk gkr (checkToSeqCutFree mt e'))

-- | Synthesis companion to 'checkToSeqCutFree', using 'cutAdmissible' at 'SynAnn'.
synthToSeqCutFree ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {gOut :: [ModeAnn mode (Form mode atom)]} {m :: mode} {a :: Form mode atom} {r :: mode} {c :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    Synth FullND mode ge hasRule atom g1 (MkModeAnn m a) ->
    CtxMerge mode atom hasRule g1 g2 gOut ->
    Deriv CutFree mode ge hasRule atom (MkModeAnn m a : g2) (MkModeAnn r c) ->
    Deriv CutFree mode ge hasRule atom gOut (MkModeAnn r c)
synthToSeqCutFree mt (SynVar h) merge d =
    case derivIndependence mt d of
        CtxGeCons gmr _ -> mergeToDeriv merge (hypAppendDeriv mt h gmr d)
synthToSeqCutFree mt (SynAnn wa e) merge d =
    mergeToDeriv merge (cutAdmissible mt wa (checkToSeqCutFree mt e) d)
synthToSeqCutFree mt (SynApp m12 fn arg) merge d =
    case ctxMergeAssoc m12 merge of
        MkMergeAssoc m23 mOut ->
            synthToSeqCutFree mt fn mOut (lolliMergeDeriv m23 (checkToSeqCutFree mt arg) d)
synthToSeqCutFree mt (SynFst s) merge d =
    synthToSeqCutFree mt s merge (DWithL1 d)
synthToSeqCutFree mt (SynSnd s) merge d =
    synthToSeqCutFree mt s merge (DWithL2 d)
synthToSeqCutFree mt (SynForce mW hasW gWge gmk s) merge d =
    case derivIndependence mt d of
        CtxGeCons gkr _ ->
            case ctxMergeAssoc mW merge of
                MkMergeAssoc mMid mOut ->
                    mergeToDeriv
                        mOut
                        (ctxWeaken hasW (ctxGeTrans mt gWge gkr) (synthToSeqCutFree mt s mMid (DUpL gmk d)))

-- ---------------------------------------------------------------------------
-- 5. Call-by-value operational semantics, progress, and mode monotonicity
-- ---------------------------------------------------------------------------

-- | Embed a canonical value back into closed checking terms.
valToCheck ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {c :: ModeAnn mode (Form mode atom)}.
    ValCheck mode ge hasRule atom c ->
    Check FullND mode ge hasRule atom '[] c
valToCheck (VLam body) = ChkLam body
valToCheck (VWith e1 e2) = ChkWith e1 e2
valToCheck VTop = ChkTop CtxGeNil
valToCheck (VSusp gmk e) = ChkSusp gmk CtxGeNil e
valToCheck (VPair v1 v2) = ChkPair CMNil (valToCheck v1) (valToCheck v2)
valToCheck VUnit = ChkUnit CtxHasRuleNil CtxGeNil
valToCheck (VInl v) = ChkInl (valToCheck v)
valToCheck (VInr v) = ChkInr (valToCheck v)
valToCheck (VDown gmk v) = ChkDown CMNil CtxHasRuleNil CtxGeNil gmk (valToCheck v)

{- | Single-step outcome for closed checking terms: either a canonical value
('StepVal') or a type-preserving reduction ('StepNext') carrying a proof
@ge m r@ that the contracted redex mode @m@ satisfies @m >= r@ (Jang et al.
2024, Theorems 15, 17, and 21).
-}
type StepResult ::
    forall (mode :: Type) ->
    (mode -> mode -> Type) ->
    (StructRule -> mode -> Type) ->
    forall (atom :: Type) ->
    mode ->
    Form mode atom ->
    Type
data StepResult mode ge hasRule atom r c where
    StepVal ::
        ValCheck mode ge hasRule atom (MkModeAnn r c) ->
        StepResult mode ge hasRule atom r c
    StepNext ::
        ge m r ->
        Check FullND mode ge hasRule atom '[] (MkModeAnn r c) ->
        StepResult mode ge hasRule atom r c

-- | Single-step outcome for closed synthesis terms.
type SynthStepResult ::
    forall (mode :: Type) ->
    (mode -> mode -> Type) ->
    (StructRule -> mode -> Type) ->
    forall (atom :: Type) ->
    mode ->
    Form mode atom ->
    Type
data SynthStepResult mode ge hasRule atom r c where
    SynStepVal ::
        WfForm ge c r ->
        ValCheck mode ge hasRule atom (MkModeAnn r c) ->
        SynthStepResult mode ge hasRule atom r c
    SynStepNext ::
        ge m r ->
        Synth FullND mode ge hasRule atom '[] (MkModeAnn r c) ->
        SynthStepResult mode ge hasRule atom r c

{- | Constructive progress, subject reduction, and mode monotonicity for closed
checking derivations (Jang et al. 2024, Theorems 15, 16, 17, and 21).
-}
stepCheck ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {r :: mode} {c :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    Check FullND mode ge hasRule atom '[] (MkModeAnn r c) ->
    StepResult mode ge hasRule atom r c
stepCheck mt (ChkSynAtom s) =
    case stepSynth mt s of
        SynStepVal _ v -> case v of {}
        SynStepNext gmr s' -> StepNext gmr (ChkSynAtom s')
stepCheck mt (ChkSyn wa s) =
    case stepSynth mt s of
        SynStepVal _ v -> StepNext (mtRefl mt) (valToCheck v)
        SynStepNext gmr s' -> StepNext gmr (ChkSyn wa s')
stepCheck _ (ChkLam body) = StepVal (VLam body)
stepCheck _ (ChkWith e1 e2) = StepVal (VWith e1 e2)
stepCheck _ (ChkTop CtxGeNil) = StepVal VTop
stepCheck _ (ChkSusp gmk CtxGeNil e) = StepVal (VSusp gmk e)
stepCheck mt (ChkPair CMNil e1 e2) =
    case stepCheck mt e1 of
        StepNext gmr e1' -> StepNext gmr (ChkPair CMNil e1' e2)
        StepVal v1 ->
            case stepCheck mt e2 of
                StepNext gmr e2' -> StepNext gmr (ChkPair CMNil (valToCheck v1) e2')
                StepVal v2 -> StepVal (VPair v1 v2)
stepCheck mt (ChkMatchPair CMNil s gmr body) =
    case stepSynth mt s of
        SynStepNext gkm s' ->
            StepNext (mtTrans mt gkm gmr) (ChkMatchPair CMNil s' gmr body)
        SynStepVal (WfTensor wfA wfB) (VPair v1 v2) ->
            let step1 = substCheck mt (SynAnn wfA (valToCheck v1)) CIHere (CMRight CMNil) body
                step2 = substCheck mt (SynAnn wfB (valToCheck v2)) CIHere CMNil step1
             in StepNext gmr step2
stepCheck _ (ChkUnit CtxHasRuleNil CtxGeNil) = StepVal VUnit
stepCheck mt (ChkMatchUnit CMNil s gmr body) =
    case stepSynth mt s of
        SynStepNext gkm s' ->
            StepNext (mtTrans mt gkm gmr) (ChkMatchUnit CMNil s' gmr body)
        SynStepVal WfOne VUnit -> StepNext gmr body
stepCheck mt (ChkInl e) =
    case stepCheck mt e of
        StepNext gmr e' -> StepNext gmr (ChkInl e')
        StepVal v -> StepVal (VInl v)
stepCheck mt (ChkInr e) =
    case stepCheck mt e of
        StepNext gmr e' -> StepNext gmr (ChkInr e')
        StepVal v -> StepVal (VInr v)
stepCheck mt (ChkMatchPlus CMNil s gmr e1 e2) =
    case stepSynth mt s of
        SynStepNext gkm s' ->
            StepNext (mtTrans mt gkm gmr) (ChkMatchPlus CMNil s' gmr e1 e2)
        SynStepVal (WfPlus wfA _) (VInl v) ->
            StepNext gmr (substCheck mt (SynAnn wfA (valToCheck v)) CIHere CMNil e1)
        SynStepVal (WfPlus _ wfB) (VInr v) ->
            StepNext gmr (substCheck mt (SynAnn wfB (valToCheck v)) CIHere CMNil e2)
stepCheck mt (ChkAbort CMNil s gmr CtxGeNil) =
    case stepSynth mt s of
        SynStepNext gkm s' ->
            StepNext (mtTrans mt gkm gmr) (ChkAbort CMNil s' gmr CtxGeNil)
        SynStepVal _ v -> case v of {}
stepCheck mt (ChkDown CMNil CtxHasRuleNil CtxGeNil gmk e) =
    case stepCheck mt e of
        StepNext gnm e' ->
            StepNext (mtTrans mt gnm gmk) (ChkDown CMNil CtxHasRuleNil CtxGeNil gmk e')
        StepVal v -> StepVal (VDown gmk v)
stepCheck mt (ChkMatchDown CMNil s gmk gkr body) =
    case stepSynth mt s of
        SynStepNext gkm s' ->
            StepNext (mtTrans mt gkm gkr) (ChkMatchDown CMNil s' gmk gkr body)
        SynStepVal (WfDown _ wfA) (VDown _ v) ->
            StepNext gkr (substCheck mt (SynAnn wfA (valToCheck v)) CIHere CMNil body)

-- | Synthesis companion to 'stepCheck'.
stepSynth ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {r :: mode} {c :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    Synth FullND mode ge hasRule atom '[] (MkModeAnn r c) ->
    SynthStepResult mode ge hasRule atom r c
stepSynth _ (SynVar h) = case h of {}
stepSynth mt (SynAnn wa e) =
    case stepCheck mt e of
        StepNext gmr e' -> SynStepNext gmr (SynAnn wa e')
        StepVal v -> SynStepVal wa v
stepSynth mt (SynApp CMNil fn arg) =
    case stepSynth mt fn of
        SynStepNext gmr fn' -> SynStepNext gmr (SynApp CMNil fn' arg)
        SynStepVal (WfLolli wfA wfB) (VLam body) ->
            case stepCheck mt arg of
                StepNext gmr arg' ->
                    SynStepNext gmr (SynApp CMNil (SynAnn (WfLolli wfA wfB) (ChkLam body)) arg')
                StepVal vArg ->
                    SynStepNext
                        (mtRefl mt)
                        (SynAnn wfB (substCheck mt (SynAnn wfA (valToCheck vArg)) CIHere CMNil body))
stepSynth mt (SynFst s) =
    case stepSynth mt s of
        SynStepNext gmr s' -> SynStepNext gmr (SynFst s')
        SynStepVal (WfWith wfA _) (VWith e1 _) -> SynStepNext (mtRefl mt) (SynAnn wfA e1)
stepSynth mt (SynSnd s) =
    case stepSynth mt s of
        SynStepNext gmr s' -> SynStepNext gmr (SynSnd s')
        SynStepVal (WfWith _ wfB) (VWith _ e2) -> SynStepNext (mtRefl mt) (SynAnn wfB e2)
stepSynth mt (SynForce CMNil CtxHasRuleNil CtxGeNil gmk s) =
    case stepSynth mt s of
        SynStepNext gnm s' ->
            SynStepNext (mtTrans mt gnm gmk) (SynForce CMNil CtxHasRuleNil CtxGeNil gmk s')
        SynStepVal (WfUp _ wfA) (VSusp _ e) ->
            SynStepNext gmk (SynAnn wfA e)

-- | Result of bounded multi-step call-by-value evaluation.
type EvalResult ::
    forall (mode :: Type) ->
    (mode -> mode -> Type) ->
    (StructRule -> mode -> Type) ->
    forall (atom :: Type) ->
    mode ->
    Form mode atom ->
    Type
data EvalResult mode ge hasRule atom r c where
    EvalDone ::
        Nat ->
        ValCheck mode ge hasRule atom (MkModeAnn r c) ->
        EvalResult mode ge hasRule atom r c
    EvalOutOfFuel ::
        Check FullND mode ge hasRule atom '[] (MkModeAnn r c) ->
        EvalResult mode ge hasRule atom r c

-- | Run up to @fuel@ small-step CBV reductions on a closed checking term.
evalCheckSteps ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {r :: mode} {c :: Form mode atom}.
    Nat ->
    ModeTheory mode ge hasRule ->
    Check FullND mode ge hasRule atom '[] (MkModeAnn r c) ->
    EvalResult mode ge hasRule atom r c
evalCheckSteps Zero mt e =
    case stepCheck mt e of
        StepVal v -> EvalDone Zero v
        StepNext _ e' -> EvalOutOfFuel e'
evalCheckSteps (Succ n) mt e =
    case stepCheck mt e of
        StepVal v -> EvalDone Zero v
        StepNext _ e' ->
            case evalCheckSteps n mt e' of
                EvalDone k v -> EvalDone (Succ k) v
                EvalOutOfFuel e'' -> EvalOutOfFuel e''

-- ---------------------------------------------------------------------------
-- 6. Resource invariants, erased syntax, and branch usage counting
-- ---------------------------------------------------------------------------

{- | Strictness invariant on hypothesis lookup: a variable whose mode forbids
weakening cannot be skipped by 'HypIn', so it MUST be the selected variable.
-}
nonWeakHypMustSelect ::
    forall {mode :: Type} {atom :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {g :: [ModeAnn mode (Form mode atom)]} {m :: mode} {a :: Form mode atom} {c :: ModeAnn mode (Form mode atom)}.
    HypIn mode atom ge hasRule g c ->
    CtxIdx mode atom g (MkModeAnn m a) ->
    (hasRule SRWeak m -> Void) ->
    MkModeAnn m a :~: c
nonWeakHypMustSelect (HypHere _ _) IdxZ _ = Refl
nonWeakHypMustSelect (HypHere tailW _) (IdxS idx) noW =
    absurd (nonWeakCannotBeWeakened tailW idx noW)
nonWeakHypMustSelect (HypThere hw _ _) IdxZ noW =
    absurd (noW hw)
nonWeakHypMustSelect (HypThere _ _ h) (IdxS idx) noW =
    nonWeakHypMustSelect h idx noW

{- | Weakening exclusion invariant: no variable whose mode forbids weakening
can appear inside any 'CtxHasRule' @SRWeak@ context (such as 'ChkUnit', the
weakened prefix of 'ChkDown' or 'SynForce', or unused slots of 'HypIn').
-}
nonWeakCannotBeWeakened ::
    forall {mode :: Type} {atom :: Type} {hasRule :: StructRule -> mode -> Type} {g :: [ModeAnn mode (Form mode atom)]} {m :: mode} {a :: Form mode atom}.
    CtxHasRule hasRule SRWeak g ->
    CtxIdx mode atom g (MkModeAnn m a) ->
    (hasRule SRWeak m -> Void) ->
    Void
nonWeakCannotBeWeakened CtxHasRuleNil idx _ = case idx of {}
nonWeakCannotBeWeakened (CtxHasRuleCons hw _) IdxZ noW = noW hw
nonWeakCannotBeWeakened (CtxHasRuleCons _ rest) (IdxS idx) noW =
    nonWeakCannotBeWeakened rest idx noW

{- | Affine/linear exclusivity invariant: a variable whose mode forbids
contraction goes strictly to the left OR strictly to the right of every
'CtxMerge', never to both premises.
-}
nonContrMergeDisjoint ::
    forall {mode :: Type} {atom :: Type} {hasRule :: StructRule -> mode -> Type} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]} {m :: mode} {a :: Form mode atom}.
    CtxMerge mode atom hasRule g1 g2 g ->
    CtxIdx mode atom g (MkModeAnn m a) ->
    (hasRule SRContr m -> Void) ->
    MergeSide mode atom g1 g2 (MkModeAnn m a)
nonContrMergeDisjoint CMNil idx _ = case idx of {}
nonContrMergeDisjoint (CMLeft _) IdxZ _ = OnLeft IdxZ
nonContrMergeDisjoint (CMLeft m) (IdxS idx) noC =
    case nonContrMergeDisjoint m idx noC of
        OnLeft i1 -> OnLeft (IdxS i1)
        OnRight i2 -> OnRight i2
nonContrMergeDisjoint (CMRight _) IdxZ _ = OnRight IdxZ
nonContrMergeDisjoint (CMRight m) (IdxS idx) noC =
    case nonContrMergeDisjoint m idx noC of
        OnLeft i1 -> OnLeft i1
        OnRight i2 -> OnRight (IdxS i2)
nonContrMergeDisjoint (CMBoth hc _) IdxZ noC = absurd (noC hc)
nonContrMergeDisjoint (CMBoth _ m) (IdxS idx) noC =
    case nonContrMergeDisjoint m idx noC of
        OnLeft i1 -> OnLeft (IdxS i1)
        OnRight i2 -> OnRight (IdxS i2)

-- | Untyped erased de Bruijn syntax for adjoint natural deduction terms.
data RawExp
    = RVar Nat
    | RAnn RawExp
    | RLam RawExp
    | RApp RawExp RawExp
    | RWith RawExp RawExp
    | RFst RawExp
    | RSnd RawExp
    | RTop
    | RSusp RawExp
    | RForce RawExp
    | RPair RawExp RawExp
    | RMatchPair RawExp RawExp
    | RUnit
    | RMatchUnit RawExp RawExp
    | RInl RawExp
    | RInr RawExp
    | RMatchPlus RawExp RawExp RawExp
    | RAbort RawExp
    | RDown RawExp
    | RMatchDown RawExp RawExp
    deriving (Eq, Show)

-- | Lift a renaming under one binder.
liftRen :: (Nat -> Nat) -> Nat -> Nat
liftRen _ Zero = Zero
liftRen f (Succ k) = Succ (f k)

-- | Rename all free de Bruijn variables in an erased 'RawExp'.
renameRaw :: (Nat -> Nat) -> RawExp -> RawExp
renameRaw f (RVar k) = RVar (f k)
renameRaw f (RAnn e) = RAnn (renameRaw f e)
renameRaw f (RLam e) = RLam (renameRaw (liftRen f) e)
renameRaw f (RApp e1 e2) = RApp (renameRaw f e1) (renameRaw f e2)
renameRaw f (RWith e1 e2) = RWith (renameRaw f e1) (renameRaw f e2)
renameRaw f (RFst e) = RFst (renameRaw f e)
renameRaw f (RSnd e) = RSnd (renameRaw f e)
renameRaw _ RTop = RTop
renameRaw f (RSusp e) = RSusp (renameRaw f e)
renameRaw f (RForce e) = RForce (renameRaw f e)
renameRaw f (RPair e1 e2) = RPair (renameRaw f e1) (renameRaw f e2)
renameRaw f (RMatchPair e1 e2) = RMatchPair (renameRaw f e1) (renameRaw (liftRen (liftRen f)) e2)
renameRaw _ RUnit = RUnit
renameRaw f (RMatchUnit e1 e2) = RMatchUnit (renameRaw f e1) (renameRaw f e2)
renameRaw f (RInl e) = RInl (renameRaw f e)
renameRaw f (RInr e) = RInr (renameRaw f e)
renameRaw f (RMatchPlus s e1 e2) =
    RMatchPlus (renameRaw f s) (renameRaw (liftRen f) e1) (renameRaw (liftRen f) e2)
renameRaw f (RAbort s) = RAbort (renameRaw f s)
renameRaw f (RDown e) = RDown (renameRaw f e)
renameRaw f (RMatchDown s e) = RMatchDown (renameRaw f s) (renameRaw (liftRen f) e)

-- | Lift a de Bruijn index from the left branch @g1@ into the merged context @g@.
liftMergeL ::
    forall {mode :: Type} {atom :: Type} {hasRule :: StructRule -> mode -> Type} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]}.
    CtxMerge mode atom hasRule g1 g2 g ->
    Nat ->
    Nat
liftMergeL CMNil k = k
liftMergeL (CMLeft _) Zero = Zero
liftMergeL (CMLeft m) (Succ k) = Succ (liftMergeL m k)
liftMergeL (CMRight m) k = Succ (liftMergeL m k)
liftMergeL (CMBoth _ _) Zero = Zero
liftMergeL (CMBoth _ m) (Succ k) = Succ (liftMergeL m k)

-- | Lift a de Bruijn index from the right branch @g2@ into the merged context @g@.
liftMergeR ::
    forall {mode :: Type} {atom :: Type} {hasRule :: StructRule -> mode -> Type} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g :: [ModeAnn mode (Form mode atom)]}.
    CtxMerge mode atom hasRule g1 g2 g ->
    Nat ->
    Nat
liftMergeR m = liftMergeL (ctxMergeSym m)

-- | Extract the de Bruijn index selected by 'HypIn'.
hypToNat ::
    forall {mode :: Type} {atom :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {g :: [ModeAnn mode (Form mode atom)]} {x :: ModeAnn mode (Form mode atom)}.
    HypIn mode atom ge hasRule g x ->
    Nat
hypToNat (HypHere _ _) = Zero
hypToNat (HypThere _ _ h) = Succ (hypToNat h)

-- | Erase a checking derivation to an untyped de Bruijn 'RawExp'.
eraseCheck ::
    forall {nk :: NDKind} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {g :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    Check nk mode ge hasRule atom g c ->
    RawExp
eraseCheck (ChkSynAtom s) = eraseSynth s
eraseCheck (ChkSyn _ s) = eraseSynth s
eraseCheck (ChkLam e) = RLam (eraseCheck e)
eraseCheck (ChkWith e1 e2) = RWith (eraseCheck e1) (eraseCheck e2)
eraseCheck (ChkTop _) = RTop
eraseCheck (ChkSusp _ _ e) = RSusp (eraseCheck e)
eraseCheck (ChkPair m e1 e2) =
    RPair (renameRaw (liftMergeL m) (eraseCheck e1)) (renameRaw (liftMergeR m) (eraseCheck e2))
eraseCheck (ChkMatchPair m s _ e') =
    RMatchPair
        (renameRaw (liftMergeL m) (eraseSynth s))
        (renameRaw (liftRen (liftRen (liftMergeR m))) (eraseCheck e'))
eraseCheck (ChkUnit _ _) = RUnit
eraseCheck (ChkMatchUnit m s _ e') =
    RMatchUnit (renameRaw (liftMergeL m) (eraseSynth s)) (renameRaw (liftMergeR m) (eraseCheck e'))
eraseCheck (ChkInl e) = RInl (eraseCheck e)
eraseCheck (ChkInr e) = RInr (eraseCheck e)
eraseCheck (ChkMatchPlus m s _ e1 e2) =
    RMatchPlus
        (renameRaw (liftMergeL m) (eraseSynth s))
        (renameRaw (liftRen (liftMergeR m)) (eraseCheck e1))
        (renameRaw (liftRen (liftMergeR m)) (eraseCheck e2))
eraseCheck (ChkAbort m s _ _) =
    RAbort (renameRaw (liftMergeL m) (eraseSynth s))
eraseCheck (ChkDown m _ _ _ e) =
    RDown (renameRaw (liftMergeR m) (eraseCheck e))
eraseCheck (ChkMatchDown m s _ _ e') =
    RMatchDown
        (renameRaw (liftMergeL m) (eraseSynth s))
        (renameRaw (liftRen (liftMergeR m)) (eraseCheck e'))

-- | Erase a synthesis derivation to an untyped de Bruijn 'RawExp'.
eraseSynth ::
    forall {nk :: NDKind} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {g :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    Synth nk mode ge hasRule atom g c ->
    RawExp
eraseSynth (SynVar h) = RVar (hypToNat h)
eraseSynth (SynAnn _ e) = RAnn (eraseCheck e)
eraseSynth (SynApp m fn arg) =
    RApp (renameRaw (liftMergeL m) (eraseSynth fn)) (renameRaw (liftMergeR m) (eraseCheck arg))
eraseSynth (SynFst s) = RFst (eraseSynth s)
eraseSynth (SynSnd s) = RSnd (eraseSynth s)
eraseSynth (SynForce m _ _ _ s) = RForce (renameRaw (liftMergeR m) (eraseSynth s))

-- | Cartesian sum of per-branch usage counts for multiplicative subterms.
sumBranches :: [Nat] -> [Nat] -> [Nat]
sumBranches [] _ = []
sumBranches (x : xs) ys = addToAll x ys ++ sumBranches xs ys
  where
    addToAll :: Nat -> [Nat] -> [Nat]
    addToAll _ [] = []
    addToAll a (b : bs) = plus a b : addToAll a bs

{- | Count occurrences of free de Bruijn variable @target@ along every additive
execution path of an erased term 'RawExp'.
-}
varBranchCounts :: Nat -> RawExp -> [Nat]
varBranchCounts target (RVar k) =
    case eqNat target k of
        True -> [Succ Zero]
        False -> [Zero]
varBranchCounts target (RAnn e) = varBranchCounts target e
varBranchCounts target (RLam e) = varBranchCounts (Succ target) e
varBranchCounts target (RApp e1 e2) =
    sumBranches (varBranchCounts target e1) (varBranchCounts target e2)
varBranchCounts target (RWith e1 e2) =
    varBranchCounts target e1 ++ varBranchCounts target e2
varBranchCounts target (RFst e) = varBranchCounts target e
varBranchCounts target (RSnd e) = varBranchCounts target e
varBranchCounts _ RTop = []
varBranchCounts target (RSusp e) = varBranchCounts target e
varBranchCounts target (RForce e) = varBranchCounts target e
varBranchCounts target (RPair e1 e2) =
    sumBranches (varBranchCounts target e1) (varBranchCounts target e2)
varBranchCounts target (RMatchPair s e) =
    sumBranches (varBranchCounts target s) (varBranchCounts (Succ (Succ target)) e)
varBranchCounts _ RUnit = [Zero]
varBranchCounts target (RMatchUnit s e) =
    sumBranches (varBranchCounts target s) (varBranchCounts target e)
varBranchCounts target (RInl e) = varBranchCounts target e
varBranchCounts target (RInr e) = varBranchCounts target e
varBranchCounts target (RMatchPlus s e1 e2) =
    sumBranches
        (varBranchCounts target s)
        (varBranchCounts (Succ target) e1 ++ varBranchCounts (Succ target) e2)
varBranchCounts target (RAbort s) = varBranchCounts target s
varBranchCounts target (RDown e) = varBranchCounts target e
varBranchCounts target (RMatchDown s e) =
    sumBranches (varBranchCounts target s) (varBranchCounts (Succ target) e)

-- ---------------------------------------------------------------------------
-- 7. Concrete examples in LNL and Lax mode theories
-- ---------------------------------------------------------------------------

-- | Linear identity verification: @|- \x. x <= P_L -o P_L@.
ndLinearId ::
    forall (atom :: Type) (p :: atom).
    Check VerifOnly LNLMode LNLGe LNLHasRule atom '[] (MkModeAnn ModeL (FLolli ModeL (FAtom ModeL p) (FAtom ModeL p)))
ndLinearId =
    ChkLam (ChkSynAtom (SynVar (HypHere CtxHasRuleNil CtxGeNil)))

-- | Linear tensor swap verification: @|- \p. match p ((x, y) => (y, x)) <= (P * Q) -o (Q * P)@.
ndLinearSwap ::
    forall (atom :: Type) (p :: atom) (q :: atom).
    Check
        VerifOnly
        LNLMode
        LNLGe
        LNLHasRule
        atom
        '[]
        ( MkModeAnn
            ModeL
            ( FLolli
                ModeL
                (FTensor ModeL (FAtom ModeL p) (FAtom ModeL q))
                (FTensor ModeL (FAtom ModeL q) (FAtom ModeL p))
            )
        )
ndLinearSwap =
    ChkLam
        ( ChkMatchPair
            (CMLeft CMNil)
            (SynVar (HypHere CtxHasRuleNil CtxGeNil))
            LNLGeRefl
            ( ChkPair
                (CMRight (CMLeft CMNil))
                (ChkSynAtom (SynVar (HypHere CtxHasRuleNil CtxGeNil)))
                (ChkSynAtom (SynVar (HypHere CtxHasRuleNil CtxGeNil)))
            )
        )

-- | LNL exponential introduction for a closed linear term: @[] |- e <= A_L@ yields @[] |- down (susp e) <= (!A)_L@.
ndLnlBangIntro ::
    forall {nk :: NDKind} {atom :: Type} {a :: Form LNLMode atom}.
    Check nk LNLMode LNLGe LNLHasRule atom '[] (MkModeAnn ModeL a) ->
    Check nk LNLMode LNLGe LNLHasRule atom '[] (MkModeAnn ModeL (bangF a))
ndLnlBangIntro e =
    ChkDown CMNil CtxHasRuleNil CtxGeNil LNLGeUL (ChkSusp LNLGeUL CtxGeNil e)

-- | LNL dereliction in natural deduction: @[(!P)_L] |- match x (down u => force u) <= P_L@.
ndLnlBangDerelict ::
    forall (atom :: Type) (p :: atom).
    Check VerifOnly LNLMode LNLGe LNLHasRule atom '[MkModeAnn ModeL (bangF (FAtom ModeL p))] (MkModeAnn ModeL (FAtom ModeL p))
ndLnlBangDerelict =
    ChkMatchDown
        (CMLeft CMNil)
        (SynVar (HypHere CtxHasRuleNil CtxGeNil))
        LNLGeUL
        LNLGeRefl
        ( ChkSynAtom
            (SynForce (CMRight CMNil) CtxHasRuleNil CtxGeNil LNLGeUL (SynVar (HypHere CtxHasRuleNil CtxGeNil)))
        )

-- | LNL duplication via 'CMBoth' at mode @ModeU@: @[(!P)_L] |- (!P * !P)_L@.
ndLnlBangDup ::
    forall (atom :: Type) (p :: atom).
    Check
        VerifOnly
        LNLMode
        LNLGe
        LNLHasRule
        atom
        '[MkModeAnn ModeL (bangF (FAtom ModeL p))]
        (MkModeAnn ModeL (FTensor ModeL (bangF (FAtom ModeL p)) (bangF (FAtom ModeL p))))
ndLnlBangDup =
    ChkMatchDown
        (CMLeft CMNil)
        (SynVar (HypHere CtxHasRuleNil CtxGeNil))
        LNLGeUL
        LNLGeRefl
        ( ChkPair
            (CMBoth LNLContrU CMNil)
            ( ChkDown
                (CMRight CMNil)
                CtxHasRuleNil
                CtxGeNil
                LNLGeUL
                ( ChkSusp
                    LNLGeUL
                    (CtxGeCons LNLGeRefl CtxGeNil)
                    ( ChkSynAtom
                        (SynForce (CMRight CMNil) CtxHasRuleNil CtxGeNil LNLGeUL (SynVar (HypHere CtxHasRuleNil CtxGeNil)))
                    )
                )
            )
            ( ChkDown
                (CMRight CMNil)
                CtxHasRuleNil
                CtxGeNil
                LNLGeUL
                ( ChkSusp
                    LNLGeUL
                    (CtxGeCons LNLGeRefl CtxGeNil)
                    ( ChkSynAtom
                        (SynForce (CMRight CMNil) CtxHasRuleNil CtxGeNil LNLGeUL (SynVar (HypHere CtxHasRuleNil CtxGeNil)))
                    )
                )
            )
        )

-- | Derived lax monad unit in natural deduction: @[P_T] |- susp (down x) <= Lax P@.
ndLaxReturn ::
    forall (atom :: Type) (p :: atom).
    Check VerifOnly LaxMode LaxGe LaxHasRule atom '[MkModeAnn LaxT (FAtom LaxT p)] (MkModeAnn LaxT (laxF (FAtom LaxT p)))
ndLaxReturn =
    ChkSusp
        LaxGeTX
        (CtxGeCons LaxGeRefl CtxGeNil)
        ( ChkDown
            (CMRight CMNil)
            CtxHasRuleNil
            CtxGeNil
            LaxGeTX
            (ChkSynAtom (SynVar (HypHere CtxHasRuleNil CtxGeNil)))
        )

-- | Derived lax monad join in natural deduction: @[Lax (Lax P)] |- Lax P@.
ndLaxJoin ::
    forall (atom :: Type) (p :: atom).
    Check
        VerifOnly
        LaxMode
        LaxGe
        LaxHasRule
        atom
        '[MkModeAnn LaxT (laxF (laxF (FAtom LaxT p)))]
        (MkModeAnn LaxT (laxF (FAtom LaxT p)))
ndLaxJoin =
    ChkSusp
        LaxGeTX
        (CtxGeCons LaxGeRefl CtxGeNil)
        ( ChkMatchDown
            (CMLeft CMNil)
            (SynForce (CMRight CMNil) CtxHasRuleNil CtxGeNil LaxGeTX (SynVar (HypHere CtxHasRuleNil CtxGeNil)))
            LaxGeTX
            LaxGeRefl
            ( ChkMatchDown
                (CMLeft CMNil)
                (SynForce (CMRight CMNil) CtxHasRuleNil CtxGeNil LaxGeTX (SynVar (HypHere CtxHasRuleNil CtxGeNil)))
                LaxGeTX
                LaxGeRefl
                ( ChkDown
                    (CMRight CMNil)
                    CtxHasRuleNil
                    CtxGeNil
                    LaxGeTX
                    (ChkSynAtom (SynVar (HypHere CtxHasRuleNil CtxGeNil)))
                )
            )
        )

-- | Closed beta-redex in 'lnlModeTheory': @(\x. x) () : 1_L@, reducing in CBV to @()@.
ndSampleBetaRedex ::
    forall (atom :: Type).
    Check FullND LNLMode LNLGe LNLHasRule atom '[] (MkModeAnn ModeL (FOne ModeL))
ndSampleBetaRedex =
    ChkSyn
        WfOne
        ( SynApp
            CMNil
            ( SynAnn
                (WfLolli WfOne WfOne)
                (ChkLam (ChkSyn WfOne (SynVar (HypHere CtxHasRuleNil CtxGeNil))))
            )
            (ChkUnit CtxHasRuleNil CtxGeNil)
        )

-- | Closed shift redex in 'lnlModeTheory': @match (down (susp ())) (down u => force u) : 1_L@.
ndSampleShiftRedex ::
    forall (atom :: Type).
    Check FullND LNLMode LNLGe LNLHasRule atom '[] (MkModeAnn ModeL (FOne ModeL))
ndSampleShiftRedex =
    ChkMatchDown
        CMNil
        ( SynAnn
            (WfDown LNLGeUL (WfUp LNLGeUL WfOne))
            ( ChkDown
                CMNil
                CtxHasRuleNil
                CtxGeNil
                LNLGeUL
                (ChkSusp LNLGeUL CtxGeNil (ChkUnit CtxHasRuleNil CtxGeNil))
            )
        )
        LNLGeUL
        LNLGeRefl
        ( ChkSyn
            WfOne
            ( SynForce
                (CMRight CMNil)
                CtxHasRuleNil
                CtxGeNil
                LNLGeUL
                (SynVar (HypHere CtxHasRuleNil CtxGeNil))
            )
        )

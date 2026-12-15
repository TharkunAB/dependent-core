{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Involutive dual adjoint mode theories @(M, >=, dual, sigma)@, pairwise
sequent compatibility ('Compat', 'WfSeq'), dual completion ('dualCompletion')
and the intuitionistic adjoint envelope ('intuitionisticEnvelope'), mode
classes ('Rigid', 'ValueMode', 'HypMode'), forced single-conclusion shape
('lemma92ForcedShape', 'lemma92AtMostOneValue'), the structural critical pair
boundary ('rigidNoCriticalPair', 'lkDualModeTheory'), universe level collapse
('prop926LevelsCollapse', 'prop926NoStrictGap'), and ghost doubling
@M_G = {u_0, l, l_0, c_0}@ ('ghostModeTheory', 'ghostKappaHom',
'ghostEraseHom').

See Note [Involutive Dual Mode Theories and Value Modes] and
Note [Ghost Doubling and Dependent Linear Haskell].
-}
module Data.Logic.Adjoint.Dual.Dependent (
    -- * Involutive dual mode theories
    DualModeTheory (..),
    dmtDualAntiRev,
    dualStructVar,
    dmtDualPermSub,

    -- * Upper and lower modes, compatibility, and well-formed sequents
    Upper (..),
    Lower (..),
    lowerHeredity,
    upperHeredity,
    Compat (..),
    compatSym,
    CtxBelow (..),
    ctxBelowMono,
    ctxBelowAppend,
    CtxCompat (..),
    ctxBelowToCompat,
    ctxCompatToBelow,
    ctxCompatAppend,
    WfSeq (..),
    wfSeqExtend,
    wfSeqHeadCompat,
    wfSeqTail,
    wfSeqCutGlue,
    ctxBelowDualHasRule,

    -- * Dual completion and intuitionistic AL envelope
    Polarity (..),
    invertPol (..),
    DualCopy (..),
    dualCopyInv (..),
    dualCopyInvId,
    DualCompGe (..),
    DualCompHasRule (..),
    dualCompletion,
    dualCompEmbedGe,
    dualCompReflectGe,
    dualCompNoCrossPosNeg,
    dualCompNoCrossNegPos,
    dualCompNegNoRule,
    IntEnvGe (..),
    intuitionisticEnvelope,
    intEnvNoTwoPos,
    intEnvNegNegCompat,
    intEnvCompatToGe,
    intEnvGeToCompat,
    intEnvSeqToCtxGe,
    intEnvCtxGeToSeq,

    -- * Mode classes, Lemma 9.2, and the Proposition 9.4 boundary
    Rigid (..),
    TwoSidedRigid (..),
    ValueMode (..),
    HypMode (..),
    valueModeIsRigid,
    valueModeIsUpper,
    hypModeIsLower,
    valueHypDisjoint,
    valueModeUpwardClosed,
    hypModeDownwardClosed,
    rigidPartner,
    rigidPartnerDualRigid,
    AllHypBelow (..),
    lemma92ForcedShape,
    InSeq (..),
    TwoInSeq (..),
    lemma92AtMostOneValue,
    twoSidedRigidNotValue,
    twoSidedRigidNotHyp,
    BothWeak (..),
    rigidNoCriticalPair,
    valueModeNoCriticalPair,
    hypModeNoCriticalPair,
    LKMode (..),
    LKGe (..),
    lkDual (..),
    LKHasRule (..),
    lkDualModeTheory,
    lkBothWeak,
    lkNoValueMode,

    -- * Proposition 9.26: universe levels cannot be strict order gaps
    ModeEquiv (..),
    SameStructSig (..),
    prop926CompatGivesOrder,
    prop926LevelsCollapse,
    prop926NoStrictGap,

    -- * Dual mode theory homomorphisms
    DualModeHom (..),
    homPreservesCompat,
    homPreservesCtxBelow,
    homPreservesWfSeq,
    homPreservesHyp,

    -- * Classical linear logic mode theory and Ghost Doubling M_G
    LLMode (..),
    LLGe (..),
    llDual (..),
    LLHasRule (..),
    llDualModeTheory,
    llValueU,
    llHypC,
    llLinearTwoSidedRigid,
    GhostMode (..),
    GhostGe (..),
    ghostDual (..),
    GhostHasRule (..),
    ghostModeTheory,
    ghostValueU0,
    ghostOnlyValueU0,
    ghostHypC0,
    ghostOnlyHypC0,
    ghostLTwoSidedRigid,
    ghostL0TwoSidedRigid,
    ghostCompatLC0,
    ghostCompatL0C0,
    ghostCompatLL,
    ghostCompatL0L0,
    ghostIncompatLL0,
    ghostIncompatL0L,
    ghostIncompatU0L,
    ghostIncompatU0L0,
    ghostKappa (..),
    ghostKappaHom,
    ghostErase (..),
    ghostEraseHom,
    ghostEraseIdem,
    ghostKappaAfterErase,
) where

import Data.Kind (Type)
import Data.List.Dependent ((++) (..))
import Data.Logic.Adjoint.Mode.Dependent (
    CtxGe (..),
    CtxHasRule (..),
    ModeAnn (..),
    ModeTheory (..),
    PermSub (..),
    StructRule (..),
    mapModeCtx (..),
 )
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..), Matchability (..))
import Data.Void (Void)
import Prelude (Eq, Show)

{- Note [Involutive Dual Mode Theories and Value Modes]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An intuitionistic adjoint mode theory @(M, >=, sigma)@
("Data.Logic.Adjoint.Mode.Dependent"; Reed 2009; Pruiksma, Chargin, Pfenning,
and Reed 2018; Licata, Shulman, and Riley 2017; Jang, Roshal, Pfenning, and
Pientka 2024) tracks one-sided antecedent independence for intuitionistic
sequents @Gamma |- A_m@.

Aram Hăvărneanu, /Adjoint Logic/ (manuscript, December 2026) extends the
preorder with an involutive order anti-automorphism @dual : M -> M@
(Definition 1.1) and replaces judgment-level polarity restrictions with
pairwise sequent compatibility @m # n :<=> dual m >= n@ (Definition 2.4).
This module mechanizes those dual-mode constructions and theorems:

  1. 'DualModeTheory' (Definition 1.1), dual structural variance
     'dualStructVar' (Lemma 1.3), and pairwise-compatible sequents 'WfSeq'
     with single-extension and cut-gluing lemmas (Definitions 2.1, 2.4, 2.6;
     Lemmas 2.2, 2.5, 2.7, 2.8, 2.9).
  2. 'dualCompletion' (Proposition 1.2, disjoint copies @P+ u P-@ without
     cross-comparisons) and 'intuitionisticEnvelope' (Section 5.2.2, adding
     all cross-comparisons @m+ >= k-@ so pairwise compatibility recovers
     intuitionistic 'CtxGe' independence and single-conclusion shape,
     Lemma 5.3).
  3. Mode classes 'Rigid', 'ValueMode', and 'HypMode' (Definition 9.1),
     all five parts of Lemma 9.2 including forced single-conclusion shape
     ('lemma92ForcedShape', 'lemma92AtMostOneValue'), and the boundary against
     Lafont's structural critical pair ('BothWeak', 'rigidNoCriticalPair',
     Proposition 9.4; Lafont 1995, Appendix B).
  4. Proposition 9.26 ('prop926LevelsCollapse', 'prop926NoStrictGap'): in any
     'DualModeTheory', if a hypothesis of universe level @i@ can coexist with
     a conclusion of universe level @j@ in both directions, then their value
     modes are equivalent in the preorder and have identical structural
     signatures. A predicative universe hierarchy must therefore be enforced
     grammatically rather than by a strict mode order gap.
-}

{- Note [Ghost Doubling and Dependent Linear Haskell]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In classical linear adjoint logic ('llDualModeTheory': @u >= l >= c@ with
@dual u = c@ and @dual l = l@), the unique value mode is @u@ and the unique
hypothesis mode is @c@ (Krishnaswami, Pradic, and Benton 2015; Aram
Hăvărneanu, /Adjoint Logic/, manuscript, December 2026, Remark 9.18). Linear
formulas at @l@ can depend on duplicable cartesian values at @u@, but cannot
directly mention a linear proof at @l@ because @l@ is rigid on both sides
('llLinearTwoSidedRigid').

To let dependent types name a linear resource without consuming or duplicating
it, Aram Hăvărneanu, /Adjoint Logic/ (manuscript, December 2026, Section 9.3.6,
Definition 9.36, Lemma 9.37) splits @l@ into two incompatible two-sided rigid
modes @l@ (live linear resources) and @l_0@ (erased ghost proofs) inside
@M_G = {u_0, l, l_0, c_0}@ ('ghostModeTheory'):

  * @u_0 >= l >= c_0@ and @u_0 >= l_0 >= c_0@, with no comparison between @l@
    and @l_0@ ('ghostIncompatLL0', 'ghostIncompatL0L').
  * A ghost type @G(A) = up^{u_0}_{l_0} A_0@ lives at the value mode @u_0@.
    Hypotheses @g : G(A)@ at @c_0@ are reusable, mentionable in types, and
    compatible with live linear formulas at @l@ ('ghostCompatLC0'), while the
    missing comparison between @l@ and @l_0@ prevents opening a ghost beside
    a live linear resource.
  * The inclusion homomorphism @kappa : M_G -> LL@ ('ghostKappaHom') forgets
    the live/ghost distinction, and the erasure endomorphism
    @epsilon : M_G -> M_G@ ('ghostEraseHom', mapping @l -> l_0@) projects
    live linear derivations to ghost derivations.

This split mirrors Dependent Linear Haskell's three-way discipline (Bernardy
et al., POPL 2018; Atkey, LICS 2018; McBride 2016):

  * Linear runtime resources @%1@ correspond to live linear mode @l@.
  * Erased logical terms @%0 %L@ correspond to the ghost zone @l_0@ / @u_0@:
    type-level mentions are unrestricted and terminating, and cannot escape
    into runtime linear consumption.
  * Retained dependent binders @foreach (x %1 :: A) -> B x@ correspond to
    tying a live @%1@ resource at @l@ to its erased type-level name at @u_0@
    (the tie connective @S_A(g)@ of Section 9.3.6): the runtime occurrence is
    consumed linearly while type-level occurrences reuse the ghost name.
-}

-- ---------------------------------------------------------------------------
-- 1. Involutive dual mode theories
-- ---------------------------------------------------------------------------

-- | Witness bundle for an involutive dual mode theory @(mode, ge, dual, hasRule)@.
type DualModeTheory ::
    forall (mode :: Type) ->
    (mode -> mode -> Type) ->
    (mode %Unmatchable -> mode) ->
    (StructRule -> mode -> Type) ->
    Type
data DualModeTheory mode ge dual hasRule where
    MkDualModeTheory ::
        forall
            (mode :: Type)
            (ge :: mode -> mode -> Type)
            (dual :: mode %Unmatchable -> mode)
            (hasRule :: StructRule -> mode -> Type).
        { dmtBase :: ModeTheory mode ge hasRule
        , dmtDualEval :: foreach (m :: mode) -> Inspect (dual m)
        , dmtDualInv :: foreach (m :: mode) -> dual (dual m) :~: m
        , dmtDualAnti :: forall {m :: mode} {k :: mode}. ge m k -> ge (dual k) (dual m)
        } ->
        DualModeTheory mode ge dual hasRule

-- | Reverse direction of order anti-automorphism: @dual k >= dual m@ implies @m >= k@.
dmtDualAntiRev ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {dual :: mode %Unmatchable -> mode} {hasRule :: StructRule -> mode -> Type}.
    DualModeTheory mode ge dual hasRule ->
    foreach (m :: mode) (k :: mode) ->
    ge (dual k) (dual m) ->
    ge m k
dmtDualAntiRev dmt m k g =
    case dmtDualInv dmt m of
        Refl -> case dmtDualInv dmt k of
            Refl -> dmtDualAnti dmt g

-- | Dual structural variance (Lemma 1.3): if @m >= k@ then @sigma(dual m) <= sigma(dual k)@.
dualStructVar ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {dual :: mode %Unmatchable -> mode} {hasRule :: StructRule -> mode -> Type} {m :: mode} {k :: mode} {r :: StructRule}.
    DualModeTheory mode ge dual hasRule ->
    ge m k ->
    hasRule r (dual m) ->
    hasRule r (dual k)
dualStructVar dmt gmk h = mtMono (dmtBase dmt) (dmtDualAnti dmt gmk) h

-- | Package 'dualStructVar' as a 'PermSub' inclusion @sigma(dual m) <= sigma(dual k)@.
dmtDualPermSub ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {dual :: mode %Unmatchable -> mode} {hasRule :: StructRule -> mode -> Type} {m :: mode} {k :: mode}.
    DualModeTheory mode ge dual hasRule ->
    ge m k ->
    PermSub hasRule (dual m) (dual k)
dmtDualPermSub dmt gmk = MkPermSub (dualStructVar dmt gmk)

-- ---------------------------------------------------------------------------
-- 2. Upper and lower modes, compatibility, and well-formed sequents
-- ---------------------------------------------------------------------------

-- | Upper mode predicate (Definition 2.1): @Upper(m) :<=> m >= dual m@.
type Upper :: forall {mode :: Type}. (mode -> mode -> Type) -> (mode %Unmatchable -> mode) -> mode -> Type
data Upper ge dual m where
    MkUpper :: ge m (dual m) -> Upper ge dual m

-- | Lower mode predicate (Definition 2.1): @Lower(m) :<=> dual m >= m@.
type Lower :: forall {mode :: Type}. (mode -> mode -> Type) -> (mode %Unmatchable -> mode) -> mode -> Type
data Lower ge dual m where
    MkLower :: ge (dual m) m -> Lower ge dual m

-- | Lower heredity (Lemma 2.2): if @Lower(m)@ and @m >= k@, then @Lower(k)@.
lowerHeredity ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {dual :: mode %Unmatchable -> mode} {hasRule :: StructRule -> mode -> Type} {m :: mode} {k :: mode}.
    DualModeTheory mode ge dual hasRule ->
    Lower ge dual m ->
    ge m k ->
    Lower ge dual k
lowerHeredity dmt (MkLower gdm) gmk =
    let base = dmtBase dmt
     in MkLower (mtTrans base (mtTrans base (dmtDualAnti dmt gmk) gdm) gmk)

-- | Upper heredity (Lemma 2.2): if @Upper(m)@ and @q >= m@, then @Upper(q)@.
upperHeredity ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {dual :: mode %Unmatchable -> mode} {hasRule :: StructRule -> mode -> Type} {q :: mode} {m :: mode}.
    DualModeTheory mode ge dual hasRule ->
    Upper ge dual m ->
    ge q m ->
    Upper ge dual q
upperHeredity dmt (MkUpper gmd) gqm =
    let base = dmtBase dmt
     in MkUpper (mtTrans base gqm (mtTrans base gmd (dmtDualAnti dmt gqm)))

-- | Pairwise mode compatibility (Definition 2.4): @m # n :<=> dual m >= n@.
type Compat :: forall {mode :: Type}. (mode -> mode -> Type) -> (mode %Unmatchable -> mode) -> mode -> mode -> Type
data Compat ge dual m n where
    MkCompat :: ge (dual m) n -> Compat ge dual m n

-- | Symmetry of compatibility (Lemma 2.5): if @m # n@, then @n # m@.
compatSym ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {dual :: mode %Unmatchable -> mode} {hasRule :: StructRule -> mode -> Type} {n :: mode}.
    DualModeTheory mode ge dual hasRule ->
    foreach (m :: mode) ->
    Compat ge dual m n ->
    Compat ge dual n m
compatSym dmt m (MkCompat g) =
    case dmtDualInv dmt m of
        Refl -> MkCompat (dmtDualAnti dmt g)

-- | Upper bound on a context: @CtxBelow ge q gamma@ means @q >= n@ for every @A_n@ in @gamma@.
type CtxBelow ::
    forall {mode :: Type} {a :: Type}.
    (mode -> mode -> Type) ->
    mode ->
    [ModeAnn mode a] ->
    Type
data CtxBelow ge q gamma where
    CtxBelowNil :: CtxBelow ge q '[]
    CtxBelowCons ::
        ge q n ->
        CtxBelow ge q xs ->
        CtxBelow ge q (MkModeAnn n x : xs)

-- | Raise the upper bound of 'CtxBelow' along @p >= q@.
ctxBelowMono ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {a :: Type} {p :: mode} {q :: mode} {gamma :: [ModeAnn mode a]}.
    ModeTheory mode ge hasRule ->
    ge p q ->
    CtxBelow ge q gamma ->
    CtxBelow ge p gamma
ctxBelowMono _ _ CtxBelowNil = CtxBelowNil
ctxBelowMono mt gpq (CtxBelowCons gqn rest) =
    CtxBelowCons (mtTrans mt gpq gqn) (ctxBelowMono mt gpq rest)

-- | Combine 'CtxBelow' witnesses across list concatenation.
ctxBelowAppend ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {a :: Type} {q :: mode} {g1 :: [ModeAnn mode a]} {g2 :: [ModeAnn mode a]}.
    CtxBelow ge q g1 ->
    CtxBelow ge q g2 ->
    CtxBelow ge q (g1 ++ g2)
ctxBelowAppend CtxBelowNil b2 = b2
ctxBelowAppend (CtxBelowCons gqn rest) b2 = CtxBelowCons gqn (ctxBelowAppend rest b2)

-- | Pointwise compatibility witness: @m@ is compatible with every occurrence in @gamma@.
type CtxCompat ::
    forall {mode :: Type} {a :: Type}.
    (mode -> mode -> Type) ->
    mode ->
    [ModeAnn mode a] ->
    Type
data CtxCompat compat m gamma where
    CtxCompatNil :: CtxCompat compat m '[]
    CtxCompatCons ::
        compat m n ->
        CtxCompat compat m xs ->
        CtxCompat compat m (MkModeAnn n x : xs)

-- | Convert a context bound @gamma <= dual m@ into pairwise compatibility with @m@.
ctxBelowToCompat ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {dual :: mode %Unmatchable -> mode} {a :: Type} {m :: mode} {gamma :: [ModeAnn mode a]}.
    CtxBelow ge (dual m) gamma ->
    CtxCompat (Compat ge dual) m gamma
ctxBelowToCompat CtxBelowNil = CtxCompatNil
ctxBelowToCompat (CtxBelowCons g rest) = CtxCompatCons (MkCompat g) (ctxBelowToCompat rest)

-- | Convert pairwise compatibility with @m@ back into a context bound @gamma <= dual m@.
ctxCompatToBelow ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {dual :: mode %Unmatchable -> mode} {a :: Type} {m :: mode} {gamma :: [ModeAnn mode a]}.
    CtxCompat (Compat ge dual) m gamma ->
    CtxBelow ge (dual m) gamma
ctxCompatToBelow CtxCompatNil = CtxBelowNil
ctxCompatToBelow (CtxCompatCons (MkCompat g) rest) = CtxBelowCons g (ctxCompatToBelow rest)

-- | Combine 'CtxCompat' witnesses across list concatenation.
ctxCompatAppend ::
    forall {mode :: Type} {compat :: mode -> mode -> Type} {a :: Type} {m :: mode} {g1 :: [ModeAnn mode a]} {g2 :: [ModeAnn mode a]}.
    CtxCompat compat m g1 ->
    CtxCompat compat m g2 ->
    CtxCompat compat m (g1 ++ g2)
ctxCompatAppend CtxCompatNil c2 = c2
ctxCompatAppend (CtxCompatCons c rest) c2 = CtxCompatCons c (ctxCompatAppend rest c2)

{- | Well-formed AL sequent (Definition 2.6): every two distinct occurrences in
@gamma@ have compatible modes under @compat@ (typically @Compat ge dual@).
-}
type WfSeq ::
    forall {mode :: Type} {a :: Type}.
    (mode -> mode -> Type) ->
    [ModeAnn mode a] ->
    Type
data WfSeq compat gamma where
    WfSeqNil :: WfSeq compat '[]
    WfSeqCons ::
        CtxCompat compat m gamma ->
        WfSeq compat gamma ->
        WfSeq compat (MkModeAnn m x : gamma)

-- | Single-extension introduction (Lemma 2.7): @gamma wf@ and @gamma <= dual m@ imply @(m, x) : gamma wf@.
wfSeqExtend ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {dual :: mode %Unmatchable -> mode} {a :: Type} {m :: mode} {x :: a} {gamma :: [ModeAnn mode a]}.
    CtxBelow ge (dual m) gamma ->
    WfSeq (Compat ge dual) gamma ->
    WfSeq (Compat ge dual) (MkModeAnn m x : gamma)
wfSeqExtend cb = WfSeqCons (ctxBelowToCompat cb)

-- | Extract compatibility of the head occurrence with the tail (Lemma 2.7).
wfSeqHeadCompat ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {dual :: mode %Unmatchable -> mode} {a :: Type} {m :: mode} {x :: a} {gamma :: [ModeAnn mode a]}.
    WfSeq (Compat ge dual) (MkModeAnn m x : gamma) ->
    CtxBelow ge (dual m) gamma
wfSeqHeadCompat (WfSeqCons cc _) = ctxCompatToBelow cc

-- | Drop the head occurrence from a well-formed sequent (Lemma 2.7).
wfSeqTail ::
    forall {mode :: Type} {compat :: mode -> mode -> Type} {a :: Type} {m :: mode} {x :: a} {gamma :: [ModeAnn mode a]}.
    WfSeq compat (MkModeAnn m x : gamma) ->
    WfSeq compat gamma
wfSeqTail (WfSeqCons _ wf) = wf

-- | Cut gluing (Lemma 2.8): if @(m, x) : gamma wf@ and @(dual m, y) : delta wf@, then @gamma ++ delta wf@.
wfSeqCutGlue ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {dual :: mode %Unmatchable -> mode} {hasRule :: StructRule -> mode -> Type} {a :: Type} {x :: a} {y :: a} {gamma :: [ModeAnn mode a]} {delta :: [ModeAnn mode a]}.
    DualModeTheory mode ge dual hasRule ->
    foreach (m :: mode) ->
    WfSeq (Compat ge dual) (MkModeAnn m x : gamma) ->
    WfSeq (Compat ge dual) (MkModeAnn (dual m) y : delta) ->
    WfSeq (Compat ge dual) (gamma ++ delta)
wfSeqCutGlue dmt m (WfSeqCons ccGamma wfGamma) (WfSeqCons ccDelta wfDelta) =
    case dmtDualInv dmt m of
        Refl -> go (ctxCompatToBelow ccDelta) (ctxCompatToBelow ccGamma) wfGamma
  where
    go ::
        forall {xs :: [ModeAnn mode a]}.
        CtxBelow ge m delta ->
        CtxBelow ge (dual m) xs ->
        WfSeq (Compat ge dual) xs ->
        WfSeq (Compat ge dual) (xs ++ delta)
    go _ CtxBelowNil WfSeqNil = wfDelta
    go cbD (CtxBelowCons (gdmq :: ge (dual m) q) restCb) (WfSeqCons ccXs wfXs) =
        let gqm :: ge (dual q) m
            gqm = case dmtDualInv dmt m of
                Refl -> dmtDualAnti dmt gdmq
            ccDeltaQ = ctxBelowToCompat (ctxBelowMono (dmtBase dmt) gqm cbD)
         in WfSeqCons (ctxCompatAppend ccXs ccDeltaQ) (go cbD restCb wfXs)

{- | Structural propagation (Lemma 2.9): if @gamma <= m@ and @r in sigma(dual m)@,
then @r in sigma(dual q)@ for every @A_q in gamma@.
-}
ctxBelowDualHasRule ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {dual :: mode %Unmatchable -> mode} {hasRule :: StructRule -> mode -> Type} {a :: Type} {m :: mode} {r :: StructRule} {gamma :: [ModeAnn mode a]}.
    DualModeTheory mode ge dual hasRule ->
    CtxBelow ge m gamma ->
    hasRule r (dual m) ->
    CtxHasRule hasRule r (mapModeCtx dual gamma)
ctxBelowDualHasRule _ CtxBelowNil _ = CtxHasRuleNil
ctxBelowDualHasRule dmt (CtxBelowCons gmq rest) h =
    CtxHasRuleCons (dualStructVar dmt gmq h) (ctxBelowDualHasRule dmt rest h)

-- ---------------------------------------------------------------------------
-- 3. Dual completion and intuitionistic AL envelope
-- ---------------------------------------------------------------------------

-- | Copy polarity tag for dual completion and the intuitionistic envelope.
data Polarity
    = Pos
    | Neg
    deriving (Eq, Show)

-- | Invert a 'Polarity'.
invertPol :: Polarity -> Polarity
invertPol Pos = Neg
invertPol Neg = Pos

-- | Mode element in the disjoint sum @P+ u P-@ of two opposite copies of @mode@.
data DualCopy mode = MkDualCopy Polarity mode
    deriving (Eq, Show)

-- | Involution swapping the upper (@Pos@) and lower (@Neg@) copies.
dualCopyInv :: DualCopy mode -> DualCopy mode
dualCopyInv (MkDualCopy pol m) = MkDualCopy (invertPol pol) m

-- | Retained evaluator for 'dualCopyInv'.
dualCopyInvEval :: forall {mode :: Type}. foreach (p :: DualCopy mode) -> Inspect (dualCopyInv p)
dualCopyInvEval (MkDualCopy Pos m) = Reveal (MkDualCopy Neg m) Refl
dualCopyInvEval (MkDualCopy Neg m) = Reveal (MkDualCopy Pos m) Refl

-- | Proof that 'dualCopyInv' is an involution.
dualCopyInvId :: forall {mode :: Type}. foreach (p :: DualCopy mode) -> dualCopyInv (dualCopyInv p) :~: p
dualCopyInvId (MkDualCopy Pos _) = Refl
dualCopyInvId (MkDualCopy Neg _) = Refl

-- | Preorder of Proposition 1.2 (dual completion): no cross-comparisons between copies.
type DualCompGe :: forall {mode :: Type}. (mode -> mode -> Type) -> DualCopy mode -> DualCopy mode -> Type
data DualCompGe ge p q where
    DCGeRefl :: DualCompGe ge p p
    DCGePos :: ge m k -> DualCompGe ge (MkDualCopy Pos m) (MkDualCopy Pos k)
    DCGeNeg :: ge k m -> DualCompGe ge (MkDualCopy Neg m) (MkDualCopy Neg k)

-- | Structural signature on @P+ u P-@: @sigma_D(p+) = sigma(p)@, @sigma_D(p-) = {}@.
type DualCompHasRule ::
    forall {mode :: Type}.
    (StructRule -> mode -> Type) ->
    StructRule ->
    DualCopy mode ->
    Type
data DualCompHasRule hasRule r p where
    DCHasRulePos :: hasRule r m -> DualCompHasRule hasRule r (MkDualCopy Pos m)

-- | Lower copy modes admit no structural rules.
dualCompNegNoRule :: DualCompHasRule hasRule r (MkDualCopy Neg m) -> Void
dualCompNegNoRule h = case h of {}

-- | Proposition 1.2: dual completion of an intuitionistic 'ModeTheory' into a 'DualModeTheory'.
dualCompletion ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type}.
    ModeTheory mode ge hasRule ->
    DualModeTheory (DualCopy mode) (DualCompGe ge) dualCopyInv (DualCompHasRule hasRule)
dualCompletion mt =
    MkDualModeTheory
        { dmtBase =
            MkModeTheory
                { mtRefl = DCGeRefl
                , mtTrans = transDC
                , mtMono = monoDC
                }
        , dmtDualEval = dualCopyInvEval
        , dmtDualInv = dualCopyInvId
        , dmtDualAnti = antiDC
        }
  where
    transDC ::
        forall {p :: DualCopy mode} {q :: DualCopy mode} {r :: DualCopy mode}.
        DualCompGe ge p q ->
        DualCompGe ge q r ->
        DualCompGe ge p r
    transDC DCGeRefl g = g
    transDC g DCGeRefl = g
    transDC (DCGePos g1) (DCGePos g2) = DCGePos (mtTrans mt g1 g2)
    transDC (DCGeNeg g1) (DCGeNeg g2) = DCGeNeg (mtTrans mt g2 g1)

    monoDC ::
        forall {p :: DualCopy mode} {q :: DualCopy mode} {s :: StructRule}.
        DualCompGe ge p q ->
        DualCompHasRule hasRule s q ->
        DualCompHasRule hasRule s p
    monoDC DCGeRefl h = h
    monoDC (DCGePos g) (DCHasRulePos h) = DCHasRulePos (mtMono mt g h)
    monoDC (DCGeNeg _) h = case h of {}

    antiDC ::
        forall {p :: DualCopy mode} {q :: DualCopy mode}.
        DualCompGe ge p q ->
        DualCompGe ge (dualCopyInv q) (dualCopyInv p)
    antiDC DCGeRefl = DCGeRefl
    antiDC (DCGePos g) = DCGeNeg g
    antiDC (DCGeNeg g) = DCGePos g

-- | Forward direction of the full order embedding @p |-> p+@ in Proposition 1.2.
dualCompEmbedGe :: ge m k -> DualCompGe ge (MkDualCopy Pos m) (MkDualCopy Pos k)
dualCompEmbedGe = DCGePos

-- | Reflection direction of the full order embedding @p |-> p+@ in Proposition 1.2.
dualCompReflectGe ::
    ModeTheory mode ge hasRule ->
    DualCompGe ge (MkDualCopy Pos m) (MkDualCopy Pos k) ->
    ge m k
dualCompReflectGe mt DCGeRefl = mtRefl mt
dualCompReflectGe _ (DCGePos g) = g

-- | Dual completion has no cross-comparison @m+ >= k-@.
dualCompNoCrossPosNeg :: DualCompGe ge (MkDualCopy Pos m) (MkDualCopy Neg k) -> Void
dualCompNoCrossPosNeg g = case g of {}

-- | Dual completion has no cross-comparison @m- >= k+@.
dualCompNoCrossNegPos :: DualCompGe ge (MkDualCopy Neg m) (MkDualCopy Pos k) -> Void
dualCompNoCrossNegPos g = case g of {}

{- | Preorder of the intuitionistic AL envelope (Section 5.2.2): dual
completion plus all cross-comparisons @m+ >= k-@, with no @m- >= k+@.
-}
type IntEnvGe :: forall {mode :: Type}. (mode -> mode -> Type) -> DualCopy mode -> DualCopy mode -> Type
data IntEnvGe ge p q where
    IEGeRefl :: IntEnvGe ge p p
    IEGePos :: ge m k -> IntEnvGe ge (MkDualCopy Pos m) (MkDualCopy Pos k)
    IEGeNeg :: ge k m -> IntEnvGe ge (MkDualCopy Neg m) (MkDualCopy Neg k)
    IEGePosNeg :: IntEnvGe ge (MkDualCopy Pos m) (MkDualCopy Neg k)

-- | Intuitionistic AL envelope (Section 5.2.2) embedding any intuitionistic 'ModeTheory'.
intuitionisticEnvelope ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type}.
    ModeTheory mode ge hasRule ->
    DualModeTheory (DualCopy mode) (IntEnvGe ge) dualCopyInv (DualCompHasRule hasRule)
intuitionisticEnvelope mt =
    MkDualModeTheory
        { dmtBase =
            MkModeTheory
                { mtRefl = IEGeRefl
                , mtTrans = transIE
                , mtMono = monoIE
                }
        , dmtDualEval = dualCopyInvEval
        , dmtDualInv = dualCopyInvId
        , dmtDualAnti = antiIE
        }
  where
    transIE ::
        forall {p :: DualCopy mode} {q :: DualCopy mode} {r :: DualCopy mode}.
        IntEnvGe ge p q ->
        IntEnvGe ge q r ->
        IntEnvGe ge p r
    transIE IEGeRefl g = g
    transIE g IEGeRefl = g
    transIE (IEGePos g1) (IEGePos g2) = IEGePos (mtTrans mt g1 g2)
    transIE (IEGePos _) IEGePosNeg = IEGePosNeg
    transIE (IEGeNeg g1) (IEGeNeg g2) = IEGeNeg (mtTrans mt g2 g1)
    transIE IEGePosNeg (IEGeNeg _) = IEGePosNeg

    monoIE ::
        forall {p :: DualCopy mode} {q :: DualCopy mode} {s :: StructRule}.
        IntEnvGe ge p q ->
        DualCompHasRule hasRule s q ->
        DualCompHasRule hasRule s p
    monoIE IEGeRefl h = h
    monoIE (IEGePos g) (DCHasRulePos h) = DCHasRulePos (mtMono mt g h)
    monoIE (IEGeNeg _) h = case h of {}
    monoIE IEGePosNeg h = case h of {}

    antiIE ::
        forall {p :: DualCopy mode} {q :: DualCopy mode}.
        IntEnvGe ge p q ->
        IntEnvGe ge (dualCopyInv q) (dualCopyInv p)
    antiIE IEGeRefl = IEGeRefl
    antiIE (IEGePos g) = IEGeNeg g
    antiIE (IEGeNeg g) = IEGePos g
    antiIE IEGePosNeg = IEGePosNeg

-- | Lemma 5.3: two upper-copy conclusions are incompatible in the intuitionistic envelope.
intEnvNoTwoPos :: Compat (IntEnvGe ge) dualCopyInv (MkDualCopy Pos m) (MkDualCopy Pos k) -> Void
intEnvNoTwoPos (MkCompat g) = case g of {}

-- | Lemma 5.3: any two lower-copy assumptions are compatible in the intuitionistic envelope.
intEnvNegNegCompat :: Compat (IntEnvGe ge) dualCopyInv (MkDualCopy Neg m) (MkDualCopy Neg k)
intEnvNegNegCompat = MkCompat IEGePosNeg

-- | Lemma 5.3: compatibility @n- # m+@ extracts intuitionistic independence @n >= m@.
intEnvCompatToGe ::
    ModeTheory mode ge hasRule ->
    Compat (IntEnvGe ge) dualCopyInv (MkDualCopy Neg n) (MkDualCopy Pos m) ->
    ge n m
intEnvCompatToGe mt (MkCompat IEGeRefl) = mtRefl mt
intEnvCompatToGe _ (MkCompat (IEGePos g)) = g

-- | Lemma 5.3: intuitionistic independence @n >= m@ yields compatibility @n- # m+@.
intEnvGeToCompat ::
    ge n m ->
    Compat (IntEnvGe ge) dualCopyInv (MkDualCopy Neg n) (MkDualCopy Pos m)
intEnvGeToCompat g = MkCompat (IEGePos g)

-- | Lemma 5.3 (context direction): a well-formed envelope sequent @(m+, x) : map Neg gamma@ implies @CtxGe ge m gamma@.
intEnvSeqToCtxGe ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {a :: Type} {m :: mode} {x :: a}.
    ModeTheory mode ge hasRule ->
    foreach (gamma :: [ModeAnn mode a]) ->
    WfSeq (Compat (IntEnvGe ge) dualCopyInv) (MkModeAnn (MkDualCopy Pos m) x : mapModeCtx (MkDualCopy Neg) gamma) ->
    CtxGe ge m gamma
intEnvSeqToCtxGe mt gamma (WfSeqCons cc _) = go gamma (ctxCompatToBelow cc)
  where
    go ::
        foreach (xs :: [ModeAnn mode a]) ->
        CtxBelow (IntEnvGe ge) (MkDualCopy Neg m) (mapModeCtx (MkDualCopy Neg) xs) ->
        CtxGe ge m xs
    go [] CtxBelowNil = CtxGeNil
    go (MkModeAnn _ _ : xs) (CtxBelowCons g rest) =
        let gnm = case g of
                IEGeRefl -> mtRefl mt
                IEGeNeg g' -> g'
         in CtxGeCons gnm (go xs rest)

-- | Lemma 5.3 (reverse direction): @CtxGe ge m gamma@ builds a well-formed envelope sequent @(m+, x) : map Neg gamma@.
intEnvCtxGeToSeq ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {a :: Type} {m :: mode} {x :: a} {gamma :: [ModeAnn mode a]}.
    CtxGe ge m gamma ->
    WfSeq (Compat (IntEnvGe ge) dualCopyInv) (MkModeAnn (MkDualCopy Pos m) x : mapModeCtx (MkDualCopy Neg) gamma)
intEnvCtxGeToSeq cg = WfSeqCons (ctxBelowToCompat (toBelow cg)) (negSeqWf cg)
  where
    toBelow ::
        forall {xs :: [ModeAnn mode a]}.
        CtxGe ge m xs ->
        CtxBelow (IntEnvGe ge) (MkDualCopy Neg m) (mapModeCtx (MkDualCopy Neg) xs)
    toBelow CtxGeNil = CtxBelowNil
    toBelow (CtxGeCons gnm rest) = CtxBelowCons (IEGeNeg gnm) (toBelow rest)

    negCompat ::
        forall {q :: mode} {xs :: [ModeAnn mode a]}.
        CtxGe ge m xs ->
        CtxCompat (Compat (IntEnvGe ge) dualCopyInv) (MkDualCopy Neg q) (mapModeCtx (MkDualCopy Neg) xs)
    negCompat CtxGeNil = CtxCompatNil
    negCompat (CtxGeCons _ rest) = CtxCompatCons (MkCompat IEGePosNeg) (negCompat rest)

    negSeqWf ::
        forall {xs :: [ModeAnn mode a]}.
        CtxGe ge m xs ->
        WfSeq (Compat (IntEnvGe ge) dualCopyInv) (mapModeCtx (MkDualCopy Neg) xs)
    negSeqWf CtxGeNil = WfSeqNil
    negSeqWf (CtxGeCons _ rest) = WfSeqCons (negCompat rest) (negSeqWf rest)

-- ---------------------------------------------------------------------------
-- 4. Mode classes, Lemma 9.2, and the Proposition 9.4 boundary
-- ---------------------------------------------------------------------------

-- | Rigid mode (Definition 9.1): @sigma(dual m) = {}@, so formulas at @m@ admit neither weakening nor contraction.
type Rigid :: forall {mode :: Type}. (mode %Unmatchable -> mode) -> (StructRule -> mode -> Type) -> mode -> Type
data Rigid dual hasRule m where
    MkRigid :: (forall (r :: StructRule). hasRule r (dual m) -> Void) -> Rigid dual hasRule m

-- | Two-sided rigidity (Lemma 9.2(5)): @sigma(m) = sigma(dual m) = {}@.
type TwoSidedRigid :: forall {mode :: Type}. (mode %Unmatchable -> mode) -> (StructRule -> mode -> Type) -> mode -> Type
data TwoSidedRigid dual hasRule m where
    MkTwoSidedRigid ::
        (forall (r :: StructRule). hasRule r m -> Void) ->
        (forall (r :: StructRule). hasRule r (dual m) -> Void) ->
        TwoSidedRigid dual hasRule m

{- | Value mode (Definition 9.1): @sigma(e) = {W, C}@, @sigma(dual e) = {}@,
and @e >= dual e@. Proofs at @e@ are rigid while dual hypotheses at @dual e@
are freely reusable and mutually compatible.
-}
type ValueMode ::
    forall {mode :: Type}.
    (mode -> mode -> Type) ->
    (mode %Unmatchable -> mode) ->
    (StructRule -> mode -> Type) ->
    mode ->
    Type
data ValueMode ge dual hasRule e where
    MkValueMode ::
        { vmWeak :: hasRule SRWeak e
        , vmContr :: hasRule SRContr e
        , vmRigid :: Rigid dual hasRule e
        , vmUpper :: ge e (dual e)
        } ->
        ValueMode ge dual hasRule e

-- | Hypothesis mode (Definition 9.1): @d@ is a hypothesis mode when @dual d@ is a value mode.
type HypMode ::
    forall {mode :: Type}.
    (mode -> mode -> Type) ->
    (mode %Unmatchable -> mode) ->
    (StructRule -> mode -> Type) ->
    mode ->
    Type
data HypMode ge dual hasRule d where
    MkHypMode :: ValueMode ge dual hasRule (dual d) -> HypMode ge dual hasRule d

-- | Lemma 9.2(1): every value mode is rigid.
valueModeIsRigid :: ValueMode ge dual hasRule e -> Rigid dual hasRule e
valueModeIsRigid = vmRigid

-- | Lemma 9.2(1): every value mode is upper.
valueModeIsUpper :: ValueMode ge dual hasRule e -> Upper ge dual e
valueModeIsUpper vm = MkUpper (vmUpper vm)

-- | Lemma 9.2(1): every hypothesis mode is lower.
hypModeIsLower ::
    DualModeTheory mode ge dual hasRule ->
    foreach (d :: mode) ->
    HypMode ge dual hasRule d ->
    Lower ge dual d
hypModeIsLower dmt d (MkHypMode vm) =
    case dmtDualInv dmt d of
        Refl -> MkLower (vmUpper vm)

-- | Lemma 9.2(1): the classes of value modes and hypothesis modes are disjoint (@V cap H = {}@).
valueHypDisjoint ::
    DualModeTheory mode ge dual hasRule ->
    foreach (m :: mode) ->
    ValueMode ge dual hasRule m ->
    HypMode ge dual hasRule m ->
    Void
valueHypDisjoint dmt m vm (MkHypMode vmd) =
    case dmtDualInv dmt m of
        Refl -> case vmRigid vmd of
            MkRigid noRule -> noRule (vmWeak vm)

-- | Lemma 9.2(2): the class of value modes is upward closed (@q >= e@ and @e in V@ imply @q in V@).
valueModeUpwardClosed ::
    DualModeTheory mode ge dual hasRule ->
    ge q e ->
    ValueMode ge dual hasRule e ->
    ValueMode ge dual hasRule q
valueModeUpwardClosed dmt gqe vm =
    let base = dmtBase dmt
        MkRigid noRuleDualE = vmRigid vm
     in MkValueMode
            { vmWeak = mtMono base gqe (vmWeak vm)
            , vmContr = mtMono base gqe (vmContr vm)
            , vmRigid = MkRigid (\h -> noRuleDualE (dualStructVar dmt gqe h))
            , vmUpper = mtTrans base gqe (mtTrans base (vmUpper vm) (dmtDualAnti dmt gqe))
            }

-- | Lemma 9.2(2): the class of hypothesis modes is downward closed (@d >= n@ and @d in H@ imply @n in H@).
hypModeDownwardClosed ::
    DualModeTheory mode ge dual hasRule ->
    ge d n ->
    HypMode ge dual hasRule d ->
    HypMode ge dual hasRule n
hypModeDownwardClosed dmt gdn (MkHypMode vmd) =
    MkHypMode (valueModeUpwardClosed dmt (dmtDualAnti dmt gdn) vmd)

-- | Lemma 9.2(3): if @m@ is rigid and @m # n@, then @sigma(n) = {}@.
rigidPartner ::
    DualModeTheory mode ge dual hasRule ->
    Rigid dual hasRule m ->
    Compat ge dual m n ->
    (forall (r :: StructRule). hasRule r n -> Void)
rigidPartner dmt (MkRigid noRuleDualM) (MkCompat gdmn) h =
    noRuleDualM (mtMono (dmtBase dmt) gdmn h)

-- | Lemma 9.2(3) (equivalent form): if @m@ is rigid and @m # n@, then @dual n@ is rigid.
rigidPartnerDualRigid ::
    DualModeTheory mode ge dual hasRule ->
    foreach (n :: mode) ->
    Rigid dual hasRule m ->
    Compat ge dual m n ->
    Rigid dual hasRule (dual n)
rigidPartnerDualRigid dmt n rig compat =
    MkRigid
        ( \h -> case dmtDualInv dmt n of
            Refl -> rigidPartner dmt rig compat h
        )

-- | Witness that every occurrence in @gamma@ satisfies @hyp@ and lies below @q@.
type AllHypBelow ::
    forall {mode :: Type} {a :: Type}.
    (mode -> Type) ->
    (mode -> mode -> Type) ->
    mode ->
    [ModeAnn mode a] ->
    Type
data AllHypBelow hyp ge q gamma where
    AllHypBelowNil :: AllHypBelow hyp ge q '[]
    AllHypBelowCons ::
        hyp n ->
        ge q n ->
        AllHypBelow hyp ge q xs ->
        AllHypBelow hyp ge q (MkModeAnn n x : xs)

{- | Lemma 9.2(4) (Forced single-conclusion shape): if @(e, x) : gamma@ is a
well-formed sequent and @e in V@, then every occurrence in @gamma@ has a
hypothesis mode in @H@ below @dual e@.
-}
lemma92ForcedShape ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {dual :: mode %Unmatchable -> mode} {hasRule :: StructRule -> mode -> Type} {a :: Type} {x :: a} {gamma :: [ModeAnn mode a]}.
    DualModeTheory mode ge dual hasRule ->
    foreach (e :: mode) ->
    ValueMode ge dual hasRule e ->
    WfSeq (Compat ge dual) (MkModeAnn e x : gamma) ->
    AllHypBelow (HypMode ge dual hasRule) ge (dual e) gamma
lemma92ForcedShape dmt e vm (WfSeqCons cc _) =
    case dmtDualInv dmt e of
        Refl -> go (MkHypMode vm) (ctxCompatToBelow cc)
  where
    go ::
        forall {xs :: [ModeAnn mode a]}.
        HypMode ge dual hasRule (dual e) ->
        CtxBelow ge (dual e) xs ->
        AllHypBelow (HypMode ge dual hasRule) ge (dual e) xs
    go _ CtxBelowNil = AllHypBelowNil
    go hypDualE (CtxBelowCons gden rest) =
        AllHypBelowCons (hypModeDownwardClosed dmt gden hypDualE) gden (go hypDualE rest)

-- | Membership witness for an occurrence at mode @m@ inside a sequent @gamma@.
type InSeq :: forall {mode :: Type} {a :: Type}. [ModeAnn mode a] -> mode -> Type
data InSeq gamma m where
    InSeqHere :: InSeq (MkModeAnn m x : gamma) m
    InSeqThere :: InSeq gamma m -> InSeq (MkModeAnn n y : gamma) m

-- | Witness of two distinct occurrence positions at modes @m1@ and @m2@ in @gamma@.
type TwoInSeq :: forall {mode :: Type} {a :: Type}. [ModeAnn mode a] -> mode -> mode -> Type
data TwoInSeq gamma m1 m2 where
    TwoInSeqHead :: InSeq gamma m2 -> TwoInSeq (MkModeAnn m1 x : gamma) m1 m2
    TwoInSeqTail :: TwoInSeq gamma m1 m2 -> TwoInSeq (MkModeAnn n y : gamma) m1 m2

-- | Extract the mode bound for a member of a 'CtxBelow' context.
inSeqBelow :: InSeq gamma n -> CtxBelow ge q gamma -> ge q n
inSeqBelow InSeqHere (CtxBelowCons g _) = g
inSeqBelow (InSeqThere p) (CtxBelowCons _ rest) = inSeqBelow p rest

{- | Lemma 9.2(4) (At most one conclusion): no well-formed sequent contains
two distinct occurrences at value modes.
-}
lemma92AtMostOneValue ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {dual :: mode %Unmatchable -> mode} {hasRule :: StructRule -> mode -> Type} {a :: Type} {gamma :: [ModeAnn mode a]}.
    DualModeTheory mode ge dual hasRule ->
    foreach (e1 :: mode) (e2 :: mode) ->
    WfSeq (Compat ge dual) gamma ->
    TwoInSeq gamma e1 e2 ->
    ValueMode ge dual hasRule e1 ->
    ValueMode ge dual hasRule e2 ->
    Void
lemma92AtMostOneValue _ _ _ WfSeqNil two _ _ = case two of {}
lemma92AtMostOneValue dmt e1 e2 (WfSeqCons cc _) (TwoInSeqHead inRest) vm1 vm2 =
    let g = inSeqBelow inRest (ctxCompatToBelow cc)
        hypDualE1 :: HypMode ge dual hasRule (dual e1)
        hypDualE1 = case dmtDualInv dmt e1 of
            Refl -> MkHypMode vm1
        hypE2 = hypModeDownwardClosed dmt g hypDualE1
     in valueHypDisjoint dmt e2 vm2 hypE2
lemma92AtMostOneValue dmt e1 e2 (WfSeqCons _ wfRest) (TwoInSeqTail rest) vm1 vm2 =
    lemma92AtMostOneValue dmt e1 e2 wfRest rest vm1 vm2

-- | Lemma 9.2(5): no two-sided rigid mode is a value mode.
twoSidedRigidNotValue :: TwoSidedRigid dual hasRule m -> ValueMode ge dual hasRule m -> Void
twoSidedRigidNotValue (MkTwoSidedRigid noM _) vm = noM (vmWeak vm)

-- | Lemma 9.2(5): no two-sided rigid mode is a hypothesis mode.
twoSidedRigidNotHyp :: TwoSidedRigid dual hasRule m -> HypMode ge dual hasRule m -> Void
twoSidedRigidNotHyp (MkTwoSidedRigid _ noDualM) (MkHypMode vmd) = noDualM (vmWeak vmd)

{- | Hypothesis of Proposition 9.4 (Lafont's structural critical pair): weakening
is available on both @m@ and @dual m@, so cutting @W_m(D_0)@ against
@W_{dual m}(D_1)@ has two distinct reducts.
-}
type BothWeak :: forall {mode :: Type}. (StructRule -> mode -> Type) -> (mode %Unmatchable -> mode) -> mode -> Type
data BothWeak hasRule dual m where
    MkBothWeak :: hasRule SRWeak m -> hasRule SRWeak (dual m) -> BothWeak hasRule dual m

-- | A rigid mode never admits a Proposition 9.4 structural critical pair.
rigidNoCriticalPair :: Rigid dual hasRule m -> BothWeak hasRule dual m -> Void
rigidNoCriticalPair (MkRigid noDual) (MkBothWeak _ wDual) = noDual wDual

-- | A value mode never admits a Proposition 9.4 structural critical pair.
valueModeNoCriticalPair :: ValueMode ge dual hasRule e -> BothWeak hasRule dual e -> Void
valueModeNoCriticalPair vm = rigidNoCriticalPair (vmRigid vm)

-- | A hypothesis mode never admits a Proposition 9.4 structural critical pair.
hypModeNoCriticalPair ::
    DualModeTheory mode ge dual hasRule ->
    foreach (d :: mode) ->
    HypMode ge dual hasRule d ->
    BothWeak hasRule dual d ->
    Void
hypModeNoCriticalPair dmt d (MkHypMode vmd) (MkBothWeak wD _) =
    case dmtDualInv dmt d of
        Refl -> case vmRigid vmd of
            MkRigid noDualDualD -> noDualDualD wD

-- | Single-mode classical logic @LK@ contrasting Proposition 9.4 against value modes.
data LKMode = ModeK
    deriving (Eq, Show)

-- | Trivial preorder on 'LKMode'.
type LKGe :: LKMode -> LKMode -> Type
data LKGe m k where
    LKGeRefl :: LKGe m m

-- | Self-dual involution on 'LKMode'.
lkDual :: LKMode -> LKMode
lkDual ModeK = ModeK

-- | Structural permissions of 'LKMode': @sigma(ModeK) = {W, C}@.
type LKHasRule :: StructRule -> LKMode -> Type
data LKHasRule r m where
    LKHasRuleAll :: LKHasRule r ModeK

-- | Retained evaluator for 'lkDual'.
lkDualEval :: foreach (m :: LKMode) -> Inspect (lkDual m)
lkDualEval ModeK = Reveal ModeK Refl

-- | Proof that 'lkDual' is an involution.
lkDualInv :: foreach (m :: LKMode) -> lkDual (lkDual m) :~: m
lkDualInv ModeK = Refl

-- | Verified single-mode classical dual mode theory @LK@.
lkDualModeTheory :: DualModeTheory LKMode LKGe lkDual LKHasRule
lkDualModeTheory =
    MkDualModeTheory
        { dmtBase =
            MkModeTheory
                { mtRefl = LKGeRefl
                , mtTrans = \LKGeRefl g -> g
                , mtMono = \LKGeRefl h -> h
                }
        , dmtDualEval = lkDualEval
        , dmtDualInv = lkDualInv
        , dmtDualAnti = \LKGeRefl -> LKGeRefl
        }

-- | Classical @LK@ satisfies Proposition 9.4's structural critical pair condition @W in sigma(k) cap sigma(dual k)@.
lkBothWeak :: BothWeak LKHasRule lkDual ModeK
lkBothWeak = MkBothWeak LKHasRuleAll LKHasRuleAll

-- | Classical @LK@ has no value modes (@V = {}@).
lkNoValueMode :: ValueMode LKGe lkDual LKHasRule ModeK -> Void
lkNoValueMode vm = valueModeNoCriticalPair vm lkBothWeak

-- ---------------------------------------------------------------------------
-- 5. Proposition 9.26: universe levels cannot be strict order gaps
-- ---------------------------------------------------------------------------

-- | Mutual preorder equivalence @m >= k@ and @k >= m@.
type ModeEquiv :: forall {mode :: Type}. (mode -> mode -> Type) -> mode -> mode -> Type
data ModeEquiv ge m k where
    MkModeEquiv :: ge m k -> ge k m -> ModeEquiv ge m k

-- | Equality of structural permission sets @sigma(m) = sigma(k)@.
type SameStructSig :: forall {mode :: Type}. (StructRule -> mode -> Type) -> mode -> mode -> Type
data SameStructSig hasRule m k where
    MkSameStructSig :: PermSub hasRule m k -> PermSub hasRule k m -> SameStructSig hasRule m k

{- | Proposition 9.26 (single-pair step): if a well-formed sequent contains a
hypothesis at @dual ei@ and a conclusion at @ej@, then @ei >= ej@.
-}
prop926CompatGivesOrder ::
    DualModeTheory mode ge dual hasRule ->
    foreach (ei :: mode) ->
    Compat ge dual (dual ei) ej ->
    ge ei ej
prop926CompatGivesOrder dmt ei (MkCompat g) =
    case dmtDualInv dmt ei of
        Refl -> g

{- | Proposition 9.26 (universe level collapse): if every pair of universe
levels @(i, j)@ can coexist as a level-@i@ hypothesis alongside a level-@j@
conclusion, then @lvlMode i@ and @lvlMode j@ are equivalent in the preorder
and carry identical structural signatures.
-}
prop926LevelsCollapse ::
    forall {lvl :: Type} {mode :: Type} {ge :: mode -> mode -> Type} {dual :: mode %Unmatchable -> mode} {hasRule :: StructRule -> mode -> Type}.
    foreach (lvlMode :: lvl -> mode) ->
    DualModeTheory mode ge dual hasRule ->
    (foreach (i :: lvl) (j :: lvl) -> Compat ge dual (dual (lvlMode i)) (lvlMode j)) ->
    foreach (i :: lvl) (j :: lvl) ->
    (ModeEquiv ge (lvlMode i) (lvlMode j), SameStructSig hasRule (lvlMode i) (lvlMode j))
prop926LevelsCollapse lvlMode dmt allCompat i j =
    let gij = prop926CompatGivesOrder dmt (lvlMode i) (allCompat i j)
        gji = prop926CompatGivesOrder dmt (lvlMode j) (allCompat j i)
        base = dmtBase dmt
        eqOrder = MkModeEquiv gij gji
        eqSig = MkSameStructSig (MkPermSub (mtMono base gji)) (MkPermSub (mtMono base gij))
     in (eqOrder, eqSig)

{- | Proposition 9.26 (no strict order gap): if @e0@ and @e1@ have a strict
order gap (@not (e1 >= e0)@), then no well-formed sequent can combine a
level-1 hypothesis @dual e1@ with a level-0 conclusion @e0@.
-}
prop926NoStrictGap ::
    DualModeTheory mode ge dual hasRule ->
    foreach (e1 :: mode) ->
    (ge e1 e0 -> Void) ->
    Compat ge dual (dual e1) e0 ->
    Void
prop926NoStrictGap dmt e1 noGe compat =
    noGe (prop926CompatGivesOrder dmt e1 compat)

-- ---------------------------------------------------------------------------
-- 6. Dual mode theory homomorphisms
-- ---------------------------------------------------------------------------

{- | Morphism of dual mode theories preserving the preorder, involution,
structural signature, and value modes (as used in Lemma 9.37).
-}
type DualModeHom ::
    forall {m1 :: Type} {m2 :: Type}.
    (m1 -> m1 -> Type) ->
    (m1 %Unmatchable -> m1) ->
    (StructRule -> m1 -> Type) ->
    (m2 -> m2 -> Type) ->
    (m2 %Unmatchable -> m2) ->
    (StructRule -> m2 -> Type) ->
    (m1 %Unmatchable -> m2) ->
    Type
data DualModeHom ge1 dual1 hr1 ge2 dual2 hr2 f where
    MkDualModeHom ::
        { homGe :: forall {a :: m1} {b :: m1}. ge1 a b -> ge2 (f a) (f b)
        , homDual :: foreach (a :: m1) -> f (dual1 a) :~: dual2 (f a)
        , homHasRule :: forall {r :: StructRule} {a :: m1}. hr1 r a -> hr2 r (f a)
        , homValue :: foreach (a :: m1) -> ValueMode ge1 dual1 hr1 a -> ValueMode ge2 dual2 hr2 (f a)
        } ->
        DualModeHom ge1 dual1 hr1 ge2 dual2 hr2 f

-- | Every 'DualModeHom' preserves pairwise compatibility @m # n@.
homPreservesCompat ::
    DualModeHom ge1 dual1 hr1 ge2 dual2 hr2 f ->
    foreach (m :: m1) ->
    Compat ge1 dual1 m n ->
    Compat ge2 dual2 (f m) (f n)
homPreservesCompat hom m (MkCompat g) =
    case homDual hom m of
        Refl -> MkCompat (homGe hom g)

-- | Every 'DualModeHom' preserves 'CtxBelow'.
homPreservesCtxBelow ::
    DualModeHom ge1 dual1 hr1 ge2 dual2 hr2 f ->
    CtxBelow ge1 q gamma ->
    CtxBelow ge2 (f q) (mapModeCtx f gamma)
homPreservesCtxBelow _ CtxBelowNil = CtxBelowNil
homPreservesCtxBelow hom (CtxBelowCons g rest) =
    CtxBelowCons (homGe hom g) (homPreservesCtxBelow hom rest)

-- | Every 'DualModeHom' preserves well-formed sequents 'WfSeq'.
homPreservesWfSeq ::
    forall {m1 :: Type} {m2 :: Type} {ge1 :: m1 -> m1 -> Type} {dual1 :: m1 %Unmatchable -> m1} {hr1 :: StructRule -> m1 -> Type} {ge2 :: m2 -> m2 -> Type} {dual2 :: m2 %Unmatchable -> m2} {hr2 :: StructRule -> m2 -> Type} {f :: m1 %Unmatchable -> m2} {a :: Type}.
    DualModeHom ge1 dual1 hr1 ge2 dual2 hr2 f ->
    foreach (gamma :: [ModeAnn m1 a]) ->
    WfSeq (Compat ge1 dual1) gamma ->
    WfSeq (Compat ge2 dual2) (mapModeCtx f gamma)
homPreservesWfSeq _ [] WfSeqNil = WfSeqNil
homPreservesWfSeq hom (MkModeAnn m _ : xs) (WfSeqCons cc wf) =
    case homDual hom m of
        Refl -> WfSeqCons (ctxBelowToCompat (homPreservesCtxBelow hom (ctxCompatToBelow cc))) (homPreservesWfSeq hom xs wf)

-- | Every 'DualModeHom' preserves hypothesis modes.
homPreservesHyp ::
    DualModeTheory m1 ge1 dual1 hr1 ->
    DualModeHom ge1 dual1 hr1 ge2 dual2 hr2 f ->
    foreach (d :: m1) ->
    HypMode ge1 dual1 hr1 d ->
    HypMode ge2 dual2 hr2 (f d)
homPreservesHyp dmt1 hom d (MkHypMode vmd) =
    case dmtDualEval dmt1 d of
        Reveal dd Refl -> case homDual hom d of
            Refl -> MkHypMode (homValue hom dd vmd)

-- ---------------------------------------------------------------------------
-- 7. Classical linear logic mode theory and Ghost Doubling M_G
-- ---------------------------------------------------------------------------

-- | Modes of classical linear adjoint logic @LL@: unrestricted @u@, linear @l@, consumer @c@.
data LLMode
    = LLU
    | LLL
    | LLC
    deriving (Eq, Show)

-- | Preorder on 'LLMode': @LLU >= LLL >= LLC@.
type LLGe :: LLMode -> LLMode -> Type
data LLGe m k where
    LLGeRefl :: LLGe m m
    LLGeUL :: LLGe LLU LLL
    LLGeLC :: LLGe LLL LLC
    LLGeUC :: LLGe LLU LLC

-- | Involution on 'LLMode': @dual u = c@, @dual c = u@, @dual l = l@.
llDual :: LLMode -> LLMode
llDual LLU = LLC
llDual LLL = LLL
llDual LLC = LLU

-- | Structural permissions of 'LLMode': @sigma(u) = {W, C}@, @sigma(l) = sigma(c) = {}@.
type LLHasRule :: StructRule -> LLMode -> Type
data LLHasRule r m where
    LLWeakU :: LLHasRule SRWeak LLU
    LLContrU :: LLHasRule SRContr LLU

-- | Retained evaluator for 'llDual'.
llDualEval :: foreach (m :: LLMode) -> Inspect (llDual m)
llDualEval LLU = Reveal LLC Refl
llDualEval LLL = Reveal LLL Refl
llDualEval LLC = Reveal LLU Refl

-- | Proof that 'llDual' is an involution.
llDualInv :: foreach (m :: LLMode) -> llDual (llDual m) :~: m
llDualInv LLU = Refl
llDualInv LLL = Refl
llDualInv LLC = Refl

-- | Verified dual mode theory for classical linear adjoint logic @LL@.
llDualModeTheory :: DualModeTheory LLMode LLGe llDual LLHasRule
llDualModeTheory =
    MkDualModeTheory
        { dmtBase =
            MkModeTheory
                { mtRefl = LLGeRefl
                , mtTrans = transLL
                , mtMono = monoLL
                }
        , dmtDualEval = llDualEval
        , dmtDualInv = llDualInv
        , dmtDualAnti = antiLL
        }
  where
    transLL :: LLGe m k -> LLGe k r -> LLGe m r
    transLL LLGeRefl g = g
    transLL g LLGeRefl = g
    transLL LLGeUL LLGeLC = LLGeUC

    monoLL :: LLGe m k -> LLHasRule r k -> LLHasRule r m
    monoLL LLGeRefl h = h
    monoLL LLGeUL h = case h of {}
    monoLL LLGeLC h = case h of {}
    monoLL LLGeUC h = case h of {}

    antiLL :: LLGe m k -> LLGe (llDual k) (llDual m)
    antiLL LLGeRefl = LLGeRefl
    antiLL LLGeUL = LLGeLC
    antiLL LLGeLC = LLGeUL
    antiLL LLGeUC = LLGeUC

-- | In @LL@, @u@ is a value mode.
llValueU :: ValueMode LLGe llDual LLHasRule LLU
llValueU =
    MkValueMode
        { vmWeak = LLWeakU
        , vmContr = LLContrU
        , vmRigid = MkRigid (\h -> case h of {})
        , vmUpper = LLGeUC
        }

-- | In @LL@, @c@ is a hypothesis mode.
llHypC :: HypMode LLGe llDual LLHasRule LLC
llHypC = MkHypMode llValueU

-- | In @LL@, the linear mode @l@ is rigid on both sides.
llLinearTwoSidedRigid :: TwoSidedRigid llDual LLHasRule LLL
llLinearTwoSidedRigid = MkTwoSidedRigid (\h -> case h of {}) (\h -> case h of {})

{- | Modes of the Ghost Doubling mode theory @M_G@ (Definition 9.36):
cartesian ghost value mode @u_0@, live linear mode @l@, erased ghost linear
mode @l_0@, and cartesian hypothesis mode @c_0@.
-}
data GhostMode
    = GMU0
    | GML
    | GML0
    | GMC0
    deriving (Eq, Show)

-- | Preorder on 'GhostMode': @u_0 >= l >= c_0@ and @u_0 >= l_0 >= c_0@, with no comparison between @l@ and @l_0@.
type GhostGe :: GhostMode -> GhostMode -> Type
data GhostGe m k where
    GGRefl :: GhostGe m m
    GGU0L :: GhostGe GMU0 GML
    GGU0L0 :: GhostGe GMU0 GML0
    GGLC0 :: GhostGe GML GMC0
    GGL0C0 :: GhostGe GML0 GMC0
    GGU0C0 :: GhostGe GMU0 GMC0

-- | Involution on 'GhostMode': @dual u_0 = c_0@, @dual c_0 = u_0@, @dual l = l@, @dual l_0 = l_0@.
ghostDual :: GhostMode -> GhostMode
ghostDual GMU0 = GMC0
ghostDual GML = GML
ghostDual GML0 = GML0
ghostDual GMC0 = GMU0

-- | Structural permissions of 'GhostMode': @sigma(u_0) = {W, C}@, all other signatures empty.
type GhostHasRule :: StructRule -> GhostMode -> Type
data GhostHasRule r m where
    GHRWeakU0 :: GhostHasRule SRWeak GMU0
    GHRContrU0 :: GhostHasRule SRContr GMU0

-- | Retained evaluator for 'ghostDual'.
ghostDualEval :: foreach (m :: GhostMode) -> Inspect (ghostDual m)
ghostDualEval GMU0 = Reveal GMC0 Refl
ghostDualEval GML = Reveal GML Refl
ghostDualEval GML0 = Reveal GML0 Refl
ghostDualEval GMC0 = Reveal GMU0 Refl

-- | Proof that 'ghostDual' is an involution.
ghostDualInv :: foreach (m :: GhostMode) -> ghostDual (ghostDual m) :~: m
ghostDualInv GMU0 = Refl
ghostDualInv GML = Refl
ghostDualInv GML0 = Refl
ghostDualInv GMC0 = Refl

-- | Verified Ghost Doubling dual mode theory @M_G@ (Definition 9.36, Lemma 9.37).
ghostModeTheory :: DualModeTheory GhostMode GhostGe ghostDual GhostHasRule
ghostModeTheory =
    MkDualModeTheory
        { dmtBase =
            MkModeTheory
                { mtRefl = GGRefl
                , mtTrans = transGG
                , mtMono = monoGG
                }
        , dmtDualEval = ghostDualEval
        , dmtDualInv = ghostDualInv
        , dmtDualAnti = antiGG
        }
  where
    transGG :: GhostGe m k -> GhostGe k r -> GhostGe m r
    transGG GGRefl g = g
    transGG g GGRefl = g
    transGG GGU0L GGLC0 = GGU0C0
    transGG GGU0L0 GGL0C0 = GGU0C0

    monoGG :: GhostGe m k -> GhostHasRule r k -> GhostHasRule r m
    monoGG GGRefl h = h
    monoGG GGU0L h = case h of {}
    monoGG GGU0L0 h = case h of {}
    monoGG GGLC0 h = case h of {}
    monoGG GGL0C0 h = case h of {}
    monoGG GGU0C0 h = case h of {}

    antiGG :: GhostGe m k -> GhostGe (ghostDual k) (ghostDual m)
    antiGG GGRefl = GGRefl
    antiGG GGU0L = GGLC0
    antiGG GGU0L0 = GGL0C0
    antiGG GGLC0 = GGU0L
    antiGG GGL0C0 = GGU0L0
    antiGG GGU0C0 = GGU0C0

-- | Lemma 9.37: @u_0@ is a value mode in @M_G@.
ghostValueU0 :: ValueMode GhostGe ghostDual GhostHasRule GMU0
ghostValueU0 =
    MkValueMode
        { vmWeak = GHRWeakU0
        , vmContr = GHRContrU0
        , vmRigid = MkRigid (\h -> case h of {})
        , vmUpper = GGU0C0
        }

-- | Lemma 9.37: @u_0@ is the unique value mode of @M_G@ (@V = {u_0}@).
ghostOnlyValueU0 :: foreach (m :: GhostMode) -> ValueMode GhostGe ghostDual GhostHasRule m -> m :~: GMU0
ghostOnlyValueU0 GMU0 _ = Refl
ghostOnlyValueU0 GML vm = case vmWeak vm of {}
ghostOnlyValueU0 GML0 vm = case vmWeak vm of {}
ghostOnlyValueU0 GMC0 vm = case vmWeak vm of {}

-- | Lemma 9.37: @c_0@ is a hypothesis mode in @M_G@.
ghostHypC0 :: HypMode GhostGe ghostDual GhostHasRule GMC0
ghostHypC0 = MkHypMode ghostValueU0

-- | Lemma 9.37: @c_0@ is the unique hypothesis mode of @M_G@ (@H = {c_0}@).
ghostOnlyHypC0 :: foreach (m :: GhostMode) -> HypMode GhostGe ghostDual GhostHasRule m -> m :~: GMC0
ghostOnlyHypC0 GMU0 (MkHypMode vm) = case vmWeak vm of {}
ghostOnlyHypC0 GML (MkHypMode vm) = case vmWeak vm of {}
ghostOnlyHypC0 GML0 (MkHypMode vm) = case vmWeak vm of {}
ghostOnlyHypC0 GMC0 _ = Refl

-- | Lemma 9.37: live linear mode @l@ is rigid on both sides.
ghostLTwoSidedRigid :: TwoSidedRigid ghostDual GhostHasRule GML
ghostLTwoSidedRigid = MkTwoSidedRigid (\h -> case h of {}) (\h -> case h of {})

-- | Lemma 9.37: erased ghost mode @l_0@ is rigid on both sides.
ghostL0TwoSidedRigid :: TwoSidedRigid ghostDual GhostHasRule GML0
ghostL0TwoSidedRigid = MkTwoSidedRigid (\h -> case h of {}) (\h -> case h of {})

-- | Lemma 9.37: live linear mode @l@ is compatible with ghost hypothesis mode @c_0@.
ghostCompatLC0 :: Compat GhostGe ghostDual GML GMC0
ghostCompatLC0 = MkCompat GGLC0

-- | Lemma 9.37: erased ghost mode @l_0@ is compatible with ghost hypothesis mode @c_0@.
ghostCompatL0C0 :: Compat GhostGe ghostDual GML0 GMC0
ghostCompatL0C0 = MkCompat GGL0C0

-- | Live linear mode @l@ is compatible with itself.
ghostCompatLL :: Compat GhostGe ghostDual GML GML
ghostCompatLL = MkCompat GGRefl

-- | Erased ghost mode @l_0@ is compatible with itself.
ghostCompatL0L0 :: Compat GhostGe ghostDual GML0 GML0
ghostCompatL0L0 = MkCompat GGRefl

-- | Lemma 9.37: @l@ and @l_0@ are incompatible (@l # l_0@ is uninhabited).
ghostIncompatLL0 :: Compat GhostGe ghostDual GML GML0 -> Void
ghostIncompatLL0 (MkCompat g) = case g of {}

-- | Lemma 9.37: @l_0@ and @l@ are incompatible (@l_0 # l@ is uninhabited).
ghostIncompatL0L :: Compat GhostGe ghostDual GML0 GML -> Void
ghostIncompatL0L (MkCompat g) = case g of {}

-- | Value mode @u_0@ is incompatible with live linear mode @l@.
ghostIncompatU0L :: Compat GhostGe ghostDual GMU0 GML -> Void
ghostIncompatU0L (MkCompat g) = case g of {}

-- | Value mode @u_0@ is incompatible with erased ghost mode @l_0@.
ghostIncompatU0L0 :: Compat GhostGe ghostDual GMU0 GML0 -> Void
ghostIncompatU0L0 (MkCompat g) = case g of {}

-- | Inclusion / forgetful mode map @kappa : M_G -> LL@ (Lemma 9.37): @u_0 |-> u@, @c_0 |-> c@, @l, l_0 |-> l@.
ghostKappa :: GhostMode -> LLMode
ghostKappa GMU0 = LLU
ghostKappa GML = LLL
ghostKappa GML0 = LLL
ghostKappa GMC0 = LLC

-- | Proof that 'ghostKappa' commutes with duality.
ghostKappaDual :: foreach (m :: GhostMode) -> ghostKappa (ghostDual m) :~: llDual (ghostKappa m)
ghostKappaDual GMU0 = Refl
ghostKappaDual GML = Refl
ghostKappaDual GML0 = Refl
ghostKappaDual GMC0 = Refl

-- | Lemma 9.37: @kappa : M_G -> LL@ is a dual mode theory homomorphism preserving order, duality, permissions, and value modes.
ghostKappaHom :: DualModeHom GhostGe ghostDual GhostHasRule LLGe llDual LLHasRule ghostKappa
ghostKappaHom =
    MkDualModeHom
        { homGe = \g -> case g of
            GGRefl -> LLGeRefl
            GGU0L -> LLGeUL
            GGU0L0 -> LLGeUL
            GGLC0 -> LLGeLC
            GGL0C0 -> LLGeLC
            GGU0C0 -> LLGeUC
        , homDual = ghostKappaDual
        , homHasRule = \h -> case h of
            GHRWeakU0 -> LLWeakU
            GHRContrU0 -> LLContrU
        , homValue = \m vm -> case ghostOnlyValueU0 m vm of
            Refl -> llValueU
        }

-- | Erasure mode map @epsilon : M_G -> M_G@ (Lemma 9.37): @l |-> l_0@, identity elsewhere.
ghostErase :: GhostMode -> GhostMode
ghostErase GMU0 = GMU0
ghostErase GML = GML0
ghostErase GML0 = GML0
ghostErase GMC0 = GMC0

-- | Proof that 'ghostErase' commutes with duality.
ghostEraseDual :: foreach (m :: GhostMode) -> ghostErase (ghostDual m) :~: ghostDual (ghostErase m)
ghostEraseDual GMU0 = Refl
ghostEraseDual GML = Refl
ghostEraseDual GML0 = Refl
ghostEraseDual GMC0 = Refl

-- | Lemma 9.37: @epsilon : M_G -> M_G@ is a dual mode theory endomorphism preserving order, duality, permissions, and value modes.
ghostEraseHom :: DualModeHom GhostGe ghostDual GhostHasRule GhostGe ghostDual GhostHasRule ghostErase
ghostEraseHom =
    MkDualModeHom
        { homGe = \g -> case g of
            GGRefl -> GGRefl
            GGU0L -> GGU0L0
            GGU0L0 -> GGU0L0
            GGLC0 -> GGL0C0
            GGL0C0 -> GGL0C0
            GGU0C0 -> GGU0C0
        , homDual = ghostEraseDual
        , homHasRule = \h -> case h of
            GHRWeakU0 -> GHRWeakU0
            GHRContrU0 -> GHRContrU0
        , homValue = \m vm -> case ghostOnlyValueU0 m vm of
            Refl -> ghostValueU0
        }

-- | Erasure is idempotent: @epsilon (epsilon m) == epsilon m@.
ghostEraseIdem :: foreach (m :: GhostMode) -> ghostErase (ghostErase m) :~: ghostErase m
ghostEraseIdem GMU0 = Refl
ghostEraseIdem GML = Refl
ghostEraseIdem GML0 = Refl
ghostEraseIdem GMC0 = Refl

-- | Inclusion @kappa@ factors through erasure @epsilon@: @kappa (epsilon m) == kappa m@.
ghostKappaAfterErase :: foreach (m :: GhostMode) -> ghostKappa (ghostErase m) :~: ghostKappa m
ghostKappaAfterErase GMU0 = Refl
ghostKappaAfterErase GML = Refl
ghostKappaAfterErase GML0 = Refl
ghostKappaAfterErase GMC0 = Refl

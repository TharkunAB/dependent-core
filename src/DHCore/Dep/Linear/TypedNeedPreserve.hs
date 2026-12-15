{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Deep binder-crossing call-by-need dereference, spent-cell-aware evaluation
congruences, and unified single-step and multi-step operational preservation
over the 'MultAppTree' fragment.

See Note [Deep binder-crossing dereference and operational preservation].
-}
module DHCore.Dep.Linear.TypedNeedPreserve (
    -- * Slot-indexed usage algebra for deep focus
    shiftEN (..),
    eraseShiftEN,
    shiftNShift0,
    freshShiftEN,
    replaceSlotAt (..),
    zerosPrefix (..),
    FocusEnv (..),

    -- * Deep binder-crossing dereference
    NeedDeepFocus (..),
    replaceDeepFocusHead (..),
    deepFocusErases,
    replaceDeepFocusIndex,
    replaceDeepFocusTyping,
    preserveNeedDeepDeref,
    preserveManyNeedDeepDeref,
    preserveNeedDeepDerefEval,
    preserveManyNeedDeepDerefEval,
    preserveNeedBodyForceEval,

    -- * Spent-cell-aware evaluation usage and congruences
    NeedEvalUse (..),
    fromNeedBodyUse,
    collapseLiveNeedEvalUse,
    needEvalUseLen,
    needEvalUseBF,
    spentOneEvalNotDemanded,
    NeedEvalState (..),
    NeedEvalStep (..),
    liveToEvalStep,
    bodyToEvalStep,
    preserveNeedEvalAppL,
    preserveNeedEvalAppRL,
    preserveNeedEvalTApp,
    preserveNeedEvalCoApp,
    preserveNeedEvalCoAppR,
    preserveNeedEvalSizeOrdApp,
    preserveNeedEvalCase,
    preserveNeedEvalCaseMatch,
    preserveNeedEvalCaseSolo,
    preserveNeedEvalCaseR,
    preserveNeedEvalIntAddLeft,
    preserveNeedEvalIntAddRight,
    preserveNeedEvalCaseLit,
    preserveNeedEvalLetBodyLive,
    preserveNeedEvalLetBodySpent,

    -- * Unified single-step and multi-step operational preservation
    TypedNeedStep (..),
    evalTypedNeedStep,
    typedNeedPreserve,
    TypedNeedTrace (..),
    typedNeedPreserveStar,
) where

import DHCore.Arith (LE (LESucc, LEZero))
import DHCore.Dep.Context (Insert (InsZ), lookupEntryUnique)
import DHCore.Dep.Ends (applyOrd (..))
import DHCore.Dep.EraseThm.CallByNeed (
    NeedCtx (NCApp, NCCase, NCCaseLit, NCCoApp, NCHole, NCIntAddLeft, NCIntAddRight, NCLet, NCLetRhs, NCUnbox),
    NeedCtxReady,
    NeedStep (..),
    NeedStepsTo,
    ctxDepth (..),
    fillNeedCtx (..),
    plusSuccR,
    plusZeroR,
    shiftN (..),
 )
import DHCore.Dep.EraseThm.Runtime (RTerm (..), shiftRTerm (..))
import DHCore.Dep.EraseThm.Step (RValue, eraseShift, eraseTerm (..), eraseTerms (..))
import DHCore.Dep.Fresh (
    FreshE,
    FreshTy,
    LetIndexOk (LetIndexFresh, LetIndexMany),
    TypeUnusedE (TUApp, TUCase, TUCaseLit, TUCaseMatch, TUCaseSolo, TUCoApp, TUCoAppR, TUIntAdd, TULet, TUSizeOrdApp, TUTApp),
    freshShiftE,
    freshShiftedE,
    freshToTypeUnusedE,
 )
import DHCore.Dep.Linear.Mult (
    BotFree (BFMult, BFZero),
    Mult (MMany, MMul, MOne, MVar),
    SubMult (SMMany, SMRefl),
    SubUsage (SUMult, SUZero),
    Usage (UMult, UZero),
    botFreeAdd,
    botFreeScale,
    mMul (..),
    notManyLeOne,
    subUsageMany,
    subUsageTrans,
    uAdd (..),
    uAddAssoc,
    uAddZeroR,
    uScale (..),
 )
import DHCore.Dep.Linear.Preserve (sameLenR, uScaleZeroEq)
import DHCore.Dep.Linear.TypedNeed (
    LetBodySpine (..),
    LiveNeedStep (LiveNeedStep),
    MultAppTree,
    NeedBodyStep (NeedBodyStep),
    NeedBodyUse (NeedBodyLet, NeedBodyLive, NeedBodySpent),
    NeedSlotStep,
    SpentOneBody (SpentOneBody),
    letBodySpineErases,
    multTreeUsage,
    needBodySpineNotUnused,
    preserveNeedBeta,
    preserveNeedConField,
    preserveNeedFix,
    preserveNeedIntAddValues,
    scaleOneBudget,
 )
import DHCore.Dep.Linear.TypedNeedRetained (
    preserveNeedCase,
    preserveNeedCaseMatch,
    preserveNeedCaseR,
    preserveNeedRetainedBeta,
 )
import DHCore.Dep.Linear.TypedNeedWeaken (
    preserveNeedBodyForce,
    weakenMultAppTreeZero,
 )
import DHCore.Dep.Linear.TypedUsage (
    MultOfTy (MOMany),
    TypedAltsRUsageOk,
    TypedAltsUsageOk,
    TypedLitAltsUsageOk,
    TypedUsageOk (..),
    letIndexToTermVarOk,
    typedAltsRUsageBF,
    typedAltsRUsageLen,
    typedAltsUsageBF,
    typedAltsUsageLen,
    typedLitAltsUsageBF,
    typedLitAltsUsageLen,
    typedUsageBF,
    typedUsageLen,
 )
import DHCore.Dep.Linear.Usage (
    BotFreeCtx (BFCCons, BFCNil),
    LetTermVarOk (LTVMany, LTVUnused),
    SameLen (SameLenCons, SameLenNil),
    SubCtx (SCCons, SCNil),
    UsageCtx,
    addCtx (..),
    addCtxAssoc,
    addCtxBF,
    addCtxComm,
    addCtxLen,
    addCtxZeroL,
    sameLenSym,
    sameLenTrans,
    scaleCtx (..),
    scaleCtxBF,
    scaleCtxLen,
    scaleUCtxMultEq,
    singleCtx (..),
    subCtxAdd,
    subCtxRefl,
    subCtxScaleAddDistBF,
    subCtxScaleBF,
    subCtxScaleUScaleAssocBF,
    subCtxTrans,
    supCtx (..),
    supCtxBF,
    supCtxLen,
    usageAt (..),
    zeroCtx (..),
    zeroCtxLen,
 )
import DHCore.Dep.Prim (PrimLit (LInt), PrimTy (PInt))
import DHCore.Dep.Prim.IntAdd (addMachineInt (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..), validKeys (..))
import DHCore.Dep.Sig (Con (MkCon), Is (Is), Lookup, LookupAlg, Sig, slotOrder (..))
import DHCore.Dep.StrictFields (FieldsReady)
import DHCore.Dep.Syntax (
    Co (CoTrans),
    Expr (..),
    KType,
    KVal,
    MatchFlag (Matchable, Unmatchable),
    TermMode (ModeP),
    Ty (..),
    TypeHeadLifted,
    coerRepl (..),
    instCo (..),
    instRCo (..),
    instTm (..),
    instTy (..),
    lowerTy (..),
    reflect (..),
    repRepl (..),
    revTys (..),
    shiftE (..),
    shiftTy (..),
    sizeOrdRepl (..),
    substE (..),
    tConApp (..),
    termRepl (..),
    tyArgs (..),
    typeRepl (..),
 )
import DHCore.Dep.Typing (
    AltsOk,
    AltsROk,
    CoHas (CTrans),
    Entry (ERet, ETerm),
    HasKind (KMultMany, KMultOne),
    HasType,
    HasTypeM (..),
    KArgs,
    LitBranches,
    LookupEntry (EHere, EThere),
    RCoHas,
    RuntimeType,
    SizeOrdHas,
    SoloArmMult,
    lenCtx (..),
 )
import DHCore.Dep.Weaken (tyWk)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Relation.Rewriting.Dependent (Star (StarRefl, StarStep))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)
import GHC.Tuple (Tuple2, Tuple3)

{- Note [Deep binder-crossing dereference and operational preservation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module completes call-by-need operational preservation over the
'MultAppTree' fragment in three layers:

1. Deep binder-crossing 'NDeref' ('NeedDeepFocus'):
   An outer let binding @ELet mp dom value body@ may be demanded inside nested
   inner let bodies ('NCLet') or inner demanded let RHSs ('NCLetRhs'). Tracking
   the enclosing let binder stack with 'FocusEnv' keeps the outer variable at
   de Bruijn index @x = ctxDepth q@ while weakening the evaluated 'MultAppTree'
   value once per crossed 'NCLet' via 'weakenMultAppTreeZero'. Replacing the
   focused variable at slot @x@ leaves all inner let binder usages bounded by
   their original charges ('replaceSlotAt' + 'zerosPrefix'), spending a One
   cell ('preserveNeedDeepDeref' -> 'SpentOneBody') and keeping a Many cell
   live ('preserveManyNeedDeepDeref' -> 'LiveNeedStep'). As in shallow focus,
   'ECaseR' scrutinees are excluded from 'NDeref' replacement because the
   non-dependent 'ETerm' context carries no equality linking @EVar x@ to
   @reflect value@.

2. Spent-cell-aware evaluation usage ('NeedEvalUse'):
   Extends 'NeedBodyUse' with all evaluation-frame congruences so spent One
   cells remain well-accounted under nested applications, erased applications,
   cases, primitive addition, literal cases, and live or spent let bodies.
   'spentOneEvalNotDemanded' refutes re-demanding a spent One cell across all
   of these frames.

3. Unified preservation ('typedNeedPreserve' and 'typedNeedPreserveStar'):
   'TypedNeedStep' packages every call-by-need rule over the 'MultAppTree'
   fragment (beta for 'ELam' and 'ELamR', fixpoint, multiplicity and erased
   unboxing, all three coercion betas, constructor/match/Solo/retained/literal
   cases, strict field steps, all 10 administrative lifts, 'NForce', deep
   One/Many 'NDeref', and all 9 spent-cell-aware congruences).
   'typedNeedPreserve' preserves typing, 'NeedEvalUse', and usage budget
   monotonicity ('SubCtx') in one step, and 'typedNeedPreserveStar' closes this
   over arbitrary multi-step 'NeedStepsTo' traces.
-}

-- ---------------------------------------------------------------------------
-- 1. Slot-indexed usage algebra for deep focus
-- ---------------------------------------------------------------------------

-- | Shift a source expression upward by @n@ indices at cutoff 'Zero'.
shiftEN :: Nat -> Expr -> Expr
shiftEN Zero e = e
shiftEN (Succ n) e = shiftE Zero (shiftEN n e)

-- | 'eraseTerm' commutes with iterated shifting 'shiftEN'.
eraseShiftEN :: foreach (n :: Nat) (e :: Expr) -> eraseTerm (shiftEN n e) :~: shiftN n (eraseTerm e)
eraseShiftEN Zero _ = Refl
eraseShiftEN (Succ n) e = case (eraseShift Zero (shiftEN n e), eraseShiftEN n e) of
    (Refl, Refl) -> Refl

-- | One inner runtime shift at 'Zero' adds one outer shift to 'shiftN'.
shiftNShift0 :: foreach (n :: Nat) (e :: RTerm) -> shiftN n (shiftRTerm Zero e) :~: shiftN (Succ n) e
shiftNShift0 Zero _ = Refl
shiftNShift0 (Succ n) e = case shiftNShift0 n e of Refl -> Refl

-- | Every index @c <= k@ is fresh in @shiftEN (Succ k) e@.
freshShiftEN :: foreach (c :: Nat) (k :: Nat) (e :: Expr) -> LE c k -> FreshE c (shiftEN (Succ k) e)
freshShiftEN Zero k e LEZero = freshShiftedE Zero (shiftEN k e)
freshShiftEN (Succ c) (Succ k) e (LESucc le) = freshShiftE Zero (freshShiftEN c k e le)

-- | Replace the usage entry at index @x@ with @new@.
replaceSlotAt :: Nat -> Usage -> UsageCtx -> UsageCtx
replaceSlotAt Zero new (_ : us) = new : us
replaceSlotAt (Succ x) new (u : us) = u : replaceSlotAt x new us
replaceSlotAt _ _ [] = []

-- | Prepend @Succ x@ zero usages before the outer usage vector @dv@.
zerosPrefix :: Nat -> UsageCtx -> UsageCtx
zerosPrefix Zero dv = UZero : dv
zerosPrefix (Succ x) dv = UZero : zerosPrefix x dv

-- | Binder stack tracking the outer let variable at index @x@ inside inner lets.
type FocusEnv :: List Entry -> Ty -> List Entry -> Nat -> Ty -> Type
data FocusEnv g dom gInner x domInner where
    FEBase :: foreach (dom :: Ty) -> FocusEnv g dom (ETerm dom : g) Zero (shiftTy Zero dom)
    FELet ::
        foreach (dom2 :: Ty) ->
        FocusEnv g dom gInner x domInner ->
        FocusEnv g dom (ETerm dom2 : gInner) (Succ x) (shiftTy Zero domInner)

-- | Lookup witness for the outer let binder inside 'FocusEnv'.
focusEnvLookup :: FocusEnv g dom gInner x domInner -> LookupEntry gInner x (ETerm domInner)
focusEnvLookup (FEBase _) = EHere
focusEnvLookup (FELet _ env) = EThere (focusEnvLookup env)

-- | Length witness for 'zerosPrefix'.
zerosPrefixLen :: FocusEnv g dom gInner x domInner -> SameLen g dv -> SameLen gInner (zerosPrefix x dv)
zerosPrefixLen (FEBase dom) lenV = SameLenCons (ETerm dom) UZero lenV
zerosPrefixLen (FELet dom2 env) lenV = SameLenCons (ETerm dom2) UZero (zerosPrefixLen env lenV)

-- | 'BotFreeCtx' witness for 'zerosPrefix'.
zerosPrefixBF :: foreach (x :: Nat) -> BotFreeCtx dv -> BotFreeCtx (zerosPrefix x dv)
zerosPrefixBF Zero bfV = BFCCons UZero BFZero bfV
zerosPrefixBF (Succ x) bfV = BFCCons UZero BFZero (zerosPrefixBF x bfV)

-- | 'usageAt' on a bottom-free context in 'FocusEnv' is bottom-free.
slotAtBF :: FocusEnv g dom gInner x domInner -> BotFreeCtx d -> SameLen gInner d -> BotFree (usageAt x d)
slotAtBF (FEBase _) bf (SameLenCons _ _ _) = case bf of BFCCons _ bu _ -> bu
slotAtBF (FELet _ env) bf (SameLenCons _ _ restLen) = case bf of BFCCons _ _ restBF -> slotAtBF env restBF restLen

-- | 'replaceSlotAt' preserves context length.
replaceSlotAtLen ::
    foreach (u :: Usage) ->
    FocusEnv g dom gInner x domInner ->
    SameLen gInner d ->
    SameLen gInner (replaceSlotAt x u d)
replaceSlotAtLen u (FEBase _) (SameLenCons e _ rest) = SameLenCons e u rest
replaceSlotAtLen u (FELet _ env) (SameLenCons e h rest) = SameLenCons e h (replaceSlotAtLen u env rest)

-- | 'replaceSlotAt' preserves 'BotFreeCtx' when the new slot is bottom-free.
replaceSlotAtBF ::
    foreach (u :: Usage) ->
    FocusEnv g dom gInner x domInner ->
    BotFree u ->
    BotFreeCtx d ->
    SameLen gInner d ->
    BotFreeCtx (replaceSlotAt x u d)
replaceSlotAtBF u (FEBase _) bu bf (SameLenCons _ _ _) = case bf of BFCCons _ _ restBF -> BFCCons u bu restBF
replaceSlotAtBF u (FELet _ env) bu bf (SameLenCons _ _ restLen) = case bf of BFCCons h bh restBF -> BFCCons h bh (replaceSlotAtBF u env bu restBF restLen)

-- | 'usageAt' on 'singleCtx' at the same index yields @UMult MOne@.
slotAtSingle :: FocusEnv g dom gInner x domInner -> usageAt x (singleCtx gInner x) :~: UMult MOne
slotAtSingle (FEBase _) = Refl
slotAtSingle (FELet _ env) = slotAtSingle env

-- | Replacing the hit slot of 'singleCtx' with 'UZero' yields 'zeroCtx'.
replaceSlotAtSingle :: FocusEnv g dom gInner x domInner -> replaceSlotAt x UZero (singleCtx gInner x) :~: zeroCtx gInner
replaceSlotAtSingle (FEBase _) = Refl
replaceSlotAtSingle (FELet _ env) = case replaceSlotAtSingle env of Refl -> Refl

-- | 'usageAt' distributes over 'addCtx'.
slotAtAdd ::
    FocusEnv g dom gInner x domInner ->
    SameLen gInner d1 ->
    SameLen gInner d2 ->
    usageAt x (addCtx d1 d2) :~: uAdd (usageAt x d1) (usageAt x d2)
slotAtAdd (FEBase _) (SameLenCons _ _ _) (SameLenCons _ _ _) = Refl
slotAtAdd (FELet _ env) (SameLenCons _ _ r1) (SameLenCons _ _ r2) = slotAtAdd env r1 r2

-- | 'usageAt' commutes with 'scaleCtx'.
slotAtScale ::
    foreach (m :: Mult) ->
    FocusEnv g dom gInner x domInner ->
    SameLen gInner d ->
    usageAt x (scaleCtx m d) :~: uScale m (usageAt x d)
slotAtScale _ (FEBase _) (SameLenCons _ _ _) = Refl
slotAtScale m (FELet _ env) (SameLenCons _ _ rest) = slotAtScale m env rest

-- | 'addCtx' commutes with 'replaceSlotAt' on the left summand.
replaceSlotAtAdd ::
    foreach (new1 :: Usage) ->
    FocusEnv g dom gInner x domInner ->
    SameLen gInner d1 ->
    SameLen gInner d2 ->
    addCtx (replaceSlotAt x new1 d1) d2 :~: replaceSlotAt x (uAdd new1 (usageAt x d2)) (addCtx d1 d2)
replaceSlotAtAdd _ (FEBase _) (SameLenCons _ _ _) (SameLenCons _ _ _) = Refl
replaceSlotAtAdd new1 (FELet _ env) (SameLenCons _ _ r1) (SameLenCons _ _ r2) =
    case replaceSlotAtAdd new1 env r1 r2 of Refl -> Refl

-- | 'scaleCtx' commutes with 'replaceSlotAt'.
replaceSlotAtScale ::
    foreach (m :: Mult) (new1 :: Usage) ->
    FocusEnv g dom gInner x domInner ->
    SameLen gInner d ->
    scaleCtx m (replaceSlotAt x new1 d) :~: replaceSlotAt x (uScale m new1) (scaleCtx m d)
replaceSlotAtScale _ _ (FEBase _) (SameLenCons _ _ _) = Refl
replaceSlotAtScale m new1 (FELet _ env) (SameLenCons _ _ rest) =
    case replaceSlotAtScale m new1 env rest of Refl -> Refl

-- | Scaling distributes over a head sum whose right summand is bottom-free.
uScaleAddLeftBF ::
    foreach (m :: Mult) (k :: Mult) (u :: Usage) ->
    BotFree u ->
    uScale m (uAdd (UMult k) u) :~: uAdd (UMult (mMul m k)) (uScale m u)
uScaleAddLeftBF MOne _ _ BFZero = Refl
uScaleAddLeftBF MMany _ _ BFZero = Refl
uScaleAddLeftBF (MVar _) _ _ BFZero = Refl
uScaleAddLeftBF (MMul _ _) _ _ BFZero = Refl
uScaleAddLeftBF MOne _ _ (BFMult _) = Refl
uScaleAddLeftBF MMany _ _ (BFMult _) = Refl
uScaleAddLeftBF (MVar _) _ _ (BFMult _) = Refl
uScaleAddLeftBF (MMul _ _) _ _ (BFMult _) = Refl

-- | Scaling a multiplicity usage equals multiplying the two grades.
uScaleMultEq :: foreach (p :: Mult) (q :: Mult) -> uScale p (UMult q) :~: UMult (mMul p q)
uScaleMultEq MOne _ = Refl
uScaleMultEq MMany _ = Refl
uScaleMultEq (MVar _) _ = Refl
uScaleMultEq (MMul _ _) _ = Refl

-- | Nested context scaling is bounded by the product scaling on a bottom-free context.
subCtxScaleMultAssocBF ::
    foreach (m :: Mult) (k :: Mult) (d :: UsageCtx) ->
    BotFreeCtx d ->
    SubCtx (scaleCtx m (scaleCtx k d)) (scaleCtx (mMul m k) d)
subCtxScaleMultAssocBF m k d bf =
    case (scaleUCtxMultEq m (scaleCtx k d), scaleUCtxMultEq k d, scaleUCtxMultEq (mMul m k) d, uScaleMultEq m k) of
        (Refl, Refl, Refl, Refl) -> subCtxScaleUScaleAssocBF (UMult m) (UMult k) (BFMult m) (BFMult k) bf

-- | Adding two Many-scaled copies of a bottom-free context stays within one copy.
subCtxAddManySelfBF ::
    foreach (d :: UsageCtx) ->
    BotFreeCtx d ->
    SubCtx (addCtx (scaleCtx MMany d) (scaleCtx MMany d)) (scaleCtx MMany d)
subCtxAddManySelfBF [] BFCNil = SCNil
subCtxAddManySelfBF (u : us) (BFCCons _ bu rest) =
    SCCons
        (uAdd (uScale MMany u) (uScale MMany u))
        (uScale MMany u)
        (case bu of BFZero -> SUZero; BFMult _ -> SUMult SMRefl)
        (subCtxAddManySelfBF us rest)

-- | A bottom-free usage bounded by 'UZero' must equal 'UZero'.
subUsageZeroBF :: foreach (u :: Usage) -> BotFree u -> SubUsage u UZero -> u :~: UZero
subUsageZeroBF UZero BFZero SUZero = Refl
subUsageZeroBF (UMult _) (BFMult _) bad = case bad of {}

-- | A One-bound focus sum forces the residual usage to be 'UZero' and @k <= MOne@.
oneFocusResidual ::
    foreach (k :: Mult) (u :: Usage) ->
    BotFree u ->
    SubUsage (uAdd (UMult k) u) (UMult MOne) ->
    Tuple2 (u :~: UZero) (SubMult k MOne)
oneFocusResidual _ _ BFZero (SUMult subK) = (Refl, subK)
oneFocusResidual _ _ (BFMult _) (SUMult bad) = case notManyLeOne bad of {}

-- ---------------------------------------------------------------------------
-- 2. Deep binder-crossing NDeref across NCLet and NCLetRhs
-- ---------------------------------------------------------------------------

-- | Deep call-by-need demand focus targeting @EVar x@ across frames, 'NCLet', and 'NCLetRhs'.
type NeedDeepFocus :: Nat -> Expr -> NeedCtx -> Type
data NeedDeepFocus x body q where
    DFocusVar :: foreach (x :: Nat) -> NeedDeepFocus x (EVar x) NCHole
    DFocusApp :: NeedDeepFocus x f q -> NeedDeepFocus x (EApp f a) (NCApp q (eraseTerm a))
    DFocusTApp :: NeedDeepFocus x f q -> NeedDeepFocus x (ETApp f t) (NCUnbox q)
    DFocusCoApp :: NeedDeepFocus x f q -> NeedDeepFocus x (ECoApp f co) (NCCoApp q)
    DFocusCoAppR :: NeedDeepFocus x f q -> NeedDeepFocus x (ECoAppR f co) (NCCoApp q)
    DFocusSizeOrdApp :: NeedDeepFocus x f q -> NeedDeepFocus x (ESizeOrdApp f ev) (NCCoApp q)
    DFocusCase :: NeedDeepFocus x s q -> NeedDeepFocus x (ECase m s r alts) (NCCase q (eraseTerms alts))
    DFocusCaseMatch :: NeedDeepFocus x s q -> NeedDeepFocus x (ECaseMatch s r y n) (NCCase q [eraseTerm y, eraseTerm n])
    DFocusCaseLit :: NeedDeepFocus x s q -> NeedDeepFocus x (ECaseLit s r ks arms def) (NCCaseLit q ks (eraseTerms arms) (eraseTerm def))
    DFocusCaseSolo :: NeedDeepFocus x s q -> NeedDeepFocus x (ECaseSolo s arm) (NCApp q (eraseTerm arm))
    DFocusIntAddLeft :: NeedDeepFocus x a q -> NeedDeepFocus x (EIntAdd w a b) (NCIntAddLeft w q (eraseTerm b))
    DFocusIntAddRight :: NeedDeepFocus x b q -> NeedDeepFocus x (EIntAdd w (ELit (LInt n)) b) (NCIntAddRight w n q)
    DFocusLet :: NeedDeepFocus (Succ x) body q -> NeedDeepFocus x (ELet mp dom rhs body) (NCLet (eraseTerm rhs) q)
    DFocusLetRhs :: NeedDeepFocus x rhs qRhs -> LetBodySpine Zero body qBody -> NeedDeepFocus x (ELet mp dom rhs body) (NCLetRhs qRhs qBody)

-- | Replace the focused variable under 'NeedDeepFocus', shifting the value at each crossed 'NCLet'.
replaceDeepFocusHead :: NeedCtx -> Expr -> Expr -> Expr
replaceDeepFocusHead NCHole _ value = value
replaceDeepFocusHead (NCApp q _) (EApp f a) value = EApp (replaceDeepFocusHead q f value) a
replaceDeepFocusHead (NCApp q _) (ECaseSolo s arm) value = ECaseSolo (replaceDeepFocusHead q s value) arm
replaceDeepFocusHead (NCUnbox q) (ETApp f t) value = ETApp (replaceDeepFocusHead q f value) t
replaceDeepFocusHead (NCCoApp q) (ECoApp f co) value = ECoApp (replaceDeepFocusHead q f value) co
replaceDeepFocusHead (NCCoApp q) (ECoAppR f co) value = ECoAppR (replaceDeepFocusHead q f value) co
replaceDeepFocusHead (NCCoApp q) (ESizeOrdApp f ev) value = ESizeOrdApp (replaceDeepFocusHead q f value) ev
replaceDeepFocusHead (NCCase q _) (ECase m s r alts) value = ECase m (replaceDeepFocusHead q s value) r alts
replaceDeepFocusHead (NCCase q _) (ECaseMatch s r y n) value = ECaseMatch (replaceDeepFocusHead q s value) r y n
replaceDeepFocusHead (NCCaseLit q _ _ _) (ECaseLit s r ks arms def) value = ECaseLit (replaceDeepFocusHead q s value) r ks arms def
replaceDeepFocusHead (NCIntAddLeft _ q _) (EIntAdd w a b) value = EIntAdd w (replaceDeepFocusHead q a value) b
replaceDeepFocusHead (NCIntAddRight _ _ q) (EIntAdd w a b) value = EIntAdd w a (replaceDeepFocusHead q b value)
replaceDeepFocusHead (NCLet _ q) (ELet mp dom rhs body) value = ELet mp dom rhs (replaceDeepFocusHead q body (shiftE Zero value))
replaceDeepFocusHead (NCLetRhs qRhs _) (ELet mp dom rhs body) value = ELet mp dom (replaceDeepFocusHead qRhs rhs value) body
replaceDeepFocusHead _ body _ = body

-- | Erasure alignment for 'NeedDeepFocus' and 'replaceDeepFocusHead'.
deepFocusErases ::
    foreach (x :: Nat) (q :: NeedCtx) (body :: Expr) (value :: Expr) ->
    NeedDeepFocus x body q ->
    Tuple2
        (eraseTerm body :~: fillNeedCtx q (RVar (plus x (ctxDepth q))))
        (eraseTerm (replaceDeepFocusHead q body value) :~: fillNeedCtx q (shiftN (ctxDepth q) (eraseTerm value)))
deepFocusErases x NCHole (EVar _) _ (DFocusVar _) = case plusZeroR x of Refl -> (Refl, Refl)
deepFocusErases x (NCApp q _) (EApp f _) value (DFocusApp inner) = case deepFocusErases x q f value inner of (Refl, Refl) -> (Refl, Refl)
deepFocusErases x (NCUnbox q) (ETApp f _) value (DFocusTApp inner) = case deepFocusErases x q f value inner of (Refl, Refl) -> (Refl, Refl)
deepFocusErases x (NCCoApp q) (ECoApp f _) value (DFocusCoApp inner) = case deepFocusErases x q f value inner of (Refl, Refl) -> (Refl, Refl)
deepFocusErases x (NCCoApp q) (ECoAppR f _) value (DFocusCoAppR inner) = case deepFocusErases x q f value inner of (Refl, Refl) -> (Refl, Refl)
deepFocusErases x (NCCoApp q) (ESizeOrdApp f _) value (DFocusSizeOrdApp inner) = case deepFocusErases x q f value inner of (Refl, Refl) -> (Refl, Refl)
deepFocusErases x (NCCase q _) (ECase _ s _ _) value (DFocusCase inner) = case deepFocusErases x q s value inner of (Refl, Refl) -> (Refl, Refl)
deepFocusErases x (NCCase q _) (ECaseMatch s _ _ _) value (DFocusCaseMatch inner) = case deepFocusErases x q s value inner of (Refl, Refl) -> (Refl, Refl)
deepFocusErases x (NCCaseLit q _ _ _) (ECaseLit s _ _ _ _) value (DFocusCaseLit inner) = case deepFocusErases x q s value inner of (Refl, Refl) -> (Refl, Refl)
deepFocusErases x (NCApp q _) (ECaseSolo s _) value (DFocusCaseSolo inner) = case deepFocusErases x q s value inner of (Refl, Refl) -> (Refl, Refl)
deepFocusErases x (NCIntAddLeft _ q _) (EIntAdd _ a _) value (DFocusIntAddLeft inner) = case deepFocusErases x q a value inner of (Refl, Refl) -> (Refl, Refl)
deepFocusErases x (NCIntAddRight _ _ q) (EIntAdd _ (ELit (LInt _)) b) value (DFocusIntAddRight inner) = case deepFocusErases x q b value inner of (Refl, Refl) -> (Refl, Refl)
deepFocusErases x (NCLet _ q) (ELet _ _ _ body) value (DFocusLet inner) =
    case ( deepFocusErases (Succ x) q body (shiftE Zero value) inner
         , plusSuccR x (ctxDepth q)
         , eraseShift Zero value
         , shiftNShift0 (ctxDepth q) (eraseTerm value)
         ) of
        ((Refl, Refl), Refl, Refl, Refl) -> (Refl, Refl)
deepFocusErases x (NCLetRhs qRhs qBody) (ELet _ _ rhs body) value (DFocusLetRhs innerRhs bodySpine) =
    case (deepFocusErases x qRhs rhs value innerRhs, letBodySpineErases Zero body qBody bodySpine) of
        ((Refl, Refl), Refl) -> (Refl, Refl)

-- | Replacing the focused variable preserves 'TypeUnusedE c' for every @c <= x@.
replaceDeepFocusIndex ::
    foreach (c :: Nat) (x :: Nat) (q :: NeedCtx) (body :: Expr) (baseVal :: Expr) ->
    LE c x ->
    NeedDeepFocus x body q ->
    TypeUnusedE c body ->
    TypeUnusedE c (replaceDeepFocusHead q body (shiftEN (Succ x) baseVal))
replaceDeepFocusIndex c x NCHole (EVar _) baseVal le (DFocusVar _) _ =
    freshToTypeUnusedE (freshShiftEN c x baseVal le)
replaceDeepFocusIndex c x (NCApp q _) (EApp f _) baseVal le (DFocusApp inner) (TUApp fIdx aIdx) =
    TUApp (replaceDeepFocusIndex c x q f baseVal le inner fIdx) aIdx
replaceDeepFocusIndex c x (NCUnbox q) (ETApp f _) baseVal le (DFocusTApp inner) (TUTApp fIdx tIdx) =
    TUTApp (replaceDeepFocusIndex c x q f baseVal le inner fIdx) tIdx
replaceDeepFocusIndex c x (NCCoApp q) (ECoApp f _) baseVal le (DFocusCoApp inner) (TUCoApp fIdx cIdx) =
    TUCoApp (replaceDeepFocusIndex c x q f baseVal le inner fIdx) cIdx
replaceDeepFocusIndex c x (NCCoApp q) (ECoAppR f _) baseVal le (DFocusCoAppR inner) (TUCoAppR fIdx cIdx) =
    TUCoAppR (replaceDeepFocusIndex c x q f baseVal le inner fIdx) cIdx
replaceDeepFocusIndex c x (NCCoApp q) (ESizeOrdApp f _) baseVal le (DFocusSizeOrdApp inner) (TUSizeOrdApp fIdx evIdx) =
    TUSizeOrdApp (replaceDeepFocusIndex c x q f baseVal le inner fIdx) evIdx
replaceDeepFocusIndex c x (NCCase q _) (ECase _ s _ _) baseVal le (DFocusCase inner) (TUCase qIdx sIdx rIdx altsIdx) =
    TUCase qIdx (replaceDeepFocusIndex c x q s baseVal le inner sIdx) rIdx altsIdx
replaceDeepFocusIndex c x (NCCase q _) (ECaseMatch s _ _ _) baseVal le (DFocusCaseMatch inner) (TUCaseMatch sIdx rIdx yIdx nIdx) =
    TUCaseMatch (replaceDeepFocusIndex c x q s baseVal le inner sIdx) rIdx yIdx nIdx
replaceDeepFocusIndex c x (NCCaseLit q _ _ _) (ECaseLit s _ _ _ _) baseVal le (DFocusCaseLit inner) (TUCaseLit sIdx rIdx aIdx dIdx) =
    TUCaseLit (replaceDeepFocusIndex c x q s baseVal le inner sIdx) rIdx aIdx dIdx
replaceDeepFocusIndex c x (NCApp q _) (ECaseSolo s _) baseVal le (DFocusCaseSolo inner) (TUCaseSolo sIdx aIdx) =
    TUCaseSolo (replaceDeepFocusIndex c x q s baseVal le inner sIdx) aIdx
replaceDeepFocusIndex c x (NCIntAddLeft _ q _) (EIntAdd _ a _) baseVal le (DFocusIntAddLeft inner) (TUIntAdd aIdx bIdx) =
    TUIntAdd (replaceDeepFocusIndex c x q a baseVal le inner aIdx) bIdx
replaceDeepFocusIndex c x (NCIntAddRight _ _ q) (EIntAdd _ (ELit (LInt _)) b) baseVal le (DFocusIntAddRight inner) (TUIntAdd aIdx bIdx) =
    TUIntAdd aIdx (replaceDeepFocusIndex c x q b baseVal le inner bIdx)
replaceDeepFocusIndex c x (NCLet _ q) (ELet _ _ _ body) baseVal le (DFocusLet inner) (TULet mpIdx domIdx rhsIdx bodyIdx) =
    TULet mpIdx domIdx rhsIdx (replaceDeepFocusIndex (Succ c) (Succ x) q body baseVal (LESucc le) inner bodyIdx)
replaceDeepFocusIndex c x (NCLetRhs qRhs _) (ELet _ _ rhs _) baseVal le (DFocusLetRhs innerRhs _) (TULet mpIdx domIdx rhsIdx bodyIdx) =
    TULet mpIdx domIdx (replaceDeepFocusIndex c x qRhs rhs baseVal le innerRhs rhsIdx) bodyIdx

-- | Replacing the focused variable in 'HasType' across 'NeedDeepFocus'.
replaceDeepFocusTyping ::
    forall r dom domInner.
    foreach (sig :: Sig) (g :: List Entry) (gInner :: List Entry) (x :: Nat) (q :: NeedCtx) (body :: Expr) (baseVal :: Expr) ->
    FocusEnv g dom gInner x domInner ->
    NeedDeepFocus x body q ->
    HasType sig gInner body r ->
    HasType sig gInner (shiftEN (Succ x) baseVal) domInner ->
    HasType sig gInner (replaceDeepFocusHead q body (shiftEN (Succ x) baseVal)) r
replaceDeepFocusTyping _ _ _ _ NCHole (EVar _) _ env (DFocusVar _) (TyVar l) valTy =
    case lookupEntryUnique (focusEnvLookup env) l of Refl -> valTy
replaceDeepFocusTyping _ _ _ _ NCHole (EVar _) _ env (DFocusVar _) (TyVarR l) _ =
    case lookupEntryUnique (focusEnvLookup env) l of {}
replaceDeepFocusTyping _ _ _ _ NCHole (EVar _) _ env (DFocusVar _) (TyVarTR l) _ =
    case lookupEntryUnique (focusEnvLookup env) l of {}
replaceDeepFocusTyping sig g gInner x (NCApp q _) (EApp f _) baseVal env (DFocusApp inner) (TyApp fTy aTy) valTy =
    TyApp (replaceDeepFocusTyping sig g gInner x q f baseVal env inner fTy valTy) aTy
replaceDeepFocusTyping sig g gInner x (NCApp q _) (EApp f _) baseVal env (DFocusApp inner) (TyAppR fTy aTy) valTy =
    TyAppR (replaceDeepFocusTyping sig g gInner x q f baseVal env inner fTy valTy) aTy
replaceDeepFocusTyping sig g gInner x (NCUnbox q) (ETApp f _) baseVal env (DFocusTApp inner) (TyTApp fTy kt) valTy =
    TyTApp (replaceDeepFocusTyping sig g gInner x q f baseVal env inner fTy valTy) kt
replaceDeepFocusTyping sig g gInner x (NCCoApp q) (ECoApp f _) baseVal env (DFocusCoApp inner) (TyCoApp fTy co) valTy =
    TyCoApp (replaceDeepFocusTyping sig g gInner x q f baseVal env inner fTy valTy) co
replaceDeepFocusTyping sig g gInner x (NCCoApp q) (ECoAppR f _) baseVal env (DFocusCoAppR inner) (TyCoAppR fTy co) valTy =
    TyCoAppR (replaceDeepFocusTyping sig g gInner x q f baseVal env inner fTy valTy) co
replaceDeepFocusTyping sig g gInner x (NCCoApp q) (ESizeOrdApp f _) baseVal env (DFocusSizeOrdApp inner) (TySizeOrdApp fTy ev) valTy =
    TySizeOrdApp (replaceDeepFocusTyping sig g gInner x q f baseVal env inner fTy valTy) ev
replaceDeepFocusTyping sig g gInner x (NCCase q _) (ECase _ s _ _) baseVal env (DFocusCase inner) (TyCase kq sTy decl args kr alts) valTy =
    TyCase kq (replaceDeepFocusTyping sig g gInner x q s baseVal env inner sTy valTy) decl args kr alts
replaceDeepFocusTyping sig g gInner x (NCCase q _) (ECaseMatch s _ _ _) baseVal env (DFocusCaseMatch inner) (TyCaseMatch sTy kr mTy uTy) valTy =
    TyCaseMatch (replaceDeepFocusTyping sig g gInner x q s baseVal env inner sTy valTy) kr mTy uTy
replaceDeepFocusTyping sig g gInner x (NCCaseLit q _ _ _) (ECaseLit s _ _ _ _) baseVal env (DFocusCaseLit inner) (TyCaseLit sTy kr valid branches defTy) valTy =
    TyCaseLit (replaceDeepFocusTyping sig g gInner x q s baseVal env inner sTy valTy) kr valid branches defTy
replaceDeepFocusTyping sig g gInner x (NCApp q _) (ECaseSolo s _) baseVal env (DFocusCaseSolo inner) (TyCaseSolo mult sTy armTy kr) valTy =
    TyCaseSolo mult (replaceDeepFocusTyping sig g gInner x q s baseVal env inner sTy valTy) armTy kr
replaceDeepFocusTyping sig g gInner x (NCIntAddLeft _ q _) (EIntAdd _ a _) baseVal env (DFocusIntAddLeft inner) (TyIntAdd aTy bTy) valTy =
    TyIntAdd (replaceDeepFocusTyping sig g gInner x q a baseVal env inner aTy valTy) bTy
replaceDeepFocusTyping sig g gInner x (NCIntAddRight _ _ q) (EIntAdd _ (ELit (LInt _)) b) baseVal env (DFocusIntAddRight inner) (TyIntAdd aTy bTy) valTy =
    TyIntAdd aTy (replaceDeepFocusTyping sig g gInner x q b baseVal env inner bTy valTy)
replaceDeepFocusTyping sig g gInner x (NCLet _ q) (ELet _ dom2 _ body) baseVal env (DFocusLet inner) (TyLet kmp kdom rhsTy bodyTy fresh letIdx) valTy =
    let valTy' = tyWk @(ETerm dom2) sig Zero gInner (shiftEN (Succ x) baseVal) InsZ valTy
        bodyTy' = replaceDeepFocusTyping sig g (ETerm dom2 : gInner) (Succ x) q body baseVal (FELet dom2 env) inner bodyTy valTy'
        letIdx' = case letIdx of
            LetIndexMany -> LetIndexMany
            LetIndexFresh tu -> LetIndexFresh (replaceDeepFocusIndex Zero (Succ x) q body baseVal LEZero inner tu)
     in TyLet kmp kdom rhsTy bodyTy' fresh letIdx'
replaceDeepFocusTyping sig g gInner x (NCLetRhs qRhs _) (ELet _ _ rhs _) baseVal env (DFocusLetRhs innerRhs _) (TyLet kmp kdom rhsTy bodyTy fresh letIdx) valTy =
    TyLet kmp kdom (replaceDeepFocusTyping sig g gInner x qRhs rhs baseVal env innerRhs rhsTy valTy) bodyTy fresh letIdx

-- | Result of replacing the focused variable in 'TypedUsageOk' at depth @x@.
type DeepFocusUsageReplacement :: Sig -> List Entry -> Nat -> Expr -> Ty -> UsageCtx -> UsageCtx -> Type
data DeepFocusUsageReplacement sig gInner x body r oldCtx dv where
    DeepFocusUsageReplacement ::
        forall {sig} {gInner} {x} {body} {r} {oldCtx} {dv}.
        foreach (k :: Mult) (new :: Usage) (d' :: UsageCtx) ->
        TypedUsageOk sig gInner body r d' ->
        BotFree new ->
        usageAt x oldCtx :~: uAdd (UMult k) new ->
        SubCtx d' (addCtx (replaceSlotAt x new oldCtx) (scaleCtx k (zerosPrefix x dv))) ->
        DeepFocusUsageReplacement sig gInner x body r oldCtx dv

-- | Combine a deep-focus replacement on the left summand with an unchanged right summand.
addDeepFocusLeft ::
    foreach (x :: Nat) (k :: Mult) (new1 :: Usage) ->
    FocusEnv g dom gInner x domInner ->
    BotFree new1 ->
    SameLen gInner d1 ->
    SameLen gInner d2 ->
    SameLen g dv ->
    BotFreeCtx d2 ->
    usageAt x d1 :~: uAdd (UMult k) new1 ->
    SubCtx d1' (addCtx (replaceSlotAt x new1 d1) (scaleCtx k (zerosPrefix x dv))) ->
    Tuple3
        (BotFree (uAdd new1 (usageAt x d2)))
        (usageAt x (addCtx d1 d2) :~: uAdd (UMult k) (uAdd new1 (usageAt x d2)))
        (SubCtx (addCtx d1' d2) (addCtx (replaceSlotAt x (uAdd new1 (usageAt x d2)) (addCtx d1 d2)) (scaleCtx k (zerosPrefix x dv))))
addDeepFocusLeft x k new1 env bfNew1 len1 len2 lenV bf2 eqSlot bound1 =
    case (sameLenR len2, slotAtAdd env len1 len2, replaceSlotAtAdd new1 env len1 len2, eqSlot) of
        (Is d2, Refl, Refl, Refl) ->
            let lenR1 = replaceSlotAtLen new1 env len1
                lenKV = scaleCtxLen k (zerosPrefixLen env lenV)
             in case ( uAddAssoc (UMult k) new1 (usageAt x d2)
                     , addCtxAssoc (sameLenTrans (sameLenSym lenR1) lenKV) (sameLenTrans (sameLenSym lenKV) len2)
                     , addCtxAssoc (sameLenTrans (sameLenSym lenR1) len2) (sameLenTrans (sameLenSym len2) lenKV)
                     , addCtxComm (sameLenTrans (sameLenSym lenKV) len2)
                     ) of
                    (Refl, Refl, Refl, Refl) ->
                        ( botFreeAdd bfNew1 (slotAtBF env bf2 len2)
                        , Refl
                        , subCtxAdd bound1 (subCtxRefl d2)
                        )

-- | Combine a deep-focus replacement on a scaled left summand with an unchanged right summand.
scaleDeepFocusStep ::
    foreach (x :: Nat) (m :: Mult) (k :: Mult) (new1 :: Usage) ->
    FocusEnv g dom gInner x domInner ->
    BotFree new1 ->
    SameLen gInner d1' ->
    SameLen gInner d1 ->
    SameLen gInner d2 ->
    SameLen g dv ->
    BotFreeCtx d1' ->
    BotFreeCtx d1 ->
    BotFreeCtx d2 ->
    BotFreeCtx dv ->
    usageAt x d1 :~: uAdd (UMult k) new1 ->
    SubCtx d1' (addCtx (replaceSlotAt x new1 d1) (scaleCtx k (zerosPrefix x dv))) ->
    Tuple3
        (BotFree (uAdd (uScale m new1) (usageAt x d2)))
        (usageAt x (addCtx (scaleCtx m d1) d2) :~: uAdd (UMult (mMul m k)) (uAdd (uScale m new1) (usageAt x d2)))
        (SubCtx (addCtx (scaleCtx m d1') d2) (addCtx (replaceSlotAt x (uAdd (uScale m new1) (usageAt x d2)) (addCtx (scaleCtx m d1) d2)) (scaleCtx (mMul m k) (zerosPrefix x dv))))
scaleDeepFocusStep x m k new1 env bfNew1 len1' len1 len2 lenV bf1' bf1 bf2 bfV eqSlot bound1 =
    case (sameLenR len1, sameLenR len2, sameLenR (zerosPrefixLen env lenV), slotAtAdd env (scaleCtxLen m len1) len2, slotAtScale m env len1, eqSlot) of
        (Is d1, Is d2, Is zv, Refl, Refl, Refl) ->
            let lenR1 = replaceSlotAtLen new1 env len1
                bfR1 = replaceSlotAtBF new1 env bfNew1 bf1 len1
                bfZV = zerosPrefixBF x bfV
                lenKV = scaleCtxLen k (zerosPrefixLen env lenV)
                lenMR1 = scaleCtxLen m lenR1
                lenMKV = scaleCtxLen (mMul m k) (zerosPrefixLen env lenV)
                step1 = subCtxScaleBF m m bf1' SMRefl bound1
                step2 = subCtxScaleAddDistBF m (sameLenTrans (sameLenSym lenR1) lenKV) bfR1 (scaleCtxBF k bfZV)
                step3 = subCtxScaleMultAssocBF m k zv bfZV
                scaledBound = subCtxTrans step1 (subCtxTrans step2 (subCtxAdd (subCtxRefl (scaleCtx m (replaceSlotAt x new1 d1))) step3))
             in case ( uScaleAddLeftBF m k new1 bfNew1
                     , uAddAssoc (UMult (mMul m k)) (uScale m new1) (usageAt x d2)
                     , replaceSlotAtScale m new1 env len1
                     , replaceSlotAtAdd (uScale m new1) env (scaleCtxLen m len1) len2
                     , addCtxAssoc (sameLenTrans (sameLenSym lenMR1) lenMKV) (sameLenTrans (sameLenSym lenMKV) len2)
                     , addCtxAssoc (sameLenTrans (sameLenSym lenMR1) len2) (sameLenTrans (sameLenSym len2) lenMKV)
                     , addCtxComm (sameLenTrans (sameLenSym lenMKV) len2)
                     ) of
                    (Refl, Refl, Refl, Refl, Refl, Refl, Refl) ->
                        ( botFreeAdd (botFreeScale m bfNew1) (slotAtBF env bf2 len2)
                        , Refl
                        , subCtxAdd scaledBound (subCtxRefl d2)
                        )

-- | Replace the focused variable in 'TypedUsageOk' across 'NeedDeepFocus'.
replaceDeepFocusUsage ::
    forall r dom domInner oldCtx dv.
    foreach (sig :: Sig) (g :: List Entry) (gInner :: List Entry) (x :: Nat) (q :: NeedCtx) (body :: Expr) (baseVal :: Expr) ->
    FocusEnv g dom gInner x domInner ->
    NeedDeepFocus x body q ->
    TypedUsageOk sig gInner body r oldCtx ->
    MultAppTree sig gInner (shiftEN (Succ x) baseVal) domInner (zerosPrefix x dv) ->
    SameLen g dv ->
    BotFreeCtx dv ->
    Maybe (DeepFocusUsageReplacement sig gInner x (replaceDeepFocusHead q body (shiftEN (Succ x) baseVal)) r oldCtx dv)
replaceDeepFocusUsage _ _ _ _ NCHole (EVar _) _ env (DFocusVar _) (TUOVar _ _ l) valTree lenV _ =
    case lookupEntryUnique (focusEnvLookup env) l of
        Refl ->
            let lenZ = zerosPrefixLen env lenV
             in case (slotAtSingle env, replaceSlotAtSingle env, scaleOneBudget lenZ, addCtxZeroL lenZ, sameLenR lenZ) of
                    (Refl, Refl, Refl, Refl, Is zv) ->
                        Just (DeepFocusUsageReplacement MOne UZero zv (multTreeUsage valTree) BFZero Refl (subCtxRefl zv))
replaceDeepFocusUsage _ _ _ _ NCHole (EVar _) _ env (DFocusVar _) (TUOVarR _ _ l) _ _ _ =
    case lookupEntryUnique (focusEnvLookup env) l of {}
replaceDeepFocusUsage _ _ _ _ NCHole (EVar _) _ env (DFocusVar _) (TUOVarTR _ _ l) _ _ _ =
    case lookupEntryUnique (focusEnvLookup env) l of {}
replaceDeepFocusUsage sig g gInner x (NCApp q _) (EApp f _) baseVal env (DFocusApp inner) (TUOApp (Is p) grade fnUse argUse) valTree lenV bfV =
    case replaceDeepFocusUsage sig g gInner x q f baseVal env inner fnUse valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusUsageReplacement k newF dF' fnUse' bfNewF eqSlot boundF) ->
            let lenS = scaleCtxLen p (typedUsageLen argUse)
                bfS = scaleCtxBF p (typedUsageBF argUse)
             in case sameLenR lenS of
                    Is scaledA ->
                        case addDeepFocusLeft x k newF env bfNewF (typedUsageLen fnUse) lenS lenV bfS eqSlot boundF of
                            (bfNew, eqNew, bound) ->
                                Just (DeepFocusUsageReplacement k (uAdd newF (usageAt x scaledA)) (addCtx dF' scaledA) (TUOApp (Is p) grade fnUse' argUse) bfNew eqNew bound)
replaceDeepFocusUsage sig g gInner x (NCApp q _) (EApp f _) baseVal env (DFocusApp inner) (TUOAppR (Is p) grade fnUse argUse) valTree lenV bfV =
    case replaceDeepFocusUsage sig g gInner x q f baseVal env inner fnUse valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusUsageReplacement k newF dF' fnUse' bfNewF eqSlot boundF) ->
            let lenS = scaleCtxLen p (typedUsageLen argUse)
                bfS = scaleCtxBF p (typedUsageBF argUse)
             in case sameLenR lenS of
                    Is scaledA ->
                        case addDeepFocusLeft x k newF env bfNewF (typedUsageLen fnUse) lenS lenV bfS eqSlot boundF of
                            (bfNew, eqNew, bound) ->
                                Just (DeepFocusUsageReplacement k (uAdd newF (usageAt x scaledA)) (addCtx dF' scaledA) (TUOAppR (Is p) grade fnUse' argUse) bfNew eqNew bound)
replaceDeepFocusUsage sig g gInner x (NCUnbox q) (ETApp f _) baseVal env (DFocusTApp inner) (TUOTApp fnUse) valTree lenV bfV =
    case replaceDeepFocusUsage sig g gInner x q f baseVal env inner fnUse valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusUsageReplacement k newF dF' fnUse' bfNewF eqSlot boundF) ->
            Just (DeepFocusUsageReplacement k newF dF' (TUOTApp fnUse') bfNewF eqSlot boundF)
replaceDeepFocusUsage sig g gInner x (NCCoApp q) (ECoApp f _) baseVal env (DFocusCoApp inner) (TUOCoApp fnUse) valTree lenV bfV =
    case replaceDeepFocusUsage sig g gInner x q f baseVal env inner fnUse valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusUsageReplacement k newF dF' fnUse' bfNewF eqSlot boundF) ->
            Just (DeepFocusUsageReplacement k newF dF' (TUOCoApp fnUse') bfNewF eqSlot boundF)
replaceDeepFocusUsage sig g gInner x (NCCoApp q) (ECoAppR f _) baseVal env (DFocusCoAppR inner) (TUOCoAppR fnUse) valTree lenV bfV =
    case replaceDeepFocusUsage sig g gInner x q f baseVal env inner fnUse valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusUsageReplacement k newF dF' fnUse' bfNewF eqSlot boundF) ->
            Just (DeepFocusUsageReplacement k newF dF' (TUOCoAppR fnUse') bfNewF eqSlot boundF)
replaceDeepFocusUsage sig g gInner x (NCCoApp q) (ESizeOrdApp f _) baseVal env (DFocusSizeOrdApp inner) (TUOSizeOrdApp fnUse) valTree lenV bfV =
    case replaceDeepFocusUsage sig g gInner x q f baseVal env inner fnUse valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusUsageReplacement k newF dF' fnUse' bfNewF eqSlot boundF) ->
            Just (DeepFocusUsageReplacement k newF dF' (TUOSizeOrdApp fnUse') bfNewF eqSlot boundF)
replaceDeepFocusUsage sig g gInner x (NCCase q _) (ECase _ s _ _) baseVal env (DFocusCase inner) (TUOCase (Is m) grade decl sUse aUse) valTree lenV bfV =
    case replaceDeepFocusUsage sig g gInner x q s baseVal env inner sUse valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusUsageReplacement k newS dS' sUse' bfNewS eqSlot boundS) ->
            case sameLenR (typedAltsUsageLen aUse) of
                Is da ->
                    case scaleDeepFocusStep x m k newS env bfNewS (typedUsageLen sUse') (typedUsageLen sUse) (typedAltsUsageLen aUse) lenV (typedUsageBF sUse') (typedUsageBF sUse) (typedAltsUsageBF aUse) bfV eqSlot boundS of
                        (bfNew, eqNew, bound) ->
                            Just (DeepFocusUsageReplacement (mMul m k) (uAdd (uScale m newS) (usageAt x da)) (addCtx (scaleCtx m dS') da) (TUOCase (Is m) grade decl sUse' aUse) bfNew eqNew bound)
replaceDeepFocusUsage sig g gInner x (NCCase q _) (ECaseMatch s _ _ _) baseVal env (DFocusCaseMatch inner) (TUOCaseMatch (Is m) sUse yUse nUse) valTree lenV bfV =
    case replaceDeepFocusUsage sig g gInner x q s baseVal env inner sUse valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusUsageReplacement k newS dS' sUse' bfNewS eqSlot boundS) ->
            let lenA = supCtxLen (typedUsageLen yUse) (typedUsageLen nUse)
                bfA = supCtxBF (sameLenTrans (sameLenSym (typedUsageLen yUse)) (typedUsageLen nUse)) (typedUsageBF yUse) (typedUsageBF nUse)
             in case sameLenR lenA of
                    Is da ->
                        case scaleDeepFocusStep x m k newS env bfNewS (typedUsageLen sUse') (typedUsageLen sUse) lenA lenV (typedUsageBF sUse') (typedUsageBF sUse) bfA bfV eqSlot boundS of
                            (bfNew, eqNew, bound) ->
                                Just (DeepFocusUsageReplacement (mMul m k) (uAdd (uScale m newS) (usageAt x da)) (addCtx (scaleCtx m dS') da) (TUOCaseMatch (Is m) sUse' yUse nUse) bfNew eqNew bound)
replaceDeepFocusUsage sig g gInner x (NCCaseLit q _ _ _) (ECaseLit s _ _ _ _) baseVal env (DFocusCaseLit inner) (TUOCaseLit (Is m) sUse aUse) valTree lenV bfV =
    case replaceDeepFocusUsage sig g gInner x q s baseVal env inner sUse valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusUsageReplacement k newS dS' sUse' bfNewS eqSlot boundS) ->
            case sameLenR (typedLitAltsUsageLen aUse) of
                Is da ->
                    case scaleDeepFocusStep x m k newS env bfNewS (typedUsageLen sUse') (typedUsageLen sUse) (typedLitAltsUsageLen aUse) lenV (typedUsageBF sUse') (typedUsageBF sUse) (typedLitAltsUsageBF aUse) bfV eqSlot boundS of
                        (bfNew, eqNew, bound) ->
                            Just (DeepFocusUsageReplacement (mMul m k) (uAdd (uScale m newS) (usageAt x da)) (addCtx (scaleCtx m dS') da) (TUOCaseLit (Is m) sUse' aUse) bfNew eqNew bound)
replaceDeepFocusUsage sig g gInner x (NCApp q _) (ECaseSolo s _) baseVal env (DFocusCaseSolo inner) (TUOCaseSolo (Is m) grade sUse aUse) valTree lenV bfV =
    case replaceDeepFocusUsage sig g gInner x q s baseVal env inner sUse valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusUsageReplacement k newS dS' sUse' bfNewS eqSlot boundS) ->
            let lenA = typedUsageLen aUse
                lenMS = scaleCtxLen m (typedUsageLen sUse)
                lenMS' = scaleCtxLen m (typedUsageLen sUse')
             in case (sameLenR lenA, addCtxComm (sameLenTrans (sameLenSym lenA) lenMS), addCtxComm (sameLenTrans (sameLenSym lenA) lenMS')) of
                    (Is da, Refl, Refl) ->
                        case scaleDeepFocusStep x m k newS env bfNewS (typedUsageLen sUse') (typedUsageLen sUse) lenA lenV (typedUsageBF sUse') (typedUsageBF sUse) (typedUsageBF aUse) bfV eqSlot boundS of
                            (bfNew, eqNew, bound) ->
                                Just (DeepFocusUsageReplacement (mMul m k) (uAdd (uScale m newS) (usageAt x da)) (addCtx da (scaleCtx m dS')) (TUOCaseSolo (Is m) grade sUse' aUse) bfNew eqNew bound)
replaceDeepFocusUsage sig g gInner x (NCIntAddLeft _ q _) (EIntAdd _ a _) baseVal env (DFocusIntAddLeft inner) (TUOIntAdd aUse bUse) valTree lenV bfV =
    case replaceDeepFocusUsage sig g gInner x q a baseVal env inner aUse valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusUsageReplacement k newA dA' aUse' bfNewA eqSlot boundA) ->
            let lenMB = scaleCtxLen MMany (typedUsageLen bUse)
                bfMB = scaleCtxBF MMany (typedUsageBF bUse)
             in case sameLenR lenMB of
                    Is db ->
                        case scaleDeepFocusStep x MMany k newA env bfNewA (typedUsageLen aUse') (typedUsageLen aUse) lenMB lenV (typedUsageBF aUse') (typedUsageBF aUse) bfMB bfV eqSlot boundA of
                            (bfNew, eqNew, bound) ->
                                Just (DeepFocusUsageReplacement (mMul MMany k) (uAdd (uScale MMany newA) (usageAt x db)) (addCtx (scaleCtx MMany dA') db) (TUOIntAdd aUse' bUse) bfNew eqNew bound)
replaceDeepFocusUsage sig g gInner x (NCIntAddRight _ _ q) (EIntAdd _ (ELit (LInt _)) b) baseVal env (DFocusIntAddRight inner) (TUOIntAdd aUse bUse) valTree lenV bfV =
    case replaceDeepFocusUsage sig g gInner x q b baseVal env inner bUse valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusUsageReplacement k newB dB' bUse' bfNewB eqSlot boundB) ->
            let lenMA = scaleCtxLen MMany (typedUsageLen aUse)
                bfMA = scaleCtxBF MMany (typedUsageBF aUse)
                lenMB = scaleCtxLen MMany (typedUsageLen bUse)
                lenMB' = scaleCtxLen MMany (typedUsageLen bUse')
             in case (sameLenR lenMA, addCtxComm (sameLenTrans (sameLenSym lenMA) lenMB), addCtxComm (sameLenTrans (sameLenSym lenMA) lenMB')) of
                    (Is da, Refl, Refl) ->
                        case scaleDeepFocusStep x MMany k newB env bfNewB (typedUsageLen bUse') (typedUsageLen bUse) lenMA lenV (typedUsageBF bUse') (typedUsageBF bUse) bfMA bfV eqSlot boundB of
                            (bfNew, eqNew, bound) ->
                                Just (DeepFocusUsageReplacement (mMul MMany k) (uAdd (uScale MMany newB) (usageAt x da)) (addCtx da (scaleCtx MMany dB')) (TUOIntAdd aUse bUse') bfNew eqNew bound)
replaceDeepFocusUsage sig g gInner x (NCLet _ q) (ELet _ dom2 _ body) baseVal env (DFocusLet inner) (TUOLet (Is p2) grade2 rhsUse bodyUse su2 ltv2) valTree lenV bfV =
    case weakenMultAppTreeZero sig (ETerm dom2) gInner (shiftEN (Succ x) baseVal) valTree of
        Nothing -> Nothing
        Just valTree' ->
            case replaceDeepFocusUsage sig g (ETerm dom2 : gInner) (Succ x) q body baseVal (FELet dom2 env) inner bodyUse valTree' lenV bfV of
                Nothing -> Nothing
                Just (DeepFocusUsageReplacement k newB _ bodyUse' bfNewB eqSlot boundBody) ->
                    case (typedUsageLen bodyUse, typedUsageLen bodyUse') of
                        (SameLenCons _ u2 lenDB, SameLenCons _ _ _) ->
                            case (uScaleZeroEq k, uAddZeroR u2, boundBody) of
                                (Refl, Refl, SCCons _ _ headSub tailSub) ->
                                    let su2' = subUsageTrans u2 headSub su2
                                        ltv2' = case ltv2 of
                                            LTVMany sm -> LTVMany sm
                                            LTVUnused tu -> LTVUnused (replaceDeepFocusIndex Zero (Succ x) q body baseVal LEZero inner tu)
                                        lenSR = scaleCtxLen p2 (typedUsageLen rhsUse)
                                        bfSR = scaleCtxBF p2 (typedUsageBF rhsUse)
                                     in case (sameLenR lenSR, sameLenR (typedUsageLen bodyUse')) of
                                            (Is scaledR, Is (_ : db')) ->
                                                case addDeepFocusLeft x k newB env bfNewB lenDB lenSR lenV bfSR eqSlot tailSub of
                                                    (bfNew, eqNew, bound) ->
                                                        Just (DeepFocusUsageReplacement k (uAdd newB (usageAt x scaledR)) (addCtx db' scaledR) (TUOLet (Is p2) grade2 rhsUse bodyUse' su2' ltv2') bfNew eqNew bound)
replaceDeepFocusUsage sig g gInner x (NCLetRhs qRhs _) (ELet _ _ rhs _) baseVal env (DFocusLetRhs innerRhs _) (TUOLet (Is p2) grade2 rhsUse bodyUse su2 ltv2) valTree lenV bfV =
    case replaceDeepFocusUsage sig g gInner x qRhs rhs baseVal env innerRhs rhsUse valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusUsageReplacement k newR dR' rhsUse' bfNewR eqSlot boundR) ->
            case (typedUsageLen bodyUse, typedUsageBF bodyUse) of
                (SameLenCons _ _ lenDB, BFCCons _ _ bfDB) ->
                    let lenSR = scaleCtxLen p2 (typedUsageLen rhsUse)
                        lenSR' = scaleCtxLen p2 (typedUsageLen rhsUse')
                     in case (sameLenR lenDB, addCtxComm (sameLenTrans (sameLenSym lenDB) lenSR), addCtxComm (sameLenTrans (sameLenSym lenDB) lenSR')) of
                            (Is db, Refl, Refl) ->
                                case scaleDeepFocusStep x p2 k newR env bfNewR (typedUsageLen rhsUse') (typedUsageLen rhsUse) lenDB lenV (typedUsageBF rhsUse') (typedUsageBF rhsUse) bfDB bfV eqSlot boundR of
                                    (bfNew, eqNew, bound) ->
                                        Just (DeepFocusUsageReplacement (mMul p2 k) (uAdd (uScale p2 newR) (usageAt x db)) (addCtx db (scaleCtx p2 dR')) (TUOLet (Is p2) grade2 rhsUse' bodyUse su2 ltv2) bfNew eqNew bound)

{- | Dereference an evaluated 'MultAppTree' value of a One let across arbitrary
deep demand contexts including nested 'NCLet' and 'NCLetRhs'.
-}
preserveNeedDeepDeref ::
    forall r dv db u0.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (value :: Expr) (body :: Expr) (q :: NeedCtx) ->
    NeedDeepFocus Zero body q ->
    NeedCtxReady q ->
    HasType sig g (ELet TMultOne dom value body) (lowerTy r) ->
    MultAppTree sig g value dom dv ->
    TypedUsageOk sig (ETerm dom : g) body r (u0 : db) ->
    SubUsage u0 (UMult MOne) ->
    RValue (eraseTerm value) ->
    Maybe (NeedBodyStep sig g (ELet TMultOne dom value body) (ELet TMultOne dom value (replaceDeepFocusHead q body (shiftE Zero value))) (lowerTy r) (addCtx db dv))
preserveNeedDeepDeref sig g dom value body q focus ready (TyLet kmp kdom typedValue typedBody fresh (LetIndexFresh bodyIndex)) valTree bodyUse headBound evaluated =
    case weakenMultAppTreeZero sig (ETerm dom) g value valTree of
        Nothing -> Nothing
        Just valCopyTree ->
            let valUse = multTreeUsage valTree
                lenV = typedUsageLen valUse
                bfV = typedUsageBF valUse
                typedCopy = tyWk @(ETerm dom) sig Zero g value InsZ typedValue
             in case (deepFocusErases Zero q body (shiftE Zero value) focus, eraseShift Zero value, shiftNShift0 (ctxDepth q) (eraseTerm value)) of
                    ((Refl, Refl), Refl, Refl) ->
                        case replaceDeepFocusUsage sig g (ETerm dom : g) Zero q body value (FEBase dom) focus bodyUse valCopyTree lenV bfV of
                            Nothing -> Nothing
                            Just (DeepFocusUsageReplacement k newU _ bodyUse' bfNew eqHead boundAll) ->
                                case (eqHead, typedUsageLen bodyUse', typedUsageLen bodyUse, sameLenR lenV) of
                                    (Refl, SameLenCons _ _ _, SameLenCons _ _ lenB, Is dv') ->
                                        case typedUsageBF bodyUse' of
                                            BFCCons uNew' bfNew' _ ->
                                                case oneFocusResidual k newU bfNew headBound of
                                                    (Refl, subK) ->
                                                        case (uScaleZeroEq k, uAddZeroR UZero, boundAll) of
                                                            (Refl, Refl, SCCons _ _ headSub tailSub) ->
                                                                case (subUsageZeroBF uNew' bfNew' headSub, scaleOneBudget lenV, sameLenR lenB) of
                                                                    (Refl, Refl, Is db') ->
                                                                        let bodyIndex' = replaceDeepFocusIndex Zero Zero q body value LEZero focus bodyIndex
                                                                            typedBody' = replaceDeepFocusTyping sig g (ETerm dom : g) Zero q body value (FEBase dom) focus typedBody typedCopy
                                                                            target = TyLet kmp kdom typedValue typedBody' fresh (LetIndexFresh bodyIndex')
                                                                            budgetBound =
                                                                                subCtxTrans
                                                                                    tailSub
                                                                                    (subCtxAdd (subCtxRefl db') (subCtxScaleBF k MOne bfV subK (subCtxRefl dv')))
                                                                         in Just
                                                                                ( NeedBodyStep
                                                                                    target
                                                                                    (NeedBodySpent (SpentOneBody evaluated target (NeedBodyLive bodyUse')))
                                                                                    budgetBound
                                                                                    (NDeref (Is q) evaluated ready)
                                                                                )

{- | Dereference an evaluated 'MultAppTree' value of a Many let across arbitrary
deep demand contexts including nested 'NCLet' and 'NCLetRhs'.
-}
preserveManyNeedDeepDeref ::
    forall r dv db u0.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (value :: Expr) (body :: Expr) (q :: NeedCtx) ->
    NeedDeepFocus Zero body q ->
    NeedCtxReady q ->
    HasType sig g (ELet TMultMany dom value body) (lowerTy r) ->
    MultAppTree sig g value dom dv ->
    TypedUsageOk sig (ETerm dom : g) body r (u0 : db) ->
    RValue (eraseTerm value) ->
    Maybe (LiveNeedStep sig g (ELet TMultMany dom value body) (ELet TMultMany dom value (replaceDeepFocusHead q body (shiftE Zero value))) (lowerTy r) (addCtx db (scaleCtx MMany dv)))
preserveManyNeedDeepDeref sig g dom value body q focus ready (TyLet KMultMany kdom typedValue typedBody fresh _) valTree bodyUse evaluated =
    case weakenMultAppTreeZero sig (ETerm dom) g value valTree of
        Nothing -> Nothing
        Just valCopyTree ->
            let valUse = multTreeUsage valTree
                lenV = typedUsageLen valUse
                bfV = typedUsageBF valUse
                typedCopy = tyWk @(ETerm dom) sig Zero g value InsZ typedValue
             in case (deepFocusErases Zero q body (shiftE Zero value) focus, eraseShift Zero value, shiftNShift0 (ctxDepth q) (eraseTerm value)) of
                    ((Refl, Refl), Refl, Refl) ->
                        case replaceDeepFocusUsage sig g (ETerm dom : g) Zero q body value (FEBase dom) focus bodyUse valCopyTree lenV bfV of
                            Nothing -> Nothing
                            Just (DeepFocusUsageReplacement k newU _ bodyUse' _ _ boundAll) ->
                                case (uScaleZeroEq k, uAddZeroR newU, boundAll) of
                                    (Refl, Refl, SCCons uNew' _ _ tailSub) ->
                                        case (typedUsageLen bodyUse, sameLenR lenV) of
                                            (SameLenCons _ _ lenB, Is dv') ->
                                                case sameLenR lenB of
                                                    Is db' ->
                                                        let typedBody' = replaceDeepFocusTyping sig g (ETerm dom : g) Zero q body value (FEBase dom) focus typedBody typedCopy
                                                            target = TyLet KMultMany kdom typedValue typedBody' fresh LetIndexMany
                                                            kToMany = subCtxScaleBF k MMany bfV SMMany (subCtxRefl dv')
                                                            lenMV = scaleCtxLen MMany lenV
                                                            manyAbsorb ::
                                                                SubCtx
                                                                    (addCtx (addCtx db' (scaleCtx MMany dv')) (scaleCtx MMany dv'))
                                                                    (addCtx db' (scaleCtx MMany dv'))
                                                            manyAbsorb =
                                                                case addCtxAssoc (sameLenTrans (sameLenSym lenB) lenMV) (sameLenTrans (sameLenSym lenMV) lenMV) of
                                                                    Refl -> subCtxAdd (subCtxRefl db') (subCtxAddManySelfBF dv' bfV)
                                                         in Just
                                                                ( LiveNeedStep
                                                                    target
                                                                    (TUOLet (Is MMany) MOMany valUse bodyUse' (subUsageMany uNew') (letIndexToTermVarOk MOMany LetIndexMany))
                                                                    (subCtxTrans (subCtxAdd (subCtxTrans tailSub (subCtxAdd (subCtxRefl db') kToMany)) (subCtxRefl (scaleCtx MMany dv'))) manyAbsorb)
                                                                    (NDeref (Is q) evaluated ready)
                                                                )

-- ---------------------------------------------------------------------------
-- 3. Spent-cell-aware evaluation usage and all 9 lifted congruences
-- ---------------------------------------------------------------------------

-- | Usage judgment admitting spent One cells in let bodies and demanded evaluation frames.
type NeedEvalUse :: Sig -> List Entry -> Expr -> Ty -> UsageCtx -> Type
data NeedEvalUse sig g e a d where
    NEULive :: TypedUsageOk sig g e a d -> NeedEvalUse sig g e a d
    NEUSpent ::
        RValue (eraseTerm rhs) ->
        HasType sig g (ELet TMultOne dom rhs body) (lowerTy r) ->
        NeedEvalUse sig (ETerm dom : g) body r (UZero : d) ->
        NeedEvalUse sig g (ELet TMultOne dom rhs body) (lowerTy r) d
    NEULet ::
        Is p ->
        MultOfTy (lenCtx g) mp p ->
        TypedUsageOk sig g rhs dom dr ->
        NeedEvalUse sig (ETerm dom : g) body r (u : db) ->
        SubUsage u (UMult p) ->
        LetTermVarOk p body ->
        NeedEvalUse sig g (ELet mp dom rhs body) (lowerTy r) (addCtx db (scaleCtx p dr))
    NEUApp ::
        Is p ->
        MultOfTy (lenCtx g) mp p ->
        NeedEvalUse sig g f (TArr tm mf mp h1 h2 dom res) df ->
        TypedUsageOk sig g arg dom da ->
        NeedEvalUse sig g (EApp f arg) res (addCtx df (scaleCtx p da))
    NEUAppR ::
        Is p ->
        MultOfTy (lenCtx g) mp p ->
        NeedEvalUse sig g f (TPi tm vis mp dom res) df ->
        TypedUsageOk sig g arg dom da ->
        NeedEvalUse sig g (EApp f arg) (instTm res arg) (addCtx df (scaleCtx p da))
    NEUTApp ::
        NeedEvalUse sig g f (TAll tm mf k b) d ->
        NeedEvalUse sig g (ETApp f t) (instTy b t) d
    NEUCoApp ::
        NeedEvalUse sig g f (TCoArr k1 k2 l r b) d ->
        NeedEvalUse sig g (ECoApp f co) (instCo b co) d
    NEUCoAppR ::
        NeedEvalUse sig g f (TCoArrR l r b) d ->
        NeedEvalUse sig g (ECoAppR f co) (instRCo b co) d
    NEUSizeOrdApp ::
        NeedEvalUse sig g f (TSizeArr p r) d ->
        NeedEvalUse sig g (ESizeOrdApp f ev) r d
    NEUCase ::
        Is qm ->
        MultOfTy (lenCtx g) q qm ->
        LookupAlg sig d ks cs ->
        KArgs sig g ts ks [] ->
        NeedEvalUse sig g scrut (tConApp d ts) ds ->
        TypedAltsUsageOk sig g q alts cs ts hr r da ->
        NeedEvalUse sig g (ECase q scrut r alts) r (addCtx (scaleCtx qm ds) da)
    NEUCaseMatch ::
        Is q ->
        NeedEvalUse sig g scrut TMatchability ds ->
        TypedUsageOk sig g m r dm ->
        TypedUsageOk sig g u r du ->
        NeedEvalUse sig g (ECaseMatch scrut r m u) r (addCtx (scaleCtx q ds) (supCtx dm du))
    NEUCaseSolo ::
        Is pm ->
        MultOfTy (lenCtx g) q pm ->
        NeedEvalUse sig g producer (TSolo a) dp ->
        TypedUsageOk sig g arm (TArr ModeP (TTm (EMatch Unmatchable)) q TypeHeadLifted h2 a r) da ->
        NeedEvalUse sig g (ECaseSolo producer arm) r (addCtx da (scaleCtx pm dp))
    NEUCaseR ::
        Is qm ->
        MultOfTy (lenCtx g) q qm ->
        LookupAlg sig d ks cs ->
        NeedEvalUse sig g scrut (tConApp d ts) ds ->
        TypedAltsRUsageOk sig g q alts cs ts idx d Zero r da ->
        NeedEvalUse sig g (ECaseR q idx scrut co r alts) r (addCtx (scaleCtx qm ds) da)
    NEUIntAddLeft ::
        NeedEvalUse sig g a (TPrim PInt) da ->
        TypedUsageOk sig g b (TPrim PInt) db ->
        NeedEvalUse sig g (EIntAdd w a b) (TPrim PInt) (addCtx (scaleCtx MMany da) (scaleCtx MMany db))
    NEUIntAddRight ::
        Is g ->
        NeedEvalUse sig g b (TPrim PInt) db ->
        NeedEvalUse sig g (EIntAdd w (ELit (LInt n)) b) (TPrim PInt) (addCtx (scaleCtx MMany (zeroCtx g)) (scaleCtx MMany db))
    NEUCaseLit ::
        Is q ->
        NeedEvalUse sig g scrut (TPrim p) ds ->
        TypedLitAltsUsageOk sig g p q ks arms def r da ->
        NeedEvalUse sig g (ECaseLit scrut r ks arms def) r (addCtx (scaleCtx q ds) da)

-- | Embed 'NeedBodyUse' into 'NeedEvalUse'.
fromNeedBodyUse :: NeedBodyUse sig g e a d -> NeedEvalUse sig g e a d
fromNeedBodyUse (NeedBodyLive u) = NEULive u
fromNeedBodyUse (NeedBodySpent (SpentOneBody rv ty body)) = NEUSpent rv ty (fromNeedBodyUse body)
fromNeedBodyUse (NeedBodyLet p grade rhs body su ltv) = NEULet p grade rhs (fromNeedBodyUse body) su ltv

-- | Collapse a 'NeedEvalUse' with no spent One cells back into 'TypedUsageOk'.
collapseLiveNeedEvalUse :: NeedEvalUse sig g e a d -> Maybe (TypedUsageOk sig g e a d)
collapseLiveNeedEvalUse (NEULive u) = Just u
collapseLiveNeedEvalUse (NEUSpent _ _ _) = Nothing
collapseLiveNeedEvalUse (NEULet isP grade rhs body su ltv) = case collapseLiveNeedEvalUse body of
    Just bodyLive -> Just (TUOLet isP grade rhs bodyLive su ltv)
    Nothing -> Nothing
collapseLiveNeedEvalUse (NEUApp isP grade fn arg) = case collapseLiveNeedEvalUse fn of
    Just fnLive -> Just (TUOApp isP grade fnLive arg)
    Nothing -> Nothing
collapseLiveNeedEvalUse (NEUAppR isP grade fn arg) = case collapseLiveNeedEvalUse fn of
    Just fnLive -> Just (TUOAppR isP grade fnLive arg)
    Nothing -> Nothing
collapseLiveNeedEvalUse (NEUTApp fn) = case collapseLiveNeedEvalUse fn of
    Just fnLive -> Just (TUOTApp fnLive)
    Nothing -> Nothing
collapseLiveNeedEvalUse (NEUCoApp fn) = case collapseLiveNeedEvalUse fn of
    Just fnLive -> Just (TUOCoApp fnLive)
    Nothing -> Nothing
collapseLiveNeedEvalUse (NEUCoAppR fn) = case collapseLiveNeedEvalUse fn of
    Just fnLive -> Just (TUOCoAppR fnLive)
    Nothing -> Nothing
collapseLiveNeedEvalUse (NEUSizeOrdApp fn) = case collapseLiveNeedEvalUse fn of
    Just fnLive -> Just (TUOSizeOrdApp fnLive)
    Nothing -> Nothing
collapseLiveNeedEvalUse (NEUCase isM grade decl _ scrut arms) = case collapseLiveNeedEvalUse scrut of
    Just scrutLive -> Just (TUOCase isM grade decl scrutLive arms)
    Nothing -> Nothing
collapseLiveNeedEvalUse (NEUCaseMatch isQ scrut yes no) = case collapseLiveNeedEvalUse scrut of
    Just scrutLive -> Just (TUOCaseMatch isQ scrutLive yes no)
    Nothing -> Nothing
collapseLiveNeedEvalUse (NEUCaseSolo isPm grade prod arm) = case collapseLiveNeedEvalUse prod of
    Just prodLive -> Just (TUOCaseSolo isPm grade prodLive arm)
    Nothing -> Nothing
collapseLiveNeedEvalUse (NEUCaseR isM grade decl scrut arms) = case collapseLiveNeedEvalUse scrut of
    Just scrutLive -> Just (TUOCaseR isM grade decl scrutLive arms)
    Nothing -> Nothing
collapseLiveNeedEvalUse (NEUIntAddLeft a b) = case collapseLiveNeedEvalUse a of
    Just aLive -> Just (TUOIntAdd aLive b)
    Nothing -> Nothing
collapseLiveNeedEvalUse (NEUIntAddRight isG b) = case collapseLiveNeedEvalUse b of
    Just bLive -> Just (TUOIntAdd (TUOLit isG) bLive)
    Nothing -> Nothing
collapseLiveNeedEvalUse (NEUCaseLit isQ scrut arms) = case collapseLiveNeedEvalUse scrut of
    Just scrutLive -> Just (TUOCaseLit isQ scrutLive arms)
    Nothing -> Nothing

-- | Length invariant of 'NeedEvalUse'.
needEvalUseLen :: NeedEvalUse sig g e a d -> SameLen g d
needEvalUseLen (NEULive u) = typedUsageLen u
needEvalUseLen (NEUSpent _ _ body) = case needEvalUseLen body of SameLenCons _ _ rest -> rest
needEvalUseLen (NEULet (Is p) _ rhs body _ _) = case needEvalUseLen body of
    SameLenCons _ _ lenB -> addCtxLen lenB (scaleCtxLen p (typedUsageLen rhs))
needEvalUseLen (NEUApp (Is p) _ fn arg) = addCtxLen (needEvalUseLen fn) (scaleCtxLen p (typedUsageLen arg))
needEvalUseLen (NEUAppR (Is p) _ fn arg) = addCtxLen (needEvalUseLen fn) (scaleCtxLen p (typedUsageLen arg))
needEvalUseLen (NEUTApp fn) = needEvalUseLen fn
needEvalUseLen (NEUCoApp fn) = needEvalUseLen fn
needEvalUseLen (NEUCoAppR fn) = needEvalUseLen fn
needEvalUseLen (NEUSizeOrdApp fn) = needEvalUseLen fn
needEvalUseLen (NEUCase (Is qm) _ _ _ scrut arms) = addCtxLen (scaleCtxLen qm (needEvalUseLen scrut)) (typedAltsUsageLen arms)
needEvalUseLen (NEUCaseMatch (Is q) scrut m u) = addCtxLen (scaleCtxLen q (needEvalUseLen scrut)) (supCtxLen (typedUsageLen m) (typedUsageLen u))
needEvalUseLen (NEUCaseSolo (Is pm) _ prod arm) = addCtxLen (typedUsageLen arm) (scaleCtxLen pm (needEvalUseLen prod))
needEvalUseLen (NEUCaseR (Is qm) _ _ scrut arms) = addCtxLen (scaleCtxLen qm (needEvalUseLen scrut)) (typedAltsRUsageLen arms)
needEvalUseLen (NEUIntAddLeft a b) = addCtxLen (scaleCtxLen MMany (needEvalUseLen a)) (scaleCtxLen MMany (typedUsageLen b))
needEvalUseLen (NEUIntAddRight (Is g) b) = addCtxLen (scaleCtxLen MMany (zeroCtxLen g)) (scaleCtxLen MMany (needEvalUseLen b))
needEvalUseLen (NEUCaseLit (Is q) scrut arms) = addCtxLen (scaleCtxLen q (needEvalUseLen scrut)) (typedLitAltsUsageLen arms)

-- | 'BotFreeCtx' invariant of 'NeedEvalUse'.
needEvalUseBF :: NeedEvalUse sig g e a d -> BotFreeCtx d
needEvalUseBF (NEULive u) = typedUsageBF u
needEvalUseBF (NEUSpent _ _ body) = case needEvalUseBF body of BFCCons _ _ rest -> rest
needEvalUseBF (NEULet (Is p) _ rhs body _ _) = case (needEvalUseLen body, needEvalUseBF body) of
    (SameLenCons _ _ lenB, BFCCons _ _ bfB) ->
        addCtxBF (sameLenTrans (sameLenSym lenB) (scaleCtxLen p (typedUsageLen rhs))) bfB (scaleCtxBF p (typedUsageBF rhs))
needEvalUseBF (NEUApp (Is p) _ fn arg) =
    addCtxBF (sameLenTrans (sameLenSym (needEvalUseLen fn)) (scaleCtxLen p (typedUsageLen arg))) (needEvalUseBF fn) (scaleCtxBF p (typedUsageBF arg))
needEvalUseBF (NEUAppR (Is p) _ fn arg) =
    addCtxBF (sameLenTrans (sameLenSym (needEvalUseLen fn)) (scaleCtxLen p (typedUsageLen arg))) (needEvalUseBF fn) (scaleCtxBF p (typedUsageBF arg))
needEvalUseBF (NEUTApp fn) = needEvalUseBF fn
needEvalUseBF (NEUCoApp fn) = needEvalUseBF fn
needEvalUseBF (NEUCoAppR fn) = needEvalUseBF fn
needEvalUseBF (NEUSizeOrdApp fn) = needEvalUseBF fn
needEvalUseBF (NEUCase (Is qm) _ _ _ scrut arms) =
    addCtxBF (sameLenTrans (sameLenSym (scaleCtxLen qm (needEvalUseLen scrut))) (typedAltsUsageLen arms)) (scaleCtxBF qm (needEvalUseBF scrut)) (typedAltsUsageBF arms)
needEvalUseBF (NEUCaseMatch (Is q) scrut m u) =
    addCtxBF
        (sameLenTrans (sameLenSym (scaleCtxLen q (needEvalUseLen scrut))) (supCtxLen (typedUsageLen m) (typedUsageLen u)))
        (scaleCtxBF q (needEvalUseBF scrut))
        (supCtxBF (sameLenTrans (sameLenSym (typedUsageLen m)) (typedUsageLen u)) (typedUsageBF m) (typedUsageBF u))
needEvalUseBF (NEUCaseSolo (Is pm) _ prod arm) =
    addCtxBF (sameLenTrans (sameLenSym (typedUsageLen arm)) (scaleCtxLen pm (needEvalUseLen prod))) (typedUsageBF arm) (scaleCtxBF pm (needEvalUseBF prod))
needEvalUseBF (NEUCaseR (Is qm) _ _ scrut arms) =
    addCtxBF (sameLenTrans (sameLenSym (scaleCtxLen qm (needEvalUseLen scrut))) (typedAltsRUsageLen arms)) (scaleCtxBF qm (needEvalUseBF scrut)) (typedAltsRUsageBF arms)
needEvalUseBF (NEUIntAddLeft a b) =
    addCtxBF (sameLenTrans (sameLenSym (scaleCtxLen MMany (needEvalUseLen a))) (scaleCtxLen MMany (typedUsageLen b))) (scaleCtxBF MMany (needEvalUseBF a)) (scaleCtxBF MMany (typedUsageBF b))
needEvalUseBF (NEUIntAddRight (Is g) b) =
    addCtxBF (sameLenTrans (sameLenSym (scaleCtxLen MMany (zeroCtxLen g))) (scaleCtxLen MMany (needEvalUseLen b))) (scaleCtxBF MMany (zeroCtxBF g)) (scaleCtxBF MMany (needEvalUseBF b))
  where
    zeroCtxBF :: foreach (h :: List Entry) -> BotFreeCtx (zeroCtx h)
    zeroCtxBF [] = BFCNil
    zeroCtxBF (_ : hs) = BFCCons UZero BFZero (zeroCtxBF hs)
needEvalUseBF (NEUCaseLit (Is q) scrut arms) =
    addCtxBF (sameLenTrans (sameLenSym (scaleCtxLen q (needEvalUseLen scrut))) (typedLitAltsUsageLen arms)) (scaleCtxBF q (needEvalUseBF scrut)) (typedLitAltsUsageBF arms)

-- | A zero sum of two bottom-free usages forces both summands to be 'UZero'.
addZeroLeftBF :: foreach (u :: Usage) (v :: Usage) -> BotFree u -> BotFree v -> uAdd u v :~: UZero -> u :~: UZero
addZeroLeftBF UZero UZero BFZero BFZero Refl = Refl

-- | A zero sum of two bottom-free usages forces the right summand to be 'UZero'.
addZeroRightBF :: foreach (u :: Usage) (v :: Usage) -> BotFree u -> BotFree v -> uAdd u v :~: UZero -> v :~: UZero
addZeroRightBF UZero UZero BFZero BFZero Refl = Refl

-- | A zero scaled bottom-free usage forces the inner usage to be 'UZero'.
scaleZeroInvBF :: foreach (m :: Mult) (u :: Usage) -> BotFree u -> uScale m u :~: UZero -> u :~: UZero
scaleZeroInvBF _ UZero BFZero Refl = Refl
scaleZeroInvBF m (UMult _) (BFMult _) eq = case m of
    MOne -> case eq of {}
    MMany -> case eq of {}
    MVar _ -> case eq of {}
    MMul _ _ -> case eq of {}

-- | Lookup the slot at index @x@ in a sum and conclude left summand is 'UZero'.
slotAddZeroL ::
    foreach (x :: Nat) ->
    SameLen g d1 ->
    SameLen g d2 ->
    BotFreeCtx d1 ->
    BotFreeCtx d2 ->
    usageAt x (addCtx d1 d2) :~: UZero ->
    usageAt x d1 :~: UZero
slotAddZeroL Zero SameLenNil SameLenNil _ _ Refl = Refl
slotAddZeroL (Succ _) SameLenNil SameLenNil _ _ Refl = Refl
slotAddZeroL Zero (SameLenCons _ u1 _) (SameLenCons _ u2 _) (BFCCons _ b1 _) (BFCCons _ b2 _) eq = addZeroLeftBF u1 u2 b1 b2 eq
slotAddZeroL (Succ x) (SameLenCons _ _ r1) (SameLenCons _ _ r2) (BFCCons _ _ b1) (BFCCons _ _ b2) eq = slotAddZeroL x r1 r2 b1 b2 eq

-- | Lookup the slot at index @x@ in a sum and conclude right summand is 'UZero'.
slotAddZeroR ::
    foreach (x :: Nat) ->
    SameLen g d1 ->
    SameLen g d2 ->
    BotFreeCtx d1 ->
    BotFreeCtx d2 ->
    usageAt x (addCtx d1 d2) :~: UZero ->
    usageAt x d2 :~: UZero
slotAddZeroR Zero SameLenNil SameLenNil _ _ Refl = Refl
slotAddZeroR (Succ _) SameLenNil SameLenNil _ _ Refl = Refl
slotAddZeroR Zero (SameLenCons _ u1 _) (SameLenCons _ u2 _) (BFCCons _ b1 _) (BFCCons _ b2 _) eq = addZeroRightBF u1 u2 b1 b2 eq
slotAddZeroR (Succ x) (SameLenCons _ _ r1) (SameLenCons _ _ r2) (BFCCons _ _ b1) (BFCCons _ _ b2) eq = slotAddZeroR x r1 r2 b1 b2 eq

-- | Lookup the slot at index @x@ in a scaled context and conclude inner slot is 'UZero'.
slotScaleZeroInv ::
    foreach (x :: Nat) (m :: Mult) ->
    SameLen g d ->
    BotFreeCtx d ->
    usageAt x (scaleCtx m d) :~: UZero ->
    usageAt x d :~: UZero
slotScaleZeroInv Zero _ SameLenNil _ Refl = Refl
slotScaleZeroInv (Succ _) _ SameLenNil _ Refl = Refl
slotScaleZeroInv Zero m (SameLenCons _ u _) (BFCCons _ bu _) eq = scaleZeroInvBF m u bu eq
slotScaleZeroInv (Succ x) m (SameLenCons _ _ r) (BFCCons _ _ br) eq = slotScaleZeroInv x m r br eq

-- | A demanded variable in 'LetBodySpine' cannot have 'UZero' usage under 'NeedEvalUse'.
needEvalSpineNotUnused ::
    foreach (x :: Nat) ->
    LetBodySpine x body q ->
    NeedEvalUse sig g body r d ->
    usageAt x d :~: UZero ->
    Void
needEvalSpineNotUnused x spine (NEULive u) eq = needBodySpineNotUnused x spine (NeedBodyLive u) eq
needEvalSpineNotUnused x (LetSpineApp spine) (NEUApp (Is p) _ fn arg) eq =
    needEvalSpineNotUnused x spine fn (slotAddZeroL x (needEvalUseLen fn) (scaleCtxLen p (typedUsageLen arg)) (needEvalUseBF fn) (scaleCtxBF p (typedUsageBF arg)) eq)
needEvalSpineNotUnused x (LetSpineApp spine) (NEUAppR (Is p) _ fn arg) eq =
    needEvalSpineNotUnused x spine fn (slotAddZeroL x (needEvalUseLen fn) (scaleCtxLen p (typedUsageLen arg)) (needEvalUseBF fn) (scaleCtxBF p (typedUsageBF arg)) eq)
needEvalSpineNotUnused x (LetSpineTApp spine) (NEUTApp fn) eq = needEvalSpineNotUnused x spine fn eq
needEvalSpineNotUnused x (LetSpineCoApp spine) (NEUCoApp fn) eq = needEvalSpineNotUnused x spine fn eq
needEvalSpineNotUnused x (LetSpineCoAppR spine) (NEUCoAppR fn) eq = needEvalSpineNotUnused x spine fn eq
needEvalSpineNotUnused x (LetSpineSizeOrdApp spine) (NEUSizeOrdApp fn) eq = needEvalSpineNotUnused x spine fn eq
needEvalSpineNotUnused x (LetSpineCase spine) (NEUCase (Is m) _ _ _ scrut arms) eq =
    let sZero = slotAddZeroL x (scaleCtxLen m (needEvalUseLen scrut)) (typedAltsUsageLen arms) (scaleCtxBF m (needEvalUseBF scrut)) (typedAltsUsageBF arms) eq
     in needEvalSpineNotUnused x spine scrut (slotScaleZeroInv x m (needEvalUseLen scrut) (needEvalUseBF scrut) sZero)
needEvalSpineNotUnused x (LetSpineCaseMatch spine) (NEUCaseMatch (Is m) scrut y n) eq =
    let lenA = supCtxLen (typedUsageLen y) (typedUsageLen n)
        bfA = supCtxBF (sameLenTrans (sameLenSym (typedUsageLen y)) (typedUsageLen n)) (typedUsageBF y) (typedUsageBF n)
        sZero = slotAddZeroL x (scaleCtxLen m (needEvalUseLen scrut)) lenA (scaleCtxBF m (needEvalUseBF scrut)) bfA eq
     in needEvalSpineNotUnused x spine scrut (slotScaleZeroInv x m (needEvalUseLen scrut) (needEvalUseBF scrut) sZero)
needEvalSpineNotUnused x (LetSpineCaseSolo spine) (NEUCaseSolo (Is m) _ prod arm) eq =
    let sZero = slotAddZeroR x (typedUsageLen arm) (scaleCtxLen m (needEvalUseLen prod)) (typedUsageBF arm) (scaleCtxBF m (needEvalUseBF prod)) eq
     in needEvalSpineNotUnused x spine prod (slotScaleZeroInv x m (needEvalUseLen prod) (needEvalUseBF prod) sZero)
needEvalSpineNotUnused x (LetSpineCaseR spine) (NEUCaseR (Is m) _ _ scrut arms) eq =
    let sZero = slotAddZeroL x (scaleCtxLen m (needEvalUseLen scrut)) (typedAltsRUsageLen arms) (scaleCtxBF m (needEvalUseBF scrut)) (typedAltsRUsageBF arms) eq
     in needEvalSpineNotUnused x spine scrut (slotScaleZeroInv x m (needEvalUseLen scrut) (needEvalUseBF scrut) sZero)
needEvalSpineNotUnused x (LetSpineIntAddLeft spine) (NEUIntAddLeft a b) eq =
    let sZero = slotAddZeroL x (scaleCtxLen MMany (needEvalUseLen a)) (scaleCtxLen MMany (typedUsageLen b)) (scaleCtxBF MMany (needEvalUseBF a)) (scaleCtxBF MMany (typedUsageBF b)) eq
     in needEvalSpineNotUnused x spine a (slotScaleZeroInv x MMany (needEvalUseLen a) (needEvalUseBF a) sZero)
needEvalSpineNotUnused _ (LetSpineIntAddLeft spine) (NEUIntAddRight _ _) _ = case spine of {}
needEvalSpineNotUnused x (LetSpineIntAddRight spine) (NEUIntAddLeft a b) eq =
    let sZero = slotAddZeroR x (scaleCtxLen MMany (needEvalUseLen a)) (scaleCtxLen MMany (typedUsageLen b)) (scaleCtxBF MMany (needEvalUseBF a)) (scaleCtxBF MMany (typedUsageBF b)) eq
     in needEvalSpineNotUnused x spine (NEULive b) (slotScaleZeroInv x MMany (typedUsageLen b) (typedUsageBF b) sZero)
needEvalSpineNotUnused x (LetSpineIntAddRight spine) (NEUIntAddRight (Is g) b) eq =
    let sZero = slotAddZeroR x (scaleCtxLen MMany (zeroCtxLen g)) (scaleCtxLen MMany (needEvalUseLen b)) (scaleCtxBF MMany (zeroCtxBF g)) (scaleCtxBF MMany (needEvalUseBF b)) eq
     in needEvalSpineNotUnused x spine b (slotScaleZeroInv x MMany (needEvalUseLen b) (needEvalUseBF b) sZero)
  where
    zeroCtxBF :: foreach (h :: List Entry) -> BotFreeCtx (zeroCtx h)
    zeroCtxBF [] = BFCNil
    zeroCtxBF (_ : hs) = BFCCons UZero BFZero (zeroCtxBF hs)
needEvalSpineNotUnused x (LetSpineCaseLit spine) (NEUCaseLit (Is m) scrut arms) eq =
    let sZero = slotAddZeroL x (scaleCtxLen m (needEvalUseLen scrut)) (typedLitAltsUsageLen arms) (scaleCtxBF m (needEvalUseBF scrut)) (typedLitAltsUsageBF arms) eq
     in needEvalSpineNotUnused x spine scrut (slotScaleZeroInv x m (needEvalUseLen scrut) (needEvalUseBF scrut) sZero)
needEvalSpineNotUnused x (LetSpineLet spine) (NEUSpent _ _ body) eq = needEvalSpineNotUnused (Succ x) spine body eq
needEvalSpineNotUnused x (LetSpineLet spine) (NEULet (Is p) _ rhs body _ _) eq =
    case (needEvalUseLen body, needEvalUseBF body) of
        (SameLenCons _ _ lenB, BFCCons _ _ bfB) ->
            let bZero = slotAddZeroL x lenB (scaleCtxLen p (typedUsageLen rhs)) bfB (scaleCtxBF p (typedUsageBF rhs)) eq
             in needEvalSpineNotUnused (Succ x) spine body bZero
needEvalSpineNotUnused _ (LetSpineRhs _ bodySpine) (NEUSpent _ _ body) _ =
    needEvalSpineNotUnused Zero bodySpine body Refl
needEvalSpineNotUnused x (LetSpineRhs rhsSpine _) (NEULet (Is p) _ rhs body _ _) eq =
    case (needEvalUseLen body, needEvalUseBF body) of
        (SameLenCons _ _ lenB, BFCCons _ _ bfB) ->
            let rZero = slotAddZeroR x lenB (scaleCtxLen p (typedUsageLen rhs)) bfB (scaleCtxBF p (typedUsageBF rhs)) eq
             in needEvalSpineNotUnused x rhsSpine (NEULive rhs) (slotScaleZeroInv x p (typedUsageLen rhs) (typedUsageBF rhs) rZero)

-- | A spent One cell cannot be demanded again under 'NeedEvalUse'.
spentOneEvalNotDemanded ::
    LetBodySpine Zero body q ->
    NeedCtxReady q ->
    NeedEvalUse sig (ETerm dom : g) body r (UZero : d) ->
    Void
spentOneEvalNotDemanded spine _ bodyUse = needEvalSpineNotUnused Zero spine bodyUse Refl

-- | A typed call-by-need state within a usage budget @bound@.
type NeedEvalState :: Sig -> List Entry -> Expr -> Ty -> UsageCtx -> Type
data NeedEvalState sig g e a bound where
    NeedEvalState ::
        HasType sig g e a ->
        NeedEvalUse sig g e a d ->
        SubCtx d bound ->
        NeedEvalState sig g e a bound

-- | One call-by-need step preserving 'NeedEvalUse' and the usage budget.
type NeedEvalStep :: Sig -> List Entry -> Expr -> Expr -> Ty -> UsageCtx -> Type
data NeedEvalStep sig g e e' a bound where
    NeedEvalStep ::
        HasType sig g e' a ->
        NeedEvalUse sig g e' a d ->
        SubCtx d bound ->
        NeedStep (eraseTerm e) (eraseTerm e') ->
        NeedEvalStep sig g e e' a bound

-- | A zero-usage context is bottom-free.
zeroCtxBF :: foreach (h :: List Entry) -> BotFreeCtx (zeroCtx h)
zeroCtxBF [] = BFCNil
zeroCtxBF (_ : hs) = BFCCons UZero BFZero (zeroCtxBF hs)

-- | Result of replacing the focused variable in 'NeedEvalUse' across 'NeedDeepFocus'.
type DeepFocusEvalReplacement :: Sig -> List Entry -> Nat -> Expr -> Ty -> UsageCtx -> UsageCtx -> Type
data DeepFocusEvalReplacement sig gInner x body' r oldCtx dv where
    DeepFocusEvalReplacement ::
        foreach (k :: Mult) (newU :: Usage) (newCtx :: UsageCtx) ->
        NeedEvalUse sig gInner body' r newCtx ->
        BotFree newU ->
        usageAt x oldCtx :~: uAdd (UMult k) newU ->
        SubCtx newCtx (addCtx (replaceSlotAt x newU oldCtx) (scaleCtx k (zerosPrefix x dv))) ->
        DeepFocusEvalReplacement sig gInner x body' r oldCtx dv

-- | Replace the focused variable in 'NeedEvalUse' across 'NeedDeepFocus' (including spent inner One cells).
replaceDeepFocusEvalUsage ::
    forall r dom domInner oldCtx dv.
    foreach (sig :: Sig) (g :: List Entry) (gInner :: List Entry) (x :: Nat) (q :: NeedCtx) (body :: Expr) (baseVal :: Expr) ->
    FocusEnv g dom gInner x domInner ->
    NeedDeepFocus x body q ->
    NeedEvalUse sig gInner body r oldCtx ->
    HasType sig gInner (shiftEN (Succ x) baseVal) domInner ->
    MultAppTree sig gInner (shiftEN (Succ x) baseVal) domInner (zerosPrefix x dv) ->
    SameLen g dv ->
    BotFreeCtx dv ->
    Maybe (DeepFocusEvalReplacement sig gInner x (replaceDeepFocusHead q body (shiftEN (Succ x) baseVal)) r oldCtx dv)
replaceDeepFocusEvalUsage sig g gInner x (NCApp q _) (EApp f _) baseVal env (DFocusApp inner) (NEUApp (Is p) grade fnUse argUse) typedCopy valTree lenV bfV =
    case replaceDeepFocusEvalUsage sig g gInner x q f baseVal env inner fnUse typedCopy valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusEvalReplacement k newF dF' fnUse' bfNewF eqSlot boundF) ->
            let lenS = scaleCtxLen p (typedUsageLen argUse)
                bfS = scaleCtxBF p (typedUsageBF argUse)
             in case sameLenR lenS of
                    Is scaledA ->
                        case addDeepFocusLeft x k newF env bfNewF (needEvalUseLen fnUse) lenS lenV bfS eqSlot boundF of
                            (bfNew, eqNew, bound) ->
                                Just (DeepFocusEvalReplacement k (uAdd newF (usageAt x scaledA)) (addCtx dF' scaledA) (NEUApp (Is p) grade fnUse' argUse) bfNew eqNew bound)
replaceDeepFocusEvalUsage sig g gInner x (NCApp q _) (EApp f _) baseVal env (DFocusApp inner) (NEUAppR (Is p) grade fnUse argUse) typedCopy valTree lenV bfV =
    case replaceDeepFocusEvalUsage sig g gInner x q f baseVal env inner fnUse typedCopy valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusEvalReplacement k newF dF' fnUse' bfNewF eqSlot boundF) ->
            let lenS = scaleCtxLen p (typedUsageLen argUse)
                bfS = scaleCtxBF p (typedUsageBF argUse)
             in case sameLenR lenS of
                    Is scaledA ->
                        case addDeepFocusLeft x k newF env bfNewF (needEvalUseLen fnUse) lenS lenV bfS eqSlot boundF of
                            (bfNew, eqNew, bound) ->
                                Just (DeepFocusEvalReplacement k (uAdd newF (usageAt x scaledA)) (addCtx dF' scaledA) (NEUAppR (Is p) grade fnUse' argUse) bfNew eqNew bound)
replaceDeepFocusEvalUsage sig g gInner x (NCUnbox q) (ETApp f _) baseVal env (DFocusTApp inner) (NEUTApp fnUse) typedCopy valTree lenV bfV =
    case replaceDeepFocusEvalUsage sig g gInner x q f baseVal env inner fnUse typedCopy valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusEvalReplacement k newF dF' fnUse' bfNewF eqSlot boundF) ->
            Just (DeepFocusEvalReplacement k newF dF' (NEUTApp fnUse') bfNewF eqSlot boundF)
replaceDeepFocusEvalUsage sig g gInner x (NCCoApp q) (ECoApp f _) baseVal env (DFocusCoApp inner) (NEUCoApp fnUse) typedCopy valTree lenV bfV =
    case replaceDeepFocusEvalUsage sig g gInner x q f baseVal env inner fnUse typedCopy valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusEvalReplacement k newF dF' fnUse' bfNewF eqSlot boundF) ->
            Just (DeepFocusEvalReplacement k newF dF' (NEUCoApp fnUse') bfNewF eqSlot boundF)
replaceDeepFocusEvalUsage sig g gInner x (NCCoApp q) (ECoAppR f _) baseVal env (DFocusCoAppR inner) (NEUCoAppR fnUse) typedCopy valTree lenV bfV =
    case replaceDeepFocusEvalUsage sig g gInner x q f baseVal env inner fnUse typedCopy valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusEvalReplacement k newF dF' fnUse' bfNewF eqSlot boundF) ->
            Just (DeepFocusEvalReplacement k newF dF' (NEUCoAppR fnUse') bfNewF eqSlot boundF)
replaceDeepFocusEvalUsage sig g gInner x (NCCoApp q) (ESizeOrdApp f _) baseVal env (DFocusSizeOrdApp inner) (NEUSizeOrdApp fnUse) typedCopy valTree lenV bfV =
    case replaceDeepFocusEvalUsage sig g gInner x q f baseVal env inner fnUse typedCopy valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusEvalReplacement k newF dF' fnUse' bfNewF eqSlot boundF) ->
            Just (DeepFocusEvalReplacement k newF dF' (NEUSizeOrdApp fnUse') bfNewF eqSlot boundF)
replaceDeepFocusEvalUsage sig g gInner x (NCCase q _) (ECase _ s _ _) baseVal env (DFocusCase inner) (NEUCase (Is m) grade decl args sUse aUse) typedCopy valTree lenV bfV =
    case replaceDeepFocusEvalUsage sig g gInner x q s baseVal env inner sUse typedCopy valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusEvalReplacement k newS dS' sUse' bfNewS eqSlot boundS) ->
            case sameLenR (typedAltsUsageLen aUse) of
                Is da ->
                    case scaleDeepFocusStep x m k newS env bfNewS (needEvalUseLen sUse') (needEvalUseLen sUse) (typedAltsUsageLen aUse) lenV (needEvalUseBF sUse') (needEvalUseBF sUse) (typedAltsUsageBF aUse) bfV eqSlot boundS of
                        (bfNew, eqNew, bound) ->
                            Just (DeepFocusEvalReplacement (mMul m k) (uAdd (uScale m newS) (usageAt x da)) (addCtx (scaleCtx m dS') da) (NEUCase (Is m) grade decl args sUse' aUse) bfNew eqNew bound)
replaceDeepFocusEvalUsage sig g gInner x (NCCase q _) (ECaseMatch s _ _ _) baseVal env (DFocusCaseMatch inner) (NEUCaseMatch (Is m) sUse yUse nUse) typedCopy valTree lenV bfV =
    case replaceDeepFocusEvalUsage sig g gInner x q s baseVal env inner sUse typedCopy valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusEvalReplacement k newS dS' sUse' bfNewS eqSlot boundS) ->
            let lenA = supCtxLen (typedUsageLen yUse) (typedUsageLen nUse)
                bfA = supCtxBF (sameLenTrans (sameLenSym (typedUsageLen yUse)) (typedUsageLen nUse)) (typedUsageBF yUse) (typedUsageBF nUse)
             in case sameLenR lenA of
                    Is da ->
                        case scaleDeepFocusStep x m k newS env bfNewS (needEvalUseLen sUse') (needEvalUseLen sUse) lenA lenV (needEvalUseBF sUse') (needEvalUseBF sUse) bfA bfV eqSlot boundS of
                            (bfNew, eqNew, bound) ->
                                Just (DeepFocusEvalReplacement (mMul m k) (uAdd (uScale m newS) (usageAt x da)) (addCtx (scaleCtx m dS') da) (NEUCaseMatch (Is m) sUse' yUse nUse) bfNew eqNew bound)
replaceDeepFocusEvalUsage sig g gInner x (NCCaseLit q _ _ _) (ECaseLit s _ _ _ _) baseVal env (DFocusCaseLit inner) (NEUCaseLit (Is m) sUse aUse) typedCopy valTree lenV bfV =
    case replaceDeepFocusEvalUsage sig g gInner x q s baseVal env inner sUse typedCopy valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusEvalReplacement k newS dS' sUse' bfNewS eqSlot boundS) ->
            case sameLenR (typedLitAltsUsageLen aUse) of
                Is da ->
                    case scaleDeepFocusStep x m k newS env bfNewS (needEvalUseLen sUse') (needEvalUseLen sUse) (typedLitAltsUsageLen aUse) lenV (needEvalUseBF sUse') (needEvalUseBF sUse) (typedLitAltsUsageBF aUse) bfV eqSlot boundS of
                        (bfNew, eqNew, bound) ->
                            Just (DeepFocusEvalReplacement (mMul m k) (uAdd (uScale m newS) (usageAt x da)) (addCtx (scaleCtx m dS') da) (NEUCaseLit (Is m) sUse' aUse) bfNew eqNew bound)
replaceDeepFocusEvalUsage sig g gInner x (NCApp q _) (ECaseSolo s _) baseVal env (DFocusCaseSolo inner) (NEUCaseSolo (Is m) grade sUse aUse) typedCopy valTree lenV bfV =
    case replaceDeepFocusEvalUsage sig g gInner x q s baseVal env inner sUse typedCopy valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusEvalReplacement k newS dS' sUse' bfNewS eqSlot boundS) ->
            let lenA = typedUsageLen aUse
                lenMS = scaleCtxLen m (needEvalUseLen sUse)
                lenMS' = scaleCtxLen m (needEvalUseLen sUse')
             in case (sameLenR lenA, addCtxComm (sameLenTrans (sameLenSym lenA) lenMS), addCtxComm (sameLenTrans (sameLenSym lenA) lenMS')) of
                    (Is da, Refl, Refl) ->
                        case scaleDeepFocusStep x m k newS env bfNewS (needEvalUseLen sUse') (needEvalUseLen sUse) lenA lenV (needEvalUseBF sUse') (needEvalUseBF sUse) (typedUsageBF aUse) bfV eqSlot boundS of
                            (bfNew, eqNew, bound) ->
                                Just (DeepFocusEvalReplacement (mMul m k) (uAdd (uScale m newS) (usageAt x da)) (addCtx da (scaleCtx m dS')) (NEUCaseSolo (Is m) grade sUse' aUse) bfNew eqNew bound)
replaceDeepFocusEvalUsage sig g gInner x (NCIntAddLeft _ q _) (EIntAdd _ a _) baseVal env (DFocusIntAddLeft inner) (NEUIntAddLeft aUse bUse) typedCopy valTree lenV bfV =
    case replaceDeepFocusEvalUsage sig g gInner x q a baseVal env inner aUse typedCopy valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusEvalReplacement k newA dA' aUse' bfNewA eqSlot boundA) ->
            let lenMB = scaleCtxLen MMany (typedUsageLen bUse)
                bfMB = scaleCtxBF MMany (typedUsageBF bUse)
             in case sameLenR lenMB of
                    Is db ->
                        case scaleDeepFocusStep x MMany k newA env bfNewA (needEvalUseLen aUse') (needEvalUseLen aUse) lenMB lenV (needEvalUseBF aUse') (needEvalUseBF aUse) bfMB bfV eqSlot boundA of
                            (bfNew, eqNew, bound) ->
                                Just (DeepFocusEvalReplacement (mMul MMany k) (uAdd (uScale MMany newA) (usageAt x db)) (addCtx (scaleCtx MMany dA') db) (NEUIntAddLeft aUse' bUse) bfNew eqNew bound)
replaceDeepFocusEvalUsage _ _ _ _ (NCIntAddLeft _ _ _) (EIntAdd _ (ELit (LInt _)) _) _ _ (DFocusIntAddLeft inner) (NEUIntAddRight _ _) _ _ _ _ =
    case inner of {}
replaceDeepFocusEvalUsage sig g gInner x (NCIntAddRight _ _ q) (EIntAdd _ (ELit (LInt _)) b) baseVal env (DFocusIntAddRight inner) (NEUIntAddLeft aUse bUse) _ valTree lenV bfV =
    case replaceDeepFocusUsage sig g gInner x q b baseVal env inner bUse valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusUsageReplacement k newB dB' bUse' bfNewB eqSlot boundB) ->
            let lenMA = scaleCtxLen MMany (needEvalUseLen aUse)
                bfMA = scaleCtxBF MMany (needEvalUseBF aUse)
                lenMB = scaleCtxLen MMany (typedUsageLen bUse)
                lenMB' = scaleCtxLen MMany (typedUsageLen bUse')
             in case (sameLenR lenMA, addCtxComm (sameLenTrans (sameLenSym lenMA) lenMB), addCtxComm (sameLenTrans (sameLenSym lenMA) lenMB')) of
                    (Is da, Refl, Refl) ->
                        case scaleDeepFocusStep x MMany k newB env bfNewB (typedUsageLen bUse') (typedUsageLen bUse) lenMA lenV (typedUsageBF bUse') (typedUsageBF bUse) bfMA bfV eqSlot boundB of
                            (bfNew, eqNew, bound) ->
                                Just (DeepFocusEvalReplacement (mMul MMany k) (uAdd (uScale MMany newB) (usageAt x da)) (addCtx da (scaleCtx MMany dB')) (NEUIntAddLeft aUse bUse') bfNew eqNew bound)
replaceDeepFocusEvalUsage sig g gInner x (NCIntAddRight _ _ q) (EIntAdd _ (ELit (LInt _)) b) baseVal env (DFocusIntAddRight inner) (NEUIntAddRight (Is _) bUse) typedCopy valTree lenV bfV =
    case replaceDeepFocusEvalUsage sig g gInner x q b baseVal env inner bUse typedCopy valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusEvalReplacement k newB dB' bUse' bfNewB eqSlot boundB) ->
            let lenMA = scaleCtxLen MMany (zeroCtxLen gInner)
                bfMA = scaleCtxBF MMany (zeroCtxBF gInner)
                lenMB = scaleCtxLen MMany (needEvalUseLen bUse)
                lenMB' = scaleCtxLen MMany (needEvalUseLen bUse')
             in case (sameLenR lenMA, addCtxComm (sameLenTrans (sameLenSym lenMA) lenMB), addCtxComm (sameLenTrans (sameLenSym lenMA) lenMB')) of
                    (Is da, Refl, Refl) ->
                        case scaleDeepFocusStep x MMany k newB env bfNewB (needEvalUseLen bUse') (needEvalUseLen bUse) lenMA lenV (needEvalUseBF bUse') (needEvalUseBF bUse) bfMA bfV eqSlot boundB of
                            (bfNew, eqNew, bound) ->
                                Just (DeepFocusEvalReplacement (mMul MMany k) (uAdd (uScale MMany newB) (usageAt x da)) (addCtx da (scaleCtx MMany dB')) (NEUIntAddRight (Is gInner) bUse') bfNew eqNew bound)
replaceDeepFocusEvalUsage sig g gInner x (NCLet _ q) (ELet _ dom2 _ body) baseVal env (DFocusLet inner) (NEULet (Is p2) grade2 rhsUse bodyUse su2 ltv2) typedCopy valTree lenV bfV =
    case weakenMultAppTreeZero sig (ETerm dom2) gInner (shiftEN (Succ x) baseVal) valTree of
        Nothing -> Nothing
        Just valTree' ->
            let typedCopy' = tyWk @(ETerm dom2) sig Zero gInner (shiftEN (Succ x) baseVal) InsZ typedCopy
             in case replaceDeepFocusEvalUsage sig g (ETerm dom2 : gInner) (Succ x) q body baseVal (FELet dom2 env) inner bodyUse typedCopy' valTree' lenV bfV of
                    Nothing -> Nothing
                    Just (DeepFocusEvalReplacement k newB _ bodyUse' bfNewB eqSlot boundBody) ->
                        case (needEvalUseLen bodyUse, needEvalUseLen bodyUse') of
                            (SameLenCons _ u2 lenDB, SameLenCons _ _ _) ->
                                case (uScaleZeroEq k, uAddZeroR u2, boundBody) of
                                    (Refl, Refl, SCCons _ _ headSub tailSub) ->
                                        let su2' = subUsageTrans u2 headSub su2
                                            ltv2' = case ltv2 of
                                                LTVMany sm -> LTVMany sm
                                                LTVUnused tu -> LTVUnused (replaceDeepFocusIndex Zero (Succ x) q body baseVal LEZero inner tu)
                                            lenSR = scaleCtxLen p2 (typedUsageLen rhsUse)
                                            bfSR = scaleCtxBF p2 (typedUsageBF rhsUse)
                                         in case (sameLenR lenSR, sameLenR (needEvalUseLen bodyUse')) of
                                                (Is scaledR, Is (_ : db')) ->
                                                    case addDeepFocusLeft x k newB env bfNewB lenDB lenSR lenV bfSR eqSlot tailSub of
                                                        (bfNew, eqNew, bound) ->
                                                            Just (DeepFocusEvalReplacement k (uAdd newB (usageAt x scaledR)) (addCtx db' scaledR) (NEULet (Is p2) grade2 rhsUse bodyUse' su2' ltv2') bfNew eqNew bound)
replaceDeepFocusEvalUsage sig g gInner x (NCLetRhs qRhs _) (ELet _ _ rhs _) baseVal env (DFocusLetRhs innerRhs _) (NEULet (Is p2) grade2 rhsUse bodyUse su2 ltv2) _ valTree lenV bfV =
    case replaceDeepFocusUsage sig g gInner x qRhs rhs baseVal env innerRhs rhsUse valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusUsageReplacement k newR dR' rhsUse' bfNewR eqSlot boundR) ->
            case (needEvalUseLen bodyUse, needEvalUseBF bodyUse) of
                (SameLenCons _ _ lenDB, BFCCons _ _ bfDB) ->
                    let lenSR = scaleCtxLen p2 (typedUsageLen rhsUse)
                        lenSR' = scaleCtxLen p2 (typedUsageLen rhsUse')
                     in case (sameLenR lenDB, addCtxComm (sameLenTrans (sameLenSym lenDB) lenSR), addCtxComm (sameLenTrans (sameLenSym lenDB) lenSR')) of
                            (Is db, Refl, Refl) ->
                                case scaleDeepFocusStep x p2 k newR env bfNewR (typedUsageLen rhsUse') (typedUsageLen rhsUse) lenDB lenV (typedUsageBF rhsUse') (typedUsageBF rhsUse) bfDB bfV eqSlot boundR of
                                    (bfNew, eqNew, bound) ->
                                        Just (DeepFocusEvalReplacement (mMul p2 k) (uAdd (uScale p2 newR) (usageAt x db)) (addCtx db (scaleCtx p2 dR')) (NEULet (Is p2) grade2 rhsUse' bodyUse su2 ltv2) bfNew eqNew bound)
replaceDeepFocusEvalUsage sig g gInner x (NCLet _ q) (ELet _ dom2 _ body) baseVal env (DFocusLet inner) (NEUSpent rv (TyLet kmp kdom rhsTy bodyTy fresh (LetIndexFresh bodyIdx)) bodyUse) typedCopy valTree lenV bfV =
    case weakenMultAppTreeZero sig (ETerm dom2) gInner (shiftEN (Succ x) baseVal) valTree of
        Nothing -> Nothing
        Just valTree' ->
            let typedCopy' = tyWk @(ETerm dom2) sig Zero gInner (shiftEN (Succ x) baseVal) InsZ typedCopy
             in case replaceDeepFocusEvalUsage sig g (ETerm dom2 : gInner) (Succ x) q body baseVal (FELet dom2 env) inner bodyUse typedCopy' valTree' lenV bfV of
                    Nothing -> Nothing
                    Just (DeepFocusEvalReplacement k newB _ bodyUse' bfNewB eqSlot boundBody) ->
                        case (uScaleZeroEq k, uAddZeroR UZero, boundBody, needEvalUseBF bodyUse', sameLenR (needEvalUseLen bodyUse')) of
                            (Refl, Refl, SCCons uNew2 _ headSub tailSub, BFCCons _ bfNew2 _, Is (_ : db')) ->
                                case subUsageZeroBF uNew2 bfNew2 headSub of
                                    Refl ->
                                        let bodyTy' = replaceDeepFocusTyping sig g (ETerm dom2 : gInner) (Succ x) q body baseVal (FELet dom2 env) inner bodyTy typedCopy'
                                            bodyIdx' = replaceDeepFocusIndex Zero (Succ x) q body baseVal LEZero inner bodyIdx
                                            target = TyLet kmp kdom rhsTy bodyTy' fresh (LetIndexFresh bodyIdx')
                                         in Just (DeepFocusEvalReplacement k newB db' (NEUSpent rv target bodyUse') bfNewB eqSlot tailSub)
replaceDeepFocusEvalUsage _ _ _ _ (NCLetRhs _ _) _ _ _ (DFocusLetRhs _ bodySpine) (NEUSpent _ _ bodyUse) _ _ _ _ =
    case needEvalSpineNotUnused Zero bodySpine bodyUse Refl of {}
replaceDeepFocusEvalUsage sig g gInner x q body baseVal env focus (NEULive u) _ valTree lenV bfV =
    case replaceDeepFocusUsage sig g gInner x q body baseVal env focus u valTree lenV bfV of
        Nothing -> Nothing
        Just (DeepFocusUsageReplacement k newU newCtx u' bfNew eqSlot bound) ->
            Just (DeepFocusEvalReplacement k newU newCtx (NEULive u') bfNew eqSlot bound)

{- | Dereference an evaluated 'MultAppTree' value of a One let across deep
demand contexts when the let body already uses 'NeedEvalUse' (e.g. contains
spent inner One cells).
-}
preserveNeedDeepDerefEval ::
    forall r dv db u0.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (value :: Expr) (body :: Expr) (q :: NeedCtx) ->
    NeedDeepFocus Zero body q ->
    NeedCtxReady q ->
    HasType sig g (ELet TMultOne dom value body) (lowerTy r) ->
    MultAppTree sig g value dom dv ->
    NeedEvalUse sig (ETerm dom : g) body r (u0 : db) ->
    SubUsage u0 (UMult MOne) ->
    RValue (eraseTerm value) ->
    Maybe (NeedEvalStep sig g (ELet TMultOne dom value body) (ELet TMultOne dom value (replaceDeepFocusHead q body (shiftE Zero value))) (lowerTy r) (addCtx db dv))
preserveNeedDeepDerefEval sig g dom value body q focus ready (TyLet kmp kdom typedValue typedBody fresh (LetIndexFresh bodyIndex)) valTree bodyUse headBound evaluated =
    case weakenMultAppTreeZero sig (ETerm dom) g value valTree of
        Nothing -> Nothing
        Just valCopyTree ->
            let valUse = multTreeUsage valTree
                lenV = typedUsageLen valUse
                bfV = typedUsageBF valUse
                typedCopy = tyWk @(ETerm dom) sig Zero g value InsZ typedValue
             in case (deepFocusErases Zero q body (shiftE Zero value) focus, eraseShift Zero value, shiftNShift0 (ctxDepth q) (eraseTerm value)) of
                    ((Refl, Refl), Refl, Refl) ->
                        case replaceDeepFocusEvalUsage sig g (ETerm dom : g) Zero q body value (FEBase dom) focus bodyUse typedCopy valCopyTree lenV bfV of
                            Nothing -> Nothing
                            Just (DeepFocusEvalReplacement k newU _ bodyUse' bfNew eqHead boundAll) ->
                                case (eqHead, needEvalUseLen bodyUse', needEvalUseLen bodyUse, sameLenR lenV) of
                                    (Refl, SameLenCons _ _ _, SameLenCons _ _ lenB, Is dv') ->
                                        case needEvalUseBF bodyUse' of
                                            BFCCons uNew' bfNew' _ ->
                                                case oneFocusResidual k newU bfNew headBound of
                                                    (Refl, subK) ->
                                                        case (uScaleZeroEq k, uAddZeroR UZero, boundAll) of
                                                            (Refl, Refl, SCCons _ _ headSub tailSub) ->
                                                                case (subUsageZeroBF uNew' bfNew' headSub, scaleOneBudget lenV, sameLenR lenB) of
                                                                    (Refl, Refl, Is db') ->
                                                                        let bodyIndex' = replaceDeepFocusIndex Zero Zero q body value LEZero focus bodyIndex
                                                                            typedBody' = replaceDeepFocusTyping sig g (ETerm dom : g) Zero q body value (FEBase dom) focus typedBody typedCopy
                                                                            target = TyLet kmp kdom typedValue typedBody' fresh (LetIndexFresh bodyIndex')
                                                                            budgetBound =
                                                                                subCtxTrans
                                                                                    tailSub
                                                                                    (subCtxAdd (subCtxRefl db') (subCtxScaleBF k MOne bfV subK (subCtxRefl dv')))
                                                                         in Just
                                                                                ( NeedEvalStep
                                                                                    target
                                                                                    (NEUSpent evaluated target bodyUse')
                                                                                    budgetBound
                                                                                    (NDeref (Is q) evaluated ready)
                                                                                )

{- | Dereference an evaluated 'MultAppTree' value of a Many let across deep
demand contexts when the let body already uses 'NeedEvalUse'.
-}
preserveManyNeedDeepDerefEval ::
    forall r dv db u0.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (value :: Expr) (body :: Expr) (q :: NeedCtx) ->
    NeedDeepFocus Zero body q ->
    NeedCtxReady q ->
    HasType sig g (ELet TMultMany dom value body) (lowerTy r) ->
    MultAppTree sig g value dom dv ->
    NeedEvalUse sig (ETerm dom : g) body r (u0 : db) ->
    RValue (eraseTerm value) ->
    Maybe (NeedEvalStep sig g (ELet TMultMany dom value body) (ELet TMultMany dom value (replaceDeepFocusHead q body (shiftE Zero value))) (lowerTy r) (addCtx db (scaleCtx MMany dv)))
preserveManyNeedDeepDerefEval sig g dom value body q focus ready (TyLet KMultMany kdom typedValue typedBody fresh _) valTree bodyUse evaluated =
    case weakenMultAppTreeZero sig (ETerm dom) g value valTree of
        Nothing -> Nothing
        Just valCopyTree ->
            let valUse = multTreeUsage valTree
                lenV = typedUsageLen valUse
                bfV = typedUsageBF valUse
                typedCopy = tyWk @(ETerm dom) sig Zero g value InsZ typedValue
             in case (deepFocusErases Zero q body (shiftE Zero value) focus, eraseShift Zero value, shiftNShift0 (ctxDepth q) (eraseTerm value)) of
                    ((Refl, Refl), Refl, Refl) ->
                        case replaceDeepFocusEvalUsage sig g (ETerm dom : g) Zero q body value (FEBase dom) focus bodyUse typedCopy valCopyTree lenV bfV of
                            Nothing -> Nothing
                            Just (DeepFocusEvalReplacement k newU _ bodyUse' _ _ boundAll) ->
                                case (uScaleZeroEq k, uAddZeroR newU, boundAll) of
                                    (Refl, Refl, SCCons uNew' _ _ tailSub) ->
                                        case (needEvalUseLen bodyUse, sameLenR lenV) of
                                            (SameLenCons _ _ lenB, Is dv') ->
                                                case sameLenR lenB of
                                                    Is db' ->
                                                        let typedBody' = replaceDeepFocusTyping sig g (ETerm dom : g) Zero q body value (FEBase dom) focus typedBody typedCopy
                                                            target = TyLet KMultMany kdom typedValue typedBody' fresh LetIndexMany
                                                            kToMany = subCtxScaleBF k MMany bfV SMMany (subCtxRefl dv')
                                                            lenMV = scaleCtxLen MMany lenV
                                                            manyAbsorb ::
                                                                SubCtx
                                                                    (addCtx (addCtx db' (scaleCtx MMany dv')) (scaleCtx MMany dv'))
                                                                    (addCtx db' (scaleCtx MMany dv'))
                                                            manyAbsorb =
                                                                case addCtxAssoc (sameLenTrans (sameLenSym lenB) lenMV) (sameLenTrans (sameLenSym lenMV) lenMV) of
                                                                    Refl -> subCtxAdd (subCtxRefl db') (subCtxAddManySelfBF dv' bfV)
                                                         in Just
                                                                ( NeedEvalStep
                                                                    target
                                                                    (NEULet (Is MMany) MOMany valUse bodyUse' (subUsageMany uNew') (letIndexToTermVarOk MOMany LetIndexMany))
                                                                    (subCtxTrans (subCtxAdd (subCtxTrans tailSub (subCtxAdd (subCtxRefl db') kToMany)) (subCtxRefl (scaleCtx MMany dv'))) manyAbsorb)
                                                                    (NDeref (Is q) evaluated ready)
                                                                )

-- | Force the RHS of a live let whose body uses 'NeedEvalUse'.
preserveNeedBodyForceEval ::
    forall r u0 db dr.
    foreach (sig :: Sig) (g :: List Entry) (mp :: Ty) (p :: Mult) (dom :: Ty) (rhs :: Expr) (rhs' :: Expr) (body :: Expr) (q :: NeedCtx) ->
    LetBodySpine Zero body q ->
    NeedCtxReady q ->
    HasKind sig g mp (KVal TMultiplicity) ->
    HasKind sig g dom KType ->
    HasType sig (ETerm dom : g) body r ->
    FreshTy Zero r ->
    LetIndexOk mp body ->
    MultOfTy (lenCtx g) mp p ->
    NeedEvalUse sig (ETerm dom : g) body r (u0 : db) ->
    SubUsage u0 (UMult p) ->
    LetTermVarOk p body ->
    LiveNeedStep sig g rhs rhs' dom dr ->
    NeedEvalStep sig g (ELet mp dom rhs body) (ELet mp dom rhs' body) (lowerTy r) (addCtx db (scaleCtx p dr))
preserveNeedBodyForceEval _ _ _ p _ _ _ body q spine ready kmp kdom typedBody fresh index grade bodyUse headBound checkedIndex (LiveNeedStep targetTyping targetUse sub step) =
    case (letBodySpineErases Zero body q spine, needEvalUseLen bodyUse) of
        (Refl, SameLenCons _ _ lenB) ->
            case sameLenR lenB of
                Is db ->
                    NeedEvalStep
                        (TyLet kmp kdom targetTyping typedBody fresh index)
                        (NEULet (Is p) grade targetUse bodyUse headBound checkedIndex)
                        (subCtxAdd (subCtxRefl db) (subCtxScaleBF p p (typedUsageBF targetUse) SMRefl sub))
                        (NForce (Is q) ready step)

-- | Lift a 'LiveNeedStep' to 'NeedEvalStep'.
liveToEvalStep :: LiveNeedStep sig g e e' a bound -> NeedEvalStep sig g e e' a bound
liveToEvalStep (LiveNeedStep ty u sub step) = NeedEvalStep ty (NEULive u) sub step

-- | Lift a 'NeedBodyStep' to 'NeedEvalStep'.
bodyToEvalStep :: NeedBodyStep sig g e e' a bound -> NeedEvalStep sig g e e' a bound
bodyToEvalStep (NeedBodyStep ty u sub step) = NeedEvalStep ty (fromNeedBodyUse u) sub step

-- | Congruence 1a: ordinary application left frame under 'NeedEvalUse'.
preserveNeedEvalAppL ::
    foreach (p :: Mult) ->
    MultOfTy (lenCtx g) mp p ->
    HasType sig g arg dom ->
    TypedUsageOk sig g arg dom da ->
    NeedEvalStep sig g f f' (TArr tm mf mp h1 h2 dom res) df ->
    NeedEvalStep sig g (EApp f arg) (EApp f' arg) res (addCtx df (scaleCtx p da))
preserveNeedEvalAppL p grade argTy argUse (NeedEvalStep fTy' fUse' fBound edge) =
    case sameLenR (scaleCtxLen p (typedUsageLen argUse)) of
        Is scaledA ->
            NeedEvalStep (TyApp fTy' argTy) (NEUApp (Is p) grade fUse' argUse) (subCtxAdd fBound (subCtxRefl scaledA)) (NAppL edge)

-- | Congruence 1b: retained application left frame under 'NeedEvalUse'.
preserveNeedEvalAppRL ::
    foreach (p :: Mult) ->
    MultOfTy (lenCtx g) mp p ->
    HasType sig g arg dom ->
    TypedUsageOk sig g arg dom da ->
    NeedEvalStep sig g f f' (TPi tm vis mp dom res) df ->
    NeedEvalStep sig g (EApp f arg) (EApp f' arg) (instTm res arg) (addCtx df (scaleCtx p da))
preserveNeedEvalAppRL p grade argTy argUse (NeedEvalStep fTy' fUse' fBound edge) =
    case sameLenR (scaleCtxLen p (typedUsageLen argUse)) of
        Is scaledA ->
            NeedEvalStep (TyAppR fTy' argTy) (NEUAppR (Is p) grade fUse' argUse) (subCtxAdd fBound (subCtxRefl scaledA)) (NAppL edge)

-- | Congruence 2: type application (unbox) frame under 'NeedEvalUse'.
preserveNeedEvalTApp ::
    HasKind sig g t k ->
    NeedEvalStep sig g f f' (TAll tm mf k b) df ->
    NeedEvalStep sig g (ETApp f t) (ETApp f' t) (instTy b t) df
preserveNeedEvalTApp kt (NeedEvalStep fTy' fUse' fBound edge) =
    NeedEvalStep (TyTApp fTy' kt) (NEUTApp fUse') fBound (NUnboxCong edge)

-- | Congruence 3a: nominal coercion application frame under 'NeedEvalUse'.
preserveNeedEvalCoApp ::
    CoHas sig g co l r ->
    NeedEvalStep sig g f f' (TCoArr k1 k2 l r b) df ->
    NeedEvalStep sig g (ECoApp f co) (ECoApp f' co) (instCo b co) df
preserveNeedEvalCoApp co (NeedEvalStep fTy' fUse' fBound edge) =
    NeedEvalStep (TyCoApp fTy' co) (NEUCoApp fUse') fBound (NCoAppCong edge)

-- | Congruence 3b: representational coercion application frame under 'NeedEvalUse'.
preserveNeedEvalCoAppR ::
    RCoHas sig g co l r ->
    NeedEvalStep sig g f f' (TCoArrR l r b) df ->
    NeedEvalStep sig g (ECoAppR f co) (ECoAppR f' co) (instRCo b co) df
preserveNeedEvalCoAppR co (NeedEvalStep fTy' fUse' fBound edge) =
    NeedEvalStep (TyCoAppR fTy' co) (NEUCoAppR fUse') fBound (NCoAppCong edge)

-- | Congruence 3c: size-order application frame under 'NeedEvalUse'.
preserveNeedEvalSizeOrdApp ::
    SizeOrdHas sig g ev p ->
    NeedEvalStep sig g f f' (TSizeArr p r) df ->
    NeedEvalStep sig g (ESizeOrdApp f ev) (ESizeOrdApp f' ev) r df
preserveNeedEvalSizeOrdApp ev (NeedEvalStep fTy' fUse' fBound edge) =
    NeedEvalStep (TySizeOrdApp fTy' ev) (NEUSizeOrdApp fUse') fBound (NCoAppCong edge)

-- | Congruence 4a: ordinary constructor case scrutinee under 'NeedEvalUse'.
preserveNeedEvalCase ::
    foreach (m :: Mult) ->
    HasKind sig g q (KVal TMultiplicity) ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    RuntimeType sig g hrT r ->
    AltsOk sig g q alts cs ts hrT r ->
    TypedAltsUsageOk sig g q alts cs ts hrU r da ->
    NeedEvalStep sig g scrut scrut' (tConApp d ts) ds ->
    NeedEvalStep sig g (ECase q scrut r alts) (ECase q scrut' r alts) r (addCtx (scaleCtx m ds) da)
preserveNeedEvalCase m kq grade decl args kr arms armUse (NeedEvalStep sTy' sUse' sBound edge) =
    case sameLenR (typedAltsUsageLen armUse) of
        Is da ->
            NeedEvalStep
                (TyCase kq sTy' decl args kr arms)
                (NEUCase (Is m) grade decl args sUse' armUse)
                (subCtxAdd (subCtxScaleBF m m (needEvalUseBF sUse') SMRefl sBound) (subCtxRefl da))
                (NCaseScrut edge)

-- | Congruence 4b: matchability case scrutinee under 'NeedEvalUse'.
preserveNeedEvalCaseMatch ::
    foreach (q :: Mult) ->
    RuntimeType sig g hr r ->
    HasType sig g y r ->
    HasType sig g n r ->
    TypedUsageOk sig g y r dy ->
    TypedUsageOk sig g n r dn ->
    NeedEvalStep sig g scrut scrut' TMatchability ds ->
    NeedEvalStep sig g (ECaseMatch scrut r y n) (ECaseMatch scrut' r y n) r (addCtx (scaleCtx q ds) (supCtx dy dn))
preserveNeedEvalCaseMatch q kr yTy nTy yUse nUse (NeedEvalStep sTy' sUse' sBound edge) =
    case sameLenR (supCtxLen (typedUsageLen yUse) (typedUsageLen nUse)) of
        Is da ->
            NeedEvalStep
                (TyCaseMatch sTy' kr yTy nTy)
                (NEUCaseMatch (Is q) sUse' yUse nUse)
                (subCtxAdd (subCtxScaleBF q q (needEvalUseBF sUse') SMRefl sBound) (subCtxRefl da))
                (NCaseScrut edge)

-- | Congruence 4c: Solo case producer under 'NeedEvalUse'.
preserveNeedEvalCaseSolo ::
    foreach (pm :: Mult) ->
    SoloArmMult q ->
    MultOfTy (lenCtx g) q pm ->
    HasType sig g arm (TArr ModeP (TTm (EMatch Unmatchable)) q TypeHeadLifted hrT a r) ->
    RuntimeType sig g hrT r ->
    TypedUsageOk sig g arm (TArr ModeP (TTm (EMatch Unmatchable)) q TypeHeadLifted hrU a r) da ->
    NeedEvalStep sig g prod prod' (TSolo a) dp ->
    NeedEvalStep sig g (ECaseSolo prod arm) (ECaseSolo prod' arm) r (addCtx da (scaleCtx pm dp))
preserveNeedEvalCaseSolo pm mult grade armTy kr armUse (NeedEvalStep pTy' pUse' pBound edge) =
    case sameLenR (typedUsageLen armUse) of
        Is da ->
            NeedEvalStep
                (TyCaseSolo mult pTy' armTy kr)
                (NEUCaseSolo (Is pm) grade pUse' armUse)
                (subCtxAdd (subCtxRefl da) (subCtxScaleBF pm pm (needEvalUseBF pUse') SMRefl pBound))
                (NAppL edge)

-- | Congruence 5: retained constructor case scrutinee under 'NeedEvalUse'.
preserveNeedEvalCaseR ::
    foreach (m :: Mult) ->
    HasKind sig g q (KVal TMultiplicity) ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    HasKind sig g idx (KVal (tConApp d ts)) ->
    CoHas sig g co idx (reflect scrut) ->
    CoHas sig g link (reflect scrut) (reflect scrut') ->
    HasKind sig g r KType ->
    AltsROk sig g q alts cs ts idx d Zero r ->
    TypedAltsRUsageOk sig g q alts cs ts idx d Zero r da ->
    NeedEvalStep sig g scrut scrut' (tConApp d ts) ds ->
    NeedEvalStep sig g (ECaseR q idx scrut co r alts) (ECaseR q idx scrut' (CoTrans co link) r alts) r (addCtx (scaleCtx m ds) da)
preserveNeedEvalCaseR m kq grade decl args ki old link kr arms armUse (NeedEvalStep sTy' sUse' sBound edge) =
    case sameLenR (typedAltsRUsageLen armUse) of
        Is da ->
            NeedEvalStep
                (TyCaseR kq sTy' ki (CTrans old link) decl args kr arms)
                (NEUCaseR (Is m) grade decl sUse' armUse)
                (subCtxAdd (subCtxScaleBF m m (needEvalUseBF sUse') SMRefl sBound) (subCtxRefl da))
                (NCaseRScrut edge)

-- | Congruence 6: primitive addition left operand under 'NeedEvalUse'.
preserveNeedEvalIntAddLeft ::
    HasType sig g b (TPrim PInt) ->
    TypedUsageOk sig g b (TPrim PInt) db ->
    NeedEvalStep sig g a a' (TPrim PInt) da ->
    NeedEvalStep sig g (EIntAdd w a b) (EIntAdd w a' b) (TPrim PInt) (addCtx (scaleCtx MMany da) (scaleCtx MMany db))
preserveNeedEvalIntAddLeft bTy bUse (NeedEvalStep aTy' aUse' aBound edge) =
    case sameLenR (scaleCtxLen MMany (typedUsageLen bUse)) of
        Is db ->
            NeedEvalStep
                (TyIntAdd aTy' bTy)
                (NEUIntAddLeft aUse' bUse)
                (subCtxAdd (subCtxScaleBF MMany MMany (needEvalUseBF aUse') SMRefl aBound) (subCtxRefl db))
                (NIntAddLeft edge)

-- | Congruence 7: primitive addition right operand under 'NeedEvalUse'.
preserveNeedEvalIntAddRight ::
    foreach (g :: List Entry) ->
    NeedEvalStep sig g b b' (TPrim PInt) db ->
    NeedEvalStep sig g (EIntAdd w (ELit (LInt n)) b) (EIntAdd w (ELit (LInt n)) b') (TPrim PInt) (addCtx (scaleCtx MMany (zeroCtx g)) (scaleCtx MMany db))
preserveNeedEvalIntAddRight g (NeedEvalStep bTy' bUse' bBound edge) =
    NeedEvalStep
        (TyIntAdd TyLit bTy')
        (NEUIntAddRight (Is g) bUse')
        (subCtxAdd (subCtxRefl (scaleCtx MMany (zeroCtx g))) (subCtxScaleBF MMany MMany (needEvalUseBF bUse') SMRefl bBound))
        (NIntAddRight edge)

-- | Congruence 8: literal case scrutinee under 'NeedEvalUse'.
preserveNeedEvalCaseLit ::
    foreach (q :: Mult) ->
    RuntimeType sig g hr r ->
    validKeys p ks :~: True ->
    LitBranches sig (ETerm (TPrim p) : g) ks arms (shiftTy Zero r) ->
    HasType sig (ETerm (TPrim p) : g) def (shiftTy Zero r) ->
    TypedLitAltsUsageOk sig g p q ks arms def r da ->
    NeedEvalStep sig g scrut scrut' (TPrim p) ds ->
    NeedEvalStep sig g (ECaseLit scrut r ks arms def) (ECaseLit scrut' r ks arms def) r (addCtx (scaleCtx q ds) da)
preserveNeedEvalCaseLit q kr valid branches defTy armUse (NeedEvalStep sTy' sUse' sBound edge) =
    case sameLenR (typedLitAltsUsageLen armUse) of
        Is da ->
            NeedEvalStep
                (TyCaseLit sTy' kr valid branches defTy)
                (NEUCaseLit (Is q) sUse' armUse)
                (subCtxAdd (subCtxScaleBF q q (needEvalUseBF sUse') SMRefl sBound) (subCtxRefl da))
                (NCaseLitScrut edge)

-- | Congruence 9a: live let body step under 'NeedEvalUse'.
preserveNeedEvalLetBodyLive ::
    foreach (pm :: Mult) ->
    HasKind sig g mp (KVal TMultiplicity) ->
    HasKind sig g dom KType ->
    HasType sig g rhs dom ->
    FreshTy Zero r ->
    MultOfTy (lenCtx g) mp pm ->
    TypedUsageOk sig g rhs dom dr ->
    SubUsage u (UMult pm) ->
    LetIndexOk mp body' ->
    NeedEvalStep sig (ETerm dom : g) body body' r (u : db) ->
    NeedEvalStep sig g (ELet mp dom rhs body) (ELet mp dom rhs body') (lowerTy r) (addCtx db (scaleCtx pm dr))
preserveNeedEvalLetBodyLive pm kmp kdom rhsTy fresh grade rhsUse headBound index' (NeedEvalStep bodyTy' bodyUse' (SCCons _ uOld headSub tailSub) edge) =
    case sameLenR (scaleCtxLen pm (typedUsageLen rhsUse)) of
        Is scaledR ->
            NeedEvalStep
                (TyLet kmp kdom rhsTy bodyTy' fresh index')
                (NEULet (Is pm) grade rhsUse bodyUse' (subUsageTrans uOld headSub headBound) (letIndexToTermVarOk grade index'))
                (subCtxAdd tailSub (subCtxRefl scaledR))
                (NLetBody edge)

-- | Congruence 9b: spent One let body step under 'NeedEvalUse'.
preserveNeedEvalLetBodySpent ::
    HasKind sig g dom KType ->
    HasType sig g rhs dom ->
    RValue (eraseTerm rhs) ->
    FreshTy Zero r ->
    LetIndexOk TMultOne body' ->
    NeedEvalStep sig (ETerm dom : g) body body' r (UZero : db) ->
    NeedEvalStep sig g (ELet TMultOne dom rhs body) (ELet TMultOne dom rhs body') (lowerTy r) db
preserveNeedEvalLetBodySpent kdom rhsTy evaluated fresh index' (NeedEvalStep bodyTy' bodyUse' (SCCons uNew _ headSub tailSub) edge) =
    case needEvalUseBF bodyUse' of
        BFCCons _ bfNew _ ->
            case subUsageZeroBF uNew bfNew headSub of
                Refl ->
                    let target = TyLet KMultOne kdom rhsTy bodyTy' fresh index'
                     in NeedEvalStep target (NEUSpent evaluated target bodyUse') tailSub (NLetBody edge)

-- ---------------------------------------------------------------------------
-- 4. Unified single-step and multi-step operational preservation
-- ---------------------------------------------------------------------------

-- | Select the branch target of a matchability case.
matchTarget :: MatchFlag -> Expr -> Expr -> Expr
matchTarget Matchable m _ = m
matchTarget Unmatchable _ u = u

{- | Explicit typed call-by-need step witness covering all 30 'NeedStep' rules
over the 'MultAppTree' fragment.
-}
type TypedNeedStep :: Sig -> List Entry -> Expr -> Expr -> Ty -> UsageCtx -> Type
data TypedNeedStep sig g e e' a bound where
    -- 1. Beta (ordinary ELam and retained ELamR)
    TNSBeta ::
        HasKind sig g dom KType ->
        HasType sig g (EApp (ELam mode mp dom body) arg) a ->
        TypedUsageOk sig g (EApp (ELam mode mp dom body) arg) a bound ->
        LetIndexOk mp body ->
        TypedNeedStep sig g (EApp (ELam mode mp dom body) arg) (ELet mp dom arg body) a bound
    TNSBetaR ::
        Is pm ->
        Is b ->
        Is arg ->
        HasKind sig g mp (KVal TMultiplicity) ->
        HasKind sig g dom KType ->
        HasType sig (ERet dom : g) body b ->
        HasType sig g arg dom ->
        MultOfTy (lenCtx g) mp pm ->
        TypedUsageOk sig (ERet dom : g) body b (u0 : db) ->
        SubUsage u0 (UMult pm) ->
        TypedUsageOk sig g arg dom da ->
        FreshTy Zero b ->
        LetIndexOk mp body ->
        TypedNeedStep sig g (EApp (ELamR mode vis mp dom body) arg) (ELet mp dom arg body) (instTm b arg) (addCtx db (scaleCtx pm da))
    -- 2. Fixpoint
    TNSFix ::
        Is a ->
        HasType sig g (EFix a body) a ->
        TypedUsageOk sig g (EFix a body) a bound ->
        TypedNeedStep sig g (EFix a body) (ELet TMultMany a (EFix a body) body) a bound
    -- 3. Unbox (multiplicity beta and general non-multiplicity erased type beta)
    TNSUnboxMult ::
        LiveNeedStep sig g (ETApp (ETLam mode (KVal TMultiplicity) body) t) (substE Zero (typeRepl t) body) target bound ->
        TypedNeedStep sig g (ETApp (ETLam mode (KVal TMultiplicity) body) t) (substE Zero (typeRepl t) body) target bound
    TNSUnboxTree ::
        LiveNeedStep sig g (ETApp (ETLam mode k body) t) (substE Zero (typeRepl t) body) target bound ->
        TypedNeedStep sig g (ETApp (ETLam mode k body) t) (substE Zero (typeRepl t) body) target bound
    -- 4. Coercion beta (nominal, representational, size-order via MultAppTree)
    TNSCoBeta ::
        LiveNeedStep sig g (ECoApp (ECoLam l r body) co) (substE Zero (coerRepl co) body) target bound ->
        TypedNeedStep sig g (ECoApp (ECoLam l r body) co) (substE Zero (coerRepl co) body) target bound
    TNSCoBetaR ::
        LiveNeedStep sig g (ECoAppR (ECoLamR l r body) co) (substE Zero (repRepl co) body) target bound ->
        TypedNeedStep sig g (ECoAppR (ECoLamR l r body) co) (substE Zero (repRepl co) body) target bound
    TNSSizeOrdBeta ::
        LiveNeedStep sig g (ESizeOrdApp (ESizeOrdLam p body) ev) (substE Zero (sizeOrdRepl ev) body) r bound ->
        TypedNeedStep sig g (ESizeOrdApp (ESizeOrdLam p body) ev) (substE Zero (sizeOrdRepl ev) body) r bound
    -- 5. Ordinary case (all 6 slot kinds), matchability case, and Solo case
    TNSCase ::
        Is sig ->
        Is g ->
        Is q ->
        Is d ->
        Is i ->
        Is ts ->
        Is ord ->
        Is xs ->
        Is kos ->
        Is es ->
        Is r ->
        Is alts ->
        HasType sig g (ECase q (ECon d i ts ord xs kos es) r alts) r ->
        MultAppTree sig g (ECase q (ECon d i ts ord xs kos es) r alts) r bound ->
        FieldsReady ELit ord es ->
        Lookup alts i arm ->
        TypedNeedStep sig g (ECase q (ECon d i ts ord xs kos es) r alts) (applyOrd ord arm xs kos es) r bound
    TNSCaseMatch ::
        Is sig ->
        Is g ->
        Is flag ->
        Is m ->
        Is u ->
        HasType sig g (ECaseMatch (EMatch flag) r m u) r ->
        TypedUsageOk sig g (ECaseMatch (EMatch flag) r m u) r bound ->
        TypedNeedStep sig g (ECaseMatch (EMatch flag) r m u) (matchTarget flag m u) r bound
    TNSCaseSolo ::
        LiveNeedStep sig g (ECaseSolo (ESolo field) arm) (EApp arm field) r bound ->
        TypedNeedStep sig g (ECaseSolo (ESolo field) arm) (EApp arm field) r bound
    -- 6. Retained constructor case
    TNSCaseR ::
        Is sig ->
        Is g ->
        Is q ->
        Is idx ->
        Is d ->
        Is i ->
        Is ts ->
        Is ord ->
        Is xs ->
        Is kos ->
        Is es ->
        Is co ->
        Is r ->
        Is alts ->
        HasType sig g (ECaseR q idx (ECon d i ts ord xs kos es) co r alts) r ->
        MultAppTree sig g (ECaseR q idx (ECon d i ts ord xs kos es) co r alts) r bound ->
        Lookup alts i arm ->
        TypedNeedStep sig g (ECaseR q idx (ECon d i ts ord xs kos es) co r alts) (ECoApp (applyOrd ord arm xs kos es) co) r bound
    -- 7. Machine integer addition values
    TNSIntAddValues ::
        Is g ->
        Is w ->
        Is a ->
        Is b ->
        TypedNeedStep sig g (EIntAdd w (ELit (LInt a)) (ELit (LInt b))) (ELit (LInt (addMachineInt w a b))) (TPrim PInt) (addCtx (scaleCtx MMany (zeroCtx g)) (scaleCtx MMany (zeroCtx g)))
    -- 8. Literal case (arbitrary MultLitArms)
    TNSCaseLit ::
        LiveNeedStep sig g (ECaseLit (ELit l) r ks arms def) (substE Zero (termRepl (ELit l)) (branchAt (findLit l ks) arms def)) r bound ->
        TypedNeedStep sig g (ECaseLit (ELit l) r ks arms def) (substE Zero (termRepl (ELit l)) (branchAt (findLit l ks) arms def)) r bound
    -- 9. Strict constructor field step
    TNSConField ::
        Is slots ->
        LookupAlg sig d ks cs ->
        Lookup cs i (MkCon slots) ->
        KArgs sig g ts ks [] ->
        NeedSlotStep sig g slots xs kos es fs (tyArgs (revTys ts)) bound ->
        TypedNeedStep sig g (ECon d i ts (slotOrder slots) xs kos es) (ECon d i ts (slotOrder slots) xs kos fs) (tConApp d ts) bound
    -- 10-18. All 9 evaluation-context congruences (live + spent cells)
    TNSAppL ::
        Is p ->
        MultOfTy (lenCtx g) mp p ->
        HasType sig g arg dom ->
        TypedUsageOk sig g arg dom da ->
        TypedNeedStep sig g f f' (TArr tm mf mp h1 h2 dom res) df ->
        TypedNeedStep sig g (EApp f arg) (EApp f' arg) res (addCtx df (scaleCtx p da))
    TNSAppRL ::
        Is p ->
        MultOfTy (lenCtx g) mp p ->
        HasType sig g arg dom ->
        TypedUsageOk sig g arg dom da ->
        TypedNeedStep sig g f f' (TPi tm vis mp dom res) df ->
        TypedNeedStep sig g (EApp f arg) (EApp f' arg) (instTm res arg) (addCtx df (scaleCtx p da))
    TNSUnboxCong ::
        HasKind sig g t k ->
        TypedNeedStep sig g f f' (TAll tm mf k b) df ->
        TypedNeedStep sig g (ETApp f t) (ETApp f' t) (instTy b t) df
    TNSCoAppCong ::
        CoHas sig g co l r ->
        TypedNeedStep sig g f f' (TCoArr k1 k2 l r b) df ->
        TypedNeedStep sig g (ECoApp f co) (ECoApp f' co) (instCo b co) df
    TNSCoAppRCong ::
        RCoHas sig g co l r ->
        TypedNeedStep sig g f f' (TCoArrR l r b) df ->
        TypedNeedStep sig g (ECoAppR f co) (ECoAppR f' co) (instRCo b co) df
    TNSSizeOrdAppCong ::
        SizeOrdHas sig g ev p ->
        TypedNeedStep sig g f f' (TSizeArr p r) df ->
        TypedNeedStep sig g (ESizeOrdApp f ev) (ESizeOrdApp f' ev) r df
    TNSCaseScrut ::
        Is m ->
        HasKind sig g q (KVal TMultiplicity) ->
        MultOfTy (lenCtx g) q m ->
        LookupAlg sig d ks cs ->
        KArgs sig g ts ks [] ->
        RuntimeType sig g hrT r ->
        AltsOk sig g q alts cs ts hrT r ->
        TypedAltsUsageOk sig g q alts cs ts hrU r da ->
        TypedNeedStep sig g scrut scrut' (tConApp d ts) ds ->
        TypedNeedStep sig g (ECase q scrut r alts) (ECase q scrut' r alts) r (addCtx (scaleCtx m ds) da)
    TNSCaseMatchScrut ::
        Is q ->
        RuntimeType sig g hr r ->
        HasType sig g y r ->
        HasType sig g n r ->
        TypedUsageOk sig g y r dy ->
        TypedUsageOk sig g n r dn ->
        TypedNeedStep sig g scrut scrut' TMatchability ds ->
        TypedNeedStep sig g (ECaseMatch scrut r y n) (ECaseMatch scrut' r y n) r (addCtx (scaleCtx q ds) (supCtx dy dn))
    TNSCaseSoloScrut ::
        Is pm ->
        SoloArmMult q ->
        MultOfTy (lenCtx g) q pm ->
        HasType sig g arm (TArr ModeP (TTm (EMatch Unmatchable)) q TypeHeadLifted hrT a r) ->
        RuntimeType sig g hrT r ->
        TypedUsageOk sig g arm (TArr ModeP (TTm (EMatch Unmatchable)) q TypeHeadLifted hrU a r) da ->
        TypedNeedStep sig g prod prod' (TSolo a) dp ->
        TypedNeedStep sig g (ECaseSolo prod arm) (ECaseSolo prod' arm) r (addCtx da (scaleCtx pm dp))
    TNSCaseRScrut ::
        Is m ->
        HasKind sig g q (KVal TMultiplicity) ->
        MultOfTy (lenCtx g) q m ->
        LookupAlg sig d ks cs ->
        KArgs sig g ts ks [] ->
        HasKind sig g idx (KVal (tConApp d ts)) ->
        CoHas sig g co idx (reflect scrut) ->
        CoHas sig g link (reflect scrut) (reflect scrut') ->
        HasKind sig g r KType ->
        AltsROk sig g q alts cs ts idx d Zero r ->
        TypedAltsRUsageOk sig g q alts cs ts idx d Zero r da ->
        TypedNeedStep sig g scrut scrut' (tConApp d ts) ds ->
        TypedNeedStep sig g (ECaseR q idx scrut co r alts) (ECaseR q idx scrut' (CoTrans co link) r alts) r (addCtx (scaleCtx m ds) da)
    TNSIntAddLeft ::
        HasType sig g b (TPrim PInt) ->
        TypedUsageOk sig g b (TPrim PInt) db ->
        TypedNeedStep sig g a a' (TPrim PInt) da ->
        TypedNeedStep sig g (EIntAdd w a b) (EIntAdd w a' b) (TPrim PInt) (addCtx (scaleCtx MMany da) (scaleCtx MMany db))
    TNSIntAddRight ::
        Is g ->
        TypedNeedStep sig g b b' (TPrim PInt) db ->
        TypedNeedStep sig g (EIntAdd w (ELit (LInt n)) b) (EIntAdd w (ELit (LInt n)) b') (TPrim PInt) (addCtx (scaleCtx MMany (zeroCtx g)) (scaleCtx MMany db))
    TNSCaseLitScrut ::
        Is q ->
        RuntimeType sig g hr r ->
        validKeys p ks :~: True ->
        LitBranches sig (ETerm (TPrim p) : g) ks arms (shiftTy Zero r) ->
        HasType sig (ETerm (TPrim p) : g) def (shiftTy Zero r) ->
        TypedLitAltsUsageOk sig g p q ks arms def r da ->
        TypedNeedStep sig g scrut scrut' (TPrim p) ds ->
        TypedNeedStep sig g (ECaseLit scrut r ks arms def) (ECaseLit scrut' r ks arms def) r (addCtx (scaleCtx q ds) da)
    TNSLetBodyLive ::
        Is pm ->
        HasKind sig g mp (KVal TMultiplicity) ->
        HasKind sig g dom KType ->
        HasType sig g rhs dom ->
        FreshTy Zero r ->
        MultOfTy (lenCtx g) mp pm ->
        TypedUsageOk sig g rhs dom dr ->
        SubUsage u (UMult pm) ->
        LetIndexOk mp body' ->
        TypedNeedStep sig (ETerm dom : g) body body' r (u : db) ->
        TypedNeedStep sig g (ELet mp dom rhs body) (ELet mp dom rhs body') (lowerTy r) (addCtx db (scaleCtx pm dr))
    TNSLetBodySpent ::
        HasKind sig g dom KType ->
        HasType sig g rhs dom ->
        RValue (eraseTerm rhs) ->
        FreshTy Zero r ->
        LetIndexOk TMultOne body' ->
        TypedNeedStep sig (ETerm dom : g) body body' r (UZero : db) ->
        TypedNeedStep sig g (ELet TMultOne dom rhs body) (ELet TMultOne dom rhs body') (lowerTy r) db
    -- 19. Deep binder-crossing NDeref (One -> spent, Many -> live; live and NeedEvalUse bodies)
    TNSDerefOne ::
        NeedBodyStep sig g (ELet TMultOne dom value body) (ELet TMultOne dom value (replaceDeepFocusHead q body (shiftE Zero value))) target bound ->
        TypedNeedStep sig g (ELet TMultOne dom value body) (ELet TMultOne dom value (replaceDeepFocusHead q body (shiftE Zero value))) target bound
    TNSDerefMany ::
        LiveNeedStep sig g (ELet TMultMany dom value body) (ELet TMultMany dom value (replaceDeepFocusHead q body (shiftE Zero value))) target bound ->
        TypedNeedStep sig g (ELet TMultMany dom value body) (ELet TMultMany dom value (replaceDeepFocusHead q body (shiftE Zero value))) target bound
    TNSDerefOneEval ::
        Is q ->
        NeedEvalStep sig g (ELet TMultOne dom value body) (ELet TMultOne dom value (replaceDeepFocusHead q body (shiftE Zero value))) target bound ->
        TypedNeedStep sig g (ELet TMultOne dom value body) (ELet TMultOne dom value (replaceDeepFocusHead q body (shiftE Zero value))) target bound
    TNSDerefManyEval ::
        Is q ->
        NeedEvalStep sig g (ELet TMultMany dom value body) (ELet TMultMany dom value (replaceDeepFocusHead q body (shiftE Zero value))) target bound ->
        TypedNeedStep sig g (ELet TMultMany dom value body) (ELet TMultMany dom value (replaceDeepFocusHead q body (shiftE Zero value))) target bound
    -- 20. NForce across all 15 LetBodySpine contexts
    TNSForce ::
        Is sig ->
        Is g ->
        Is mp ->
        Is dom ->
        Is rhs ->
        Is rhs' ->
        Is body ->
        Is q ->
        LetBodySpine Zero body q ->
        NeedCtxReady q ->
        HasType sig g (ELet mp dom rhs body) a ->
        TypedUsageOk sig g (ELet mp dom rhs body) a bound ->
        (forall d. TypedUsageOk sig g rhs dom d -> LiveNeedStep sig g rhs rhs' dom d) ->
        TypedNeedStep sig g (ELet mp dom rhs body) (ELet mp dom rhs' body) a bound
    TNSForceEval ::
        NeedEvalStep sig g (ELet mp dom rhs body) (ELet mp dom rhs' body) a bound ->
        TypedNeedStep sig g (ELet mp dom rhs body) (ELet mp dom rhs' body) a bound
    -- 21-30. All 10 administrative NLift* rules (live MultAppTree and spent One cells)
    TNSLift ::
        LiveNeedStep sig g e e' a bound ->
        TypedNeedStep sig g e e' a bound
    TNSLiftSpent ::
        NeedEvalStep sig g e e' a bound ->
        TypedNeedStep sig g e e' a bound

-- | Reduce a 'TypedNeedStep' to a 'NeedEvalStep'.
evalTypedNeedStep :: TypedNeedStep sig g e e' a bound -> NeedEvalStep sig g e e' a bound
evalTypedNeedStep (TNSBeta kdom ty u idx) =
    case preserveNeedBeta kdom ty u idx of
        (ty', u', edge) -> case sameLenR (typedUsageLen u') of
            Is bound -> NeedEvalStep ty' (NEULive u') (subCtxRefl bound) edge
evalTypedNeedStep (TNSBetaR (Is pm) (Is b) (Is arg) kmp kdom bodyTy argTy grade bodyUse su argUse fresh idx) =
    liveToEvalStep (preserveNeedRetainedBeta pm b arg kmp kdom bodyTy argTy grade bodyUse su argUse fresh idx)
evalTypedNeedStep (TNSFix (Is a) ty u) = liveToEvalStep (preserveNeedFix a ty u)
evalTypedNeedStep (TNSUnboxMult step) = liveToEvalStep step
evalTypedNeedStep (TNSUnboxTree step) = liveToEvalStep step
evalTypedNeedStep (TNSCoBeta step) = liveToEvalStep step
evalTypedNeedStep (TNSCoBetaR step) = liveToEvalStep step
evalTypedNeedStep (TNSSizeOrdBeta step) = liveToEvalStep step
evalTypedNeedStep (TNSCase (Is sig) (Is g) (Is q) (Is d) (Is i) (Is ts) (Is ord) (Is xs) (Is kos) (Is es) (Is r) (Is alts) ty tree ready arm) =
    liveToEvalStep (preserveNeedCase sig g q d i ts ord xs kos es r alts ty tree ready arm)
evalTypedNeedStep (TNSCaseMatch (Is sig) (Is g) (Is Matchable) (Is m) (Is u) ty use) =
    liveToEvalStep (preserveNeedCaseMatch sig g Matchable m u ty use)
evalTypedNeedStep (TNSCaseMatch (Is sig) (Is g) (Is Unmatchable) (Is m) (Is u) ty use) =
    liveToEvalStep (preserveNeedCaseMatch sig g Unmatchable m u ty use)
evalTypedNeedStep (TNSCaseSolo step) = liveToEvalStep step
evalTypedNeedStep (TNSCaseR (Is sig) (Is g) (Is q) (Is idx) (Is d) (Is i) (Is ts) (Is ord) (Is xs) (Is kos) (Is es) (Is co) (Is r) (Is alts) ty tree arm) =
    liveToEvalStep (preserveNeedCaseR sig g q idx d i ts ord xs kos es co r alts ty tree arm)
evalTypedNeedStep (TNSIntAddValues (Is g) (Is w) (Is a) (Is b)) = liveToEvalStep (preserveNeedIntAddValues g w a b)
evalTypedNeedStep (TNSCaseLit step) = liveToEvalStep step
evalTypedNeedStep (TNSConField (Is slots) decl ctor args step) = liveToEvalStep (preserveNeedConField slots decl ctor args step)
evalTypedNeedStep (TNSAppL (Is p) grade argTy argUse inner) = preserveNeedEvalAppL p grade argTy argUse (evalTypedNeedStep inner)
evalTypedNeedStep (TNSAppRL (Is p) grade argTy argUse inner) = preserveNeedEvalAppRL p grade argTy argUse (evalTypedNeedStep inner)
evalTypedNeedStep (TNSUnboxCong kt inner) = preserveNeedEvalTApp kt (evalTypedNeedStep inner)
evalTypedNeedStep (TNSCoAppCong co inner) = preserveNeedEvalCoApp co (evalTypedNeedStep inner)
evalTypedNeedStep (TNSCoAppRCong co inner) = preserveNeedEvalCoAppR co (evalTypedNeedStep inner)
evalTypedNeedStep (TNSSizeOrdAppCong ev inner) = preserveNeedEvalSizeOrdApp ev (evalTypedNeedStep inner)
evalTypedNeedStep (TNSCaseScrut (Is m) kq grade decl args kr arms armUse inner) =
    preserveNeedEvalCase m kq grade decl args kr arms armUse (evalTypedNeedStep inner)
evalTypedNeedStep (TNSCaseMatchScrut (Is q) kr yTy nTy yUse nUse inner) =
    preserveNeedEvalCaseMatch q kr yTy nTy yUse nUse (evalTypedNeedStep inner)
evalTypedNeedStep (TNSCaseSoloScrut (Is pm) mult grade armTy kr armUse inner) =
    preserveNeedEvalCaseSolo pm mult grade armTy kr armUse (evalTypedNeedStep inner)
evalTypedNeedStep (TNSCaseRScrut (Is m) kq grade decl args ki old link kr arms armUse inner) =
    preserveNeedEvalCaseR m kq grade decl args ki old link kr arms armUse (evalTypedNeedStep inner)
evalTypedNeedStep (TNSIntAddLeft bTy bUse inner) = preserveNeedEvalIntAddLeft bTy bUse (evalTypedNeedStep inner)
evalTypedNeedStep (TNSIntAddRight (Is g) inner) = preserveNeedEvalIntAddRight g (evalTypedNeedStep inner)
evalTypedNeedStep (TNSCaseLitScrut (Is q) kr valid branches defTy armUse inner) =
    preserveNeedEvalCaseLit q kr valid branches defTy armUse (evalTypedNeedStep inner)
evalTypedNeedStep (TNSLetBodyLive (Is pm) kmp kdom rhsTy fresh grade rhsUse headBound idx' inner) =
    preserveNeedEvalLetBodyLive pm kmp kdom rhsTy fresh grade rhsUse headBound idx' (evalTypedNeedStep inner)
evalTypedNeedStep (TNSLetBodySpent kdom rhsTy evaluated fresh idx' inner) =
    preserveNeedEvalLetBodySpent kdom rhsTy evaluated fresh idx' (evalTypedNeedStep inner)
evalTypedNeedStep (TNSDerefOne step) = bodyToEvalStep step
evalTypedNeedStep (TNSDerefMany step) = liveToEvalStep step
evalTypedNeedStep (TNSDerefOneEval _ step) = step
evalTypedNeedStep (TNSDerefManyEval _ step) = step
evalTypedNeedStep (TNSForce (Is sig) (Is g) (Is mp) (Is dom) (Is rhs) (Is rhs') (Is body) (Is q) spine ready ty u rhsStep) =
    liveToEvalStep (preserveNeedBodyForce sig g mp dom rhs rhs' body q spine ready ty u rhsStep)
evalTypedNeedStep (TNSForceEval step) = step
evalTypedNeedStep (TNSLift step) = liveToEvalStep step
evalTypedNeedStep (TNSLiftSpent step) = step

{- | Unified single-step call-by-need operational preservation over the
'MultAppTree' fragment.
-}
typedNeedPreserve ::
    TypedNeedStep sig g e e' a bound ->
    Tuple2 (NeedEvalState sig g e' a bound) (NeedStep (eraseTerm e) (eraseTerm e'))
typedNeedPreserve step = case evalTypedNeedStep step of
    NeedEvalStep ty use sub edge -> (NeedEvalState ty use sub, edge)

-- | Multi-step typed call-by-need trace with monotonically non-increasing usage budget.
type TypedNeedTrace :: Sig -> List Entry -> Expr -> Expr -> Ty -> UsageCtx -> Type
data TypedNeedTrace sig g e e' a bound where
    TNTNil :: NeedEvalState sig g e a bound -> TypedNeedTrace sig g e e a bound
    TNTCons ::
        TypedNeedStep sig g e mid a bound ->
        TypedNeedTrace sig g mid e' a midBound ->
        SubCtx midBound bound ->
        TypedNeedTrace sig g e e' a bound

{- | Unified multi-step call-by-need operational preservation over the
'MultAppTree' fragment, closing over 'NeedStepsTo' while keeping the final
usage within the original budget @bound@.
-}
typedNeedPreserveStar ::
    TypedNeedTrace sig g e e' a bound ->
    Tuple2 (NeedEvalState sig g e' a bound) (NeedStepsTo (eraseTerm e) (eraseTerm e'))
typedNeedPreserveStar (TNTNil st) = (st, StarRefl)
typedNeedPreserveStar (TNTCons step rest budgetSub) =
    case (typedNeedPreserve step, typedNeedPreserveStar rest) of
        ((_, edge), (NeedEvalState ty use finalSub, edges)) ->
            (NeedEvalState ty use (subCtxTrans finalSub budgetSub), StarStep edge edges)

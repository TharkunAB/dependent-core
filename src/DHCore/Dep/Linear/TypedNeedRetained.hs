{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Retained binder demotion, retained call-by-need beta, and direct
constructor case wrappers for Slice 9f.

See Note [Retained beta and context demotion].
-}
module DHCore.Dep.Linear.TypedNeedRetained (
    -- * Context demotion from ERet to ETerm
    DemoteRet (..),
    DemoteLookup (..),
    demoteRel,
    lookupDemote,
    demoteLen,
    demoteZeroCtx,
    demoteSingleCtx,
    demoteTarget,
    demoteSameLen,
    demoteWfKind,
    demoteKind,
    demoteCo,
    demoteRCo,
    demoteSubMult,
    demoteSizeOrd,
    demoteSizeSub,
    demoteTy,
    demoteUsage,
    demoteMultAppTree,

    -- * Retained call-by-need beta
    preserveNeedRetainedBeta,
    preserveNeedRetainedBetaPacked,
    preserveNeedRetainedBetaTree,
    preserveNeedBetaTree,
    preserveNeedFixTree,

    -- * Direct constructor and matchability case wrappers
    preserveNeedCase,
    preserveNeedCaseR,
    preserveNeedCaseMatch,
) where

import DHCore.Dep.Context (kindOfD, tConSpineConApp, typeOfD)
import DHCore.Dep.Ends (applyOrd (..))
import DHCore.Dep.EraseThm.CallByNeed (NeedStep (NBeta))
import DHCore.Dep.Fresh (FreshDecision (ProvenFresh), FreshTy, LetIndexOk (LetIndexMany), freshDecisionTy)
import DHCore.Dep.Lemmas (substShiftTy)
import DHCore.Dep.Linear.Mult (Mult (MMany), SubMult (SMMany), SubUsage (SUBot, SUMult, SUZeroMany), Usage (UBot, UMult, UZero))
import DHCore.Dep.Linear.Mult qualified as LM
import DHCore.Dep.Linear.Preserve (sameLenR)
import DHCore.Dep.Linear.TypedNeed (
    ErasedBetaForm (ErasedBetaBase),
    LiveNeedStep (LiveNeedStep),
    MultAppTree (..),
    MultLitArms (..),
    MultOrdArms (..),
    MultRetainedArms (..),
    MultSlots (..),
    liftAppLowerShift,
    multOrdArmsUsage,
    multRetainedArmsUsage,
    multSlotsUsage,
    multTreeUsage,
    preserveNeedCaseMatchM,
    preserveNeedCaseMatchU,
    preserveNeedCaseRFields,
    preserveNeedCaseRGadt,
    preserveNeedCaseSlotsH,
    preserveNeedFix,
 )
import DHCore.Dep.Linear.TypedUsage (
    MultOfTy (MOMany, MOMul, MOOne, MOVar),
    TypedAltsRUsageOk (..),
    TypedAltsUsageOk (..),
    TypedLitAltsUsageOk (..),
    TypedSlotsUsageOk (..),
    TypedUsageOk (..),
    letIndexToTermVarOk,
    typedUsageLen,
 )
import DHCore.Dep.Linear.Usage (
    SameLen (SameLenCons),
    addCtx (..),
    scaleCtx (..),
    singleCtx (..),
    subCtxRefl,
    zeroCtx (..),
 )
import DHCore.Dep.Meta (fieldsOfAllTagTm)
import DHCore.Dep.Retained (RetFunView (KeptRetained, RequiredUnused), lowerFresh, retFunView)
import DHCore.Dep.Sig (NonVanillaRetSlots, lookupUnique)
import DHCore.Dep.StrictFields (FieldStep (..), FieldsReady)
import DHCore.Dep.Syntax (
    Co,
    Expr (..),
    KTyClass (KClassSort),
    KType,
    KVal,
    Kind (KTy),
    MatchFlag (Matchable, Unmatchable),
    RArg,
    RetVis,
    SlotTag,
    TermMode,
    Ty (TApp, TCon, TMultMany, TMultiplicity),
    appendTys (..),
    applyTyArgs (..),
    instTm (..),
    lowerTy (..),
    shiftTy (..),
    tConApp (..),
    tConSpineAcc (..),
    termRepl (..),
 )
import DHCore.Dep.Typing
import DHCore.Dep.Weaken (algConsVal)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2)

{- Note [Retained beta and context demotion]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A retained lambda @ELamR mode vis mp dom body@ types its body in the context
@ERet dom : g@, whereas a call-by-need let binding @ELet mp dom arg body@
types its body in @ETerm dom : g@.

Every kernel judgment treats @ERet dom@ and @ETerm dom@ symmetrically:
'KVarR' matches 'KVarO', 'TyVarR' matches 'TyVar', 'TUOVarR' matches 'TUOVar',
and 'relEntry' fixes both @ERet@ and @ETerm@. The relation 'DemoteRet g g''
replaces one @ERet dom@ entry by @ETerm dom@ while keeping context length,
'zeroCtx', and 'singleCtx' unchanged. Structural transport across all kernel
judgments yields 'demoteTy', 'demoteUsage', and 'demoteMultAppTree'.

Call-by-need retained beta ('preserveNeedRetainedBeta') then allocates
@ELet mp dom arg body@ for all four retained visibilities whenever the body
result type @b@ satisfies @FreshTy Zero b@ and @LetIndexOk mp body@. For a
visible non-dependent binder ('Required'), 'retFunView' extracts @FreshTy Zero b@
directly from the collapsed 'TArr' endpoint ('preserveNeedRetainedBetaReq').
A genuinely dependent codomain @b@ that mentions index zero cannot be given a
typed 'ELet' under the current non-dependent 'TyLet' judgment in
"DHCore.Dep.Typing".
-}

-- ---------------------------------------------------------------------------
-- 1. Context demotion from ERet to ETerm across kernel judgments
-- ---------------------------------------------------------------------------

-- | Relation that replaces one 'ERet' binder entry by 'ETerm' at the same position.
type DemoteRet :: List Entry -> List Entry -> Type
data DemoteRet g g' where
    DRHere :: DemoteRet (ERet a : g) (ETerm a : g)
    DRSame :: DemoteRet g g' -> DemoteRet (en : g) (en : g')

-- | Result of transporting a 'LookupEntry' across 'DemoteRet'.
type DemoteLookup :: List Entry -> Nat -> Entry -> Type
data DemoteLookup g' x en where
    DLSame :: LookupEntry g' x en -> DemoteLookup g' x en
    DLTerm :: LookupEntry g' x (ETerm a) -> DemoteLookup g' x (ERet a)

-- | 'DemoteRet' commutes with 'relCtx'.
demoteRel :: DemoteRet g g' -> DemoteRet (relCtx g) (relCtx g')
demoteRel DRHere = DRHere
demoteRel (DRSame r) = DRSame (demoteRel r)

-- | Transport a context lookup across 'DemoteRet'.
lookupDemote :: DemoteRet g g' -> LookupEntry g x en -> DemoteLookup g' x en
lookupDemote DRHere EHere = DLTerm EHere
lookupDemote DRHere (EThere l) = DLSame (EThere l)
lookupDemote (DRSame _) EHere = DLSame EHere
lookupDemote (DRSame r) (EThere l) = case lookupDemote r l of
    DLSame l' -> DLSame (EThere l')
    DLTerm l' -> DLTerm (EThere l')

-- | 'DemoteRet' preserves context length.
demoteLen :: DemoteRet g g' -> lenCtx g :~: lenCtx g'
demoteLen DRHere = Refl
demoteLen (DRSame r) = case demoteLen r of Refl -> Refl

-- | 'DemoteRet' preserves 'zeroCtx'.
demoteZeroCtx :: DemoteRet g g' -> zeroCtx g :~: zeroCtx g'
demoteZeroCtx DRHere = Refl
demoteZeroCtx (DRSame r) = case demoteZeroCtx r of Refl -> Refl

-- | 'DemoteRet' preserves 'singleCtx'.
demoteSingleCtx :: foreach (x :: Nat) -> DemoteRet g g' -> singleCtx g x :~: singleCtx g' x
demoteSingleCtx Zero DRHere = Refl
demoteSingleCtx (Succ _) DRHere = Refl
demoteSingleCtx Zero (DRSame r) = case demoteZeroCtx r of Refl -> Refl
demoteSingleCtx (Succ x) (DRSame r) = case demoteSingleCtx x r of Refl -> Refl

-- | Recover the demoted context as an 'Is' witness.
demoteTarget :: foreach (g :: List Entry) -> DemoteRet g g' -> Is g'
demoteTarget (ERet a : g) DRHere = Is (ETerm a : g)
demoteTarget (en : g) (DRSame r) = case demoteTarget g r of
    Is g' -> Is (en : g')

-- | 'DemoteRet' preserves 'SameLen'.
demoteSameLen :: DemoteRet g g' -> SameLen g d -> SameLen g' d
demoteSameLen DRHere (SameLenCons (ERet a) u rest) = SameLenCons (ETerm a) u rest
demoteSameLen (DRSame r) (SameLenCons e u rest) = SameLenCons e u (demoteSameLen r rest)

-- | Transport kind well-formedness across 'DemoteRet'.
demoteWfKind :: DemoteRet g g' -> WfKind sig g k -> WfKind sig g' k
demoteWfKind r (WfKTypeHead kr) = WfKTypeHead (demoteKind r kr)
demoteWfKind r (WfKTy kr ka) = WfKTy (demoteKind r kr) (demoteKind r ka)
demoteWfKind r (WfKFun km wk1 wk2 trk) = WfKFun (demoteKind r km) (demoteWfKind r wk1) (demoteWfKind (DRSame r) wk2) trk
demoteWfKind r (WfKCoFun k1 k2 wk2 trk) = WfKCoFun (demoteKind r k1) (demoteKind r k2) (demoteWfKind (DRSame r) wk2) trk

-- | Transport value-head witnesses across 'DemoteRet'.
demoteWfKindValHead :: DemoteRet g g' -> WfKindValHead sig g k -> WfKindValHead sig g' k
demoteWfKindValHead _ WKHeadSort = WKHeadSort
demoteWfKindValHead r (WKHeadVal rt) = WKHeadVal (demoteRuntime r rt)
demoteWfKindValHead _ WKHeadFun = WKHeadFun
demoteWfKindValHead _ WKHeadCoFun = WKHeadCoFun

-- | Transport result-kind well-formedness across 'DemoteRet'.
demoteWfResultKind :: DemoteRet g g' -> WfResultKind sig g k -> WfResultKind sig g' k
demoteWfResultKind r (WRKBind wk) = WRKBind (demoteWfKind r wk)
demoteWfResultKind _ WRKSort = WRKSort

-- | Transport representation-list kinding across 'DemoteRet'.
demoteKRepTys :: DemoteRet g g' -> KRepTys sig g rs -> KRepTys sig g' rs
demoteKRepTys _ KRepTysNil = KRepTysNil
demoteKRepTys r (KRepTysCons kr rest) = KRepTysCons (demoteKind r kr) (demoteKRepTys r rest)

-- | Transport unboxed tuple or sum element kinding across 'DemoteRet'.
demoteKUTupleTys :: DemoteRet g g' -> KUTupleTys sig g rs ts -> KUTupleTys sig g' rs ts
demoteKUTupleTys _ KUTupleTysNil = KUTupleTysNil
demoteKUTupleTys r (KUTupleTysCons kr kt rest) = KUTupleTysCons (demoteKind r kr) (demoteKind r kt) (demoteKUTupleTys r rest)

-- | Transport kinding across 'DemoteRet'.
demoteKind :: DemoteRet g g' -> HasKind sig g t k -> HasKind sig g' t k
demoteKind r (KTypeHead kr) = KTypeHead (demoteKind r kr)
demoteKind _ KLevity = KLevity
demoteKind _ KLevVal = KLevVal
demoteKind _ KRuntimeRep = KRuntimeRep
demoteKind r (KRepBoxed kl) = KRepBoxed (demoteKind r kl)
demoteKind _ KRepScalar = KRepScalar
demoteKind r (KRepTuple krs) = KRepTuple (demoteKRepTys r krs)
demoteKind r (KRepSum krs) = KRepSum (demoteKRepTys r krs)
demoteKind r (KStatePrim ks) = KStatePrim (demoteKind r ks)
demoteKind r (KUTuple kts) = KUTuple (demoteKUTupleTys r kts)
demoteKind r (KUSum kts) = KUSum (demoteKUTupleTys r kts)
demoteKind _ KMatchability = KMatchability
demoteKind _ KMultiplicity = KMultiplicity
demoteKind _ KMultOne = KMultOne
demoteKind _ KMultMany = KMultMany
demoteKind r (KMultMul hp hq) = KMultMul (demoteKind r hp) (demoteKind r hq)
demoteKind _ KSize = KSize
demoteKind _ KExtSize = KExtSize
demoteKind _ KSize0 = KSize0
demoteKind r (KSizeUp ki) = KSizeUp (demoteKind r ki)
demoteKind r (KSizeMax ki kj) = KSizeMax (demoteKind r ki) (demoteKind r kj)
demoteKind r (KSizeFin ki) = KSizeFin (demoteKind r ki)
demoteKind _ KSizeInfty = KSizeInfty
demoteKind r (KSizeLt ki kj) = KSizeLt (demoteKind r ki) (demoteKind r kj)
demoteKind r (KSizeLe ki kj) = KSizeLe (demoteKind r ki) (demoteKind r kj)
demoteKind r (KSizeSub ka kb) = KSizeSub (demoteKind r ka) (demoteKind r kb)
demoteKind r (KDelayed kmf ki kf) = KDelayed (demoteKind r kmf) (demoteKind r ki) (demoteKind r kf)
demoteKind r (KSizeArr kp kb) = KSizeArr (demoteKind r kp) (demoteKind r kb)
demoteKind r (KVarT l wh) = case lookupDemote r l of
    DLSame l' -> KVarT l' (demoteWfKindValHead (demoteRel r) wh)
demoteKind r (KVarTR l rt) = case lookupDemote r l of
    DLSame l' -> KVarTR l' (demoteRuntime (demoteRel r) rt)
demoteKind r (KVarR l rt) = case lookupDemote r l of
    DLSame l' -> KVarR l' (demoteRuntime (demoteRel r) rt)
    DLTerm l' -> KVarO l' (demoteRuntime (demoteRel r) rt)
demoteKind r (KVarO l rt) = case lookupDemote r l of
    DLSame l' -> KVarO l' (demoteRuntime (demoteRel r) rt)
demoteKind _ KPrim = KPrim
demoteKind r (KSolo ka) = KSolo (demoteKind r ka)
demoteKind r (KArr km kpi kr1 kr2 ka kb) = KArr (demoteKind r km) (demoteKind r kpi) (demoteKind r kr1) (demoteKind r kr2) (demoteKind r ka) (demoteKind r kb)
demoteKind r (KAll km wk kb) = KAll (demoteKind r km) (demoteWfKind r wk) (demoteKind (DRSame r) kb)
demoteKind r (KExists wk kb) = KExists (demoteWfKind r wk) (demoteKind (DRSame r) kb)
demoteKind r (KPi canonical kpi ka kb) = KPi canonical (demoteKind r kpi) (demoteKind r ka) (demoteKind (DRSame r) kb)
demoteKind r (KCoArr wrk1 wrk2 k1 k2 kb) = KCoArr (demoteWfResultKind r wrk1) (demoteWfResultKind r wrk2) (demoteKind r k1) (demoteKind r k2) (demoteKind (DRSame r) kb)
demoteKind r (KCoArrR k1 k2 kb) = KCoArrR (demoteKind r k1) (demoteKind r k2) (demoteKind (DRSame r) kb)
demoteKind r (KHidden trk dp) = KHidden trk (demoteTy (demoteRel r) dp)
demoteKind r (KFamily l ka) = KFamily l (demoteKArgs r ka)
demoteKind r (KIdxFamily l ka kr) = KIdxFamily l (demoteKArgs r ka) (demoteKind r kr)
demoteKind _ (KCon ld) = KCon ld
demoteKind r (KApp hf ha trk) = KApp (demoteKind r hf) (demoteKind r ha) trk
demoteKind r (KCApp hf dco trk) = KCApp (demoteKind r hf) (demoteCo (demoteRel r) dco) trk
demoteKind r (KCast shk ht hkco) = KCast shk (demoteKind r ht) (demoteKCo r hkco)
demoteKind r (KPro ld kts lc fo kfs) = KPro ld (demoteKArgs r kts) lc fo (demoteKFields r kfs)
demoteKind r (KTm de rt eq) = KTm (demoteTy (demoteRel r) de) (demoteRuntime (demoteRel r) rt) eq

-- | Transport datatype argument kinding across 'DemoteRet'.
demoteKArgs :: DemoteRet g g' -> KArgs sig g ts ks env -> KArgs sig g' ts ks env
demoteKArgs _ KArgsNil = KArgsNil
demoteKArgs r (KArgsCons k ks) = KArgsCons (demoteKind r k) (demoteKArgs r ks)

-- | Transport promoted constructor field kinding across 'DemoteRet'.
demoteKFields :: DemoteRet g g' -> KFields sig g ts fs env -> KFields sig g' ts fs env
demoteKFields _ KFieldsNil = KFieldsNil
demoteKFields r (KFieldsCons kf k ks) = KFieldsCons (demoteKind (demoteRel r) kf) (demoteKind r k) (demoteKFields r ks)

-- | Transport nominal head matchability across 'DemoteRet'.
demoteMatchHeads :: DemoteRet g g' -> MatchHeads sig g f1 f2 -> MatchHeads sig g' f1 f2
demoteMatchHeads _ (MHsRigid h1 h2) = MHsRigid h1 h2
demoteMatchHeads r (MHsSameKind hk1 hk2) = MHsSameKind (demoteKind r hk1) (demoteKind r hk2)

-- | Transport kind coercions across 'DemoteRet'.
demoteKCo :: DemoteRet g g' -> KCoHas sig g kco k1 k2 -> KCoHas sig g' kco k1 k2
demoteKCo r (KCRefl w) = KCRefl (demoteWfKind r w)
demoteKCo r (KCSym d) = KCSym (demoteKCo r d)
demoteKCo r (KCTrans d1 d2) = KCTrans (demoteKCo r d1) (demoteKCo r d2)
demoteKCo r (KCTy w1 w2 d) = KCTy (demoteWfKind r w1) (demoteWfKind r w2) (demoteCo r d)
demoteKCo r (KCTySort w1 w2 d) = KCTySort (demoteWfKind r w1) (demoteWfKind r w2) (demoteCo r d)
demoteKCo r (KCFun skt dm km1 km2 dk1 wk1 wk2 wkb1 wkb2 t1 t2 dk2) =
    KCFun
        skt
        (demoteCo r dm)
        (demoteKind r km1)
        (demoteKind r km2)
        (demoteKCo r dk1)
        (demoteWfKind r wk1)
        (demoteWfKind r wk2)
        (demoteWfKind (DRSame r) wkb1)
        (demoteWfKind (DRSame r) wkb2)
        t1
        t2
        (demoteKCo (DRSame r) dk2)
demoteKCo r (KCCoFun kt1 ks1 kt2 ks2 wkb1 wkb2 t1 t2 de1 de2 dk ad) =
    KCCoFun
        (demoteKind r kt1)
        (demoteKind r ks1)
        (demoteKind r kt2)
        (demoteKind r ks2)
        (demoteWfKind (DRSame r) wkb1)
        (demoteWfKind (DRSame r) wkb2)
        t1
        t2
        (demoteCo r de1)
        (demoteCo r de2)
        (demoteKCo (DRSame r) dk)
        ad
demoteKCo r (KCAllDom d) = KCAllDom (demoteRCo r d)
demoteKCo r (KCKind kt1 kt2 wk1 wk2 co) = KCKind (demoteKind r kt1) (demoteKind r kt2) (demoteWfKind r wk1) (demoteWfKind r wk2) (demoteCo r co)

-- | Transport nominal coercions across 'DemoteRet'.
demoteCo :: DemoteRet g g' -> CoHas sig g co t1 t2 -> CoHas sig g' co t1 t2
demoteCo r (CRefl h) = CRefl (demoteKind r h)
demoteCo r (CSym c) = CSym (demoteCo r c)
demoteCo r (CTrans c1 c2) = CTrans (demoteCo r c1) (demoteCo r c2)
demoteCo r (CVar l) = case lookupDemote r l of
    DLSame l' -> CVar l'
demoteCo r (CFamily l i ka sel) = CFamily l i (demoteKArgs r ka) sel
demoteCo r (CFamilyCong l ds ka kb) = CFamilyCong l (demoteCoArgs r ds) (demoteKArgs r ka) (demoteKArgs r kb)
demoteCo r (CFamilyIdx l i ka sel) = CFamilyIdx l i (demoteKArgs r ka) sel
demoteCo r (CFamilyIdxCong l ds ka kb kra krb) = CFamilyIdxCong l (demoteCoArgs r ds) (demoteKArgs r ka) (demoteKArgs r kb) (demoteKind r kra) (demoteKind r krb)
demoteCo r (CCon cs k1 k2) = CCon (demoteCoArgs r cs) (demoteKind r k1) (demoteKind r k2)
demoteCo r (CApp d1 d2 k1 k2) = CApp (demoteCo r d1) (demoteCo r d2) (demoteKind r k1) (demoteKind r k2)
demoteCo r (CAppE d1 d2 de1 de2) = CAppE (demoteCo r d1) (demoteCo r d2) (demoteTy (demoteRel r) de1) (demoteTy (demoteRel r) de2)
demoteCo r (CCApp d0 k1 k2) = CCApp (demoteCo r d0) (demoteKind r k1) (demoteKind r k2)
demoteCo r (CAppL mh d) = CAppL (demoteMatchHeads r mh) (demoteCo r d)
demoteCo r (CAppR mh d) = CAppR (demoteMatchHeads r mh) (demoteCo r d)
demoteCo r (CPro cs k1 k2) = CPro (demoteCoArgs r cs) (demoteKind r k1) (demoteKind r k2)
demoteCo r (CStep st de dr) = CStep (demoteStep (demoteRel r) st) (demoteTy (demoteRel r) de) (demoteTy (demoteRel r) dr)
demoteCo r (CNthCon c eq1 eq2 l1 l2) = CNthCon (demoteCo r c) eq1 eq2 l1 l2
demoteCo r (CNthPro c l1 l2) = CNthPro (demoteCo r c) l1 l2
demoteCo r (CCaseR di dr ds ks dl du) =
    CCaseR (demoteCo r di) (demoteCo r dr) (demoteCo r ds) (demoteCoArgs r ks) (demoteTy (demoteRel r) dl) (demoteTy (demoteRel r) du)
demoteCo r (CCase dr ds ks dl du) =
    CCase (demoteCo r dr) (demoteCo r ds) (demoteCoArgs r ks) (demoteTy (demoteRel r) dl) (demoteTy (demoteRel r) du)
demoteCo r (CCall cs d1 d2) = CCall (demoteCoArgs r cs) (demoteTy (demoteRel r) d1) (demoteTy (demoteRel r) d2)
demoteCo r (CMultMul c1 c2 kp1 kp2 kq1 kq2) = CMultMul (demoteCo r c1) (demoteCo r c2) (demoteKind r kp1) (demoteKind r kp2) (demoteKind r kq1) (demoteKind r kq2)
demoteCo r (CSelMult v1 v2 d) = CSelMult v1 v2 (demoteCo r d)
demoteCo r (CSelMultR v1 v2 d) = CSelMultR v1 v2 (demoteRCo r d)
demoteCo r (CArr km dpi kpi1 kpi2 d1 ka1 ka2 d2 rb1 rb2) = CArr (demoteKind r km) (demoteCo r dpi) (demoteKind r kpi1) (demoteKind r kpi2) (demoteCo r d1) (demoteRuntime r ka1) (demoteRuntime r ka2) (demoteCo r d2) (demoteRuntime r rb1) (demoteRuntime r rb2)
demoteCo r (CAll km wk kb1 kb2 d) = CAll (demoteKind r km) (demoteWfKind r wk) (demoteKind (DRSame r) kb1) (demoteKind (DRSame r) kb2) (demoteCo (DRSame r) d)
demoteCo r (CAllD skt dm km1 km2 dk wk1 wk2 kb1 kb2 db) =
    CAllD
        skt
        (demoteCo r dm)
        (demoteKind r km1)
        (demoteKind r km2)
        (demoteKCo r dk)
        (demoteWfKind r wk1)
        (demoteWfKind r wk2)
        (demoteKind (DRSame r) kb1)
        (demoteKind (DRSame r) kb2)
        (demoteCo (DRSame r) db)
demoteCo r (CExists d h1 h2) = CExists (demoteCo r d) (demoteKind r h1) (demoteKind r h2)
demoteCo r (CPi v kpi ka k1 k2 d) = CPi v (demoteKind r kpi) (demoteKind r ka) (demoteKind (DRSame r) k1) (demoteKind (DRSame r) k2) (demoteCo (DRSame r) d)
demoteCo r (CPiD v dpi kpi1 kpi2 d1 ka1 ka2 k1 k2 d2) =
    CPiD v (demoteCo r dpi) (demoteKind r kpi1) (demoteKind r kpi2) (demoteCo r d1) (demoteKind r ka1) (demoteKind r ka2) (demoteKind (DRSame r) k1) (demoteKind (DRSame r) k2) (demoteCo (DRSame r) d2)
demoteCo r (CCoArr kt1 ks1 kt2 ks2 kb1 kb2 d1 d2 db ad) =
    CCoArr
        (demoteKind r kt1)
        (demoteKind r ks1)
        (demoteKind r kt2)
        (demoteKind r ks2)
        (demoteKind (DRSame r) kb1)
        (demoteKind (DRSame r) kb2)
        (demoteCo r d1)
        (demoteCo r d2)
        (demoteCo (DRSame r) db)
        ad
demoteCo r (CPiDom d) = CPiDom (demoteCo r d)
demoteCo r (CDom v1 v2 d) = CDom v1 v2 (demoteCo r d)
demoteCo r (CCod d) = CCod (demoteCo r d)
demoteCo r (CInst d darg kt1 kt2) = CInst (demoteCo r d) (demoteCo r darg) (demoteKind r kt1) (demoteKind r kt2)
demoteCo r (CInstR d darg kt1 kt2) = CInstR (demoteCo r d) (demoteCo r darg) (demoteKind r kt1) (demoteKind r kt2)
demoteCo r (CCoInst d d1 d2) = CCoInst (demoteCo r d) (demoteCo r d1) (demoteCo r d2)
demoteCo r (CGReflFun kt) = CGReflFun (demoteKind r kt)
demoteCo r (CGRefl kt d kc) = CGRefl (demoteKind r kt) (demoteCo r d) (demoteKind r kc)
demoteCo r (CFieldR d eqSp1 eqSp2 ld lc sl1 sl2 sa ok eq1 eq2) = CFieldR (demoteRCo r d) eqSp1 eqSp2 ld lc sl1 sl2 sa (demoteSlotsOk r ok) eq1 eq2
demoteCo r (CCoArrL d) = CCoArrL (demoteRCo r d)
demoteCo r (CCoArrR d) = CCoArrR (demoteRCo r d)
demoteCo r (CKindDom d) = CKindDom (demoteKCo r d)
demoteCo r (CKindDomSort d) = CKindDomSort (demoteKCo r d)
demoteCo r (CLam kpi da cr1 cr2 ka1 ka2 db du1 fr1 kb1 du2 fr2 kb2) =
    CLam
        (demoteKind r kpi)
        (demoteCo r da)
        cr1
        cr2
        (demoteKind r ka1)
        (demoteKind r ka2)
        (demoteCo (DRSame r) db)
        (demoteTy (DRSame (demoteRel r)) du1)
        fr1
        (demoteRuntime r kb1)
        (demoteTy (DRSame (demoteRel r)) du2)
        fr2
        (demoteRuntime r kb2)
demoteCo r (CLamR v kpi da ka1 ka2 db kr1 du1 kr2 du2) =
    CLamR
        v
        (demoteKind r kpi)
        (demoteCo r da)
        (demoteKind r ka1)
        (demoteKind r ka2)
        (demoteCo (DRSame r) db)
        (demoteKind (DRSame (demoteRel r)) kr1)
        (demoteTy (DRSame (demoteRel r)) du1)
        (demoteKind (DRSame (demoteRel r)) kr2)
        (demoteTy (DRSame (demoteRel r)) du2)
demoteCo r (CTLam skt dk wk1 wk2 db kr1 du1 kr2 du2) =
    CTLam
        skt
        (demoteKCo r dk)
        (demoteWfKind r wk1)
        (demoteWfKind r wk2)
        (demoteCo (DRSame r) db)
        (demoteKind (DRSame (demoteRel r)) kr1)
        (demoteTy (DRSame (demoteRel r)) du1)
        (demoteKind (DRSame (demoteRel r)) kr2)
        (demoteTy (DRSame (demoteRel r)) du2)
demoteCo r (CCoLam kt1 ks1 kt2 ks2 d1 d2 db ad kr1 du1 kr2 du2) =
    CCoLam
        (demoteKind r kt1)
        (demoteKind r ks1)
        (demoteKind r kt2)
        (demoteKind r ks2)
        (demoteCo r d1)
        (demoteCo r d2)
        (demoteCo (DRSame r) db)
        ad
        (demoteKind (DRSame (demoteRel r)) kr1)
        (demoteTy (DRSame (demoteRel r)) du1)
        (demoteKind (DRSame (demoteRel r)) kr2)
        (demoteTy (DRSame (demoteRel r)) du2)
demoteCo r (CFix da ka1 ka2 db du1 du2) =
    CFix
        (demoteCo r da)
        (demoteKind r ka1)
        (demoteKind r ka2)
        (demoteCo (DRSame r) db)
        (demoteTy (DRSame (demoteRel r)) du1)
        (demoteTy (DRSame (demoteRel r)) du2)
demoteCo r (CLet kpi da ka1 ka2 de dv1 dv2 db du1 fr1 li1 du2 fr2 li2) =
    CLet
        (demoteKind r kpi)
        (demoteCo r da)
        (demoteKind r ka1)
        (demoteKind r ka2)
        (demoteCo r de)
        (demoteTy (demoteRel r) dv1)
        (demoteTy (demoteRel r) dv2)
        (demoteCo (DRSame r) db)
        (demoteTy (DRSame (demoteRel r)) du1)
        fr1
        li1
        (demoteTy (DRSame (demoteRel r)) du2)
        fr2
        li2
demoteCo r (CAbsurd dr kr1 kr2 d1 ap1 d2 ap2) =
    CAbsurd (demoteCo r dr) (demoteRuntime r kr1) (demoteRuntime r kr2) (demoteCo (demoteRel r) d1) ap1 (demoteCo (demoteRel r) d2) ap2
demoteCo r (CTypeHead d kr1 kr2) = CTypeHead (demoteCo r d) (demoteKind r kr1) (demoteKind r kr2)
demoteCo r (CTypeHeadRep d) = CTypeHeadRep (demoteCo r d)
demoteCo r (CRepBoxed d kl1 kl2) = CRepBoxed (demoteCo r d) (demoteKind r kl1) (demoteKind r kl2)
demoteCo r (CRepBoxedLev d) = CRepBoxedLev (demoteCo r d)
demoteCo r (CRepTuple ds k1 k2) = CRepTuple (demoteCoArgs r ds) (demoteKRepTys r k1) (demoteKRepTys r k2)
demoteCo r (CRepTupleNth d l1 l2) = CRepTupleNth (demoteCo r d) l1 l2
demoteCo r (CRepSum ds k1 k2) = CRepSum (demoteCoArgs r ds) (demoteKRepTys r k1) (demoteKRepTys r k2)
demoteCo r (CRepSumNth d l1 l2) = CRepSumNth (demoteCo r d) l1 l2
demoteCo r (CStatePrim d ks1 ks2) = CStatePrim (demoteCo r d) (demoteKind r ks1) (demoteKind r ks2)
demoteCo r (CStatePrimDom d) = CStatePrimDom (demoteCo r d)
demoteCo r (CUTuple drs dts k1 k2) = CUTuple (demoteCoArgs r drs) (demoteCoArgs r dts) (demoteKUTupleTys r k1) (demoteKUTupleTys r k2)
demoteCo r (CUTupleRepNth d l1 l2) = CUTupleRepNth (demoteCo r d) l1 l2
demoteCo r (CUTupleElemNth d l1 l2) = CUTupleElemNth (demoteCo r d) l1 l2
demoteCo r (CUSum drs dts k1 k2) = CUSum (demoteCoArgs r drs) (demoteCoArgs r dts) (demoteKUTupleTys r k1) (demoteKUTupleTys r k2)
demoteCo r (CUSumRepNth d l1 l2) = CUSumRepNth (demoteCo r d) l1 l2
demoteCo r (CUSumElemNth d l1 l2) = CUSumElemNth (demoteCo r d) l1 l2
demoteCo r (CSizeUp d ki1 ki2) = CSizeUp (demoteCo r d) (demoteKind r ki1) (demoteKind r ki2)
demoteCo r (CSizeUpDom d) = CSizeUpDom (demoteCo r d)
demoteCo r (CSizeMax d1 d2 ki1 ki2 kj1 kj2) = CSizeMax (demoteCo r d1) (demoteCo r d2) (demoteKind r ki1) (demoteKind r ki2) (demoteKind r kj1) (demoteKind r kj2)
demoteCo r (CSizeFin d ki1 ki2) = CSizeFin (demoteCo r d) (demoteKind r ki1) (demoteKind r ki2)
demoteCo r (CSizeFinDom d) = CSizeFinDom (demoteCo r d)
demoteCo r (CSizeLt d1 d2 ki1 ki2 kj1 kj2) = CSizeLt (demoteCo r d1) (demoteCo r d2) (demoteKind r ki1) (demoteKind r ki2) (demoteKind r kj1) (demoteKind r kj2)
demoteCo r (CSizeLe d1 d2 ki1 ki2 kj1 kj2) = CSizeLe (demoteCo r d1) (demoteCo r d2) (demoteKind r ki1) (demoteKind r ki2) (demoteKind r kj1) (demoteKind r kj2)
demoteCo r (CSizeOrdLtL d) = CSizeOrdLtL (demoteCo r d)
demoteCo r (CSizeOrdLtR d) = CSizeOrdLtR (demoteCo r d)
demoteCo r (CSizeOrdLeL d) = CSizeOrdLeL (demoteCo r d)
demoteCo r (CSizeOrdLeR d) = CSizeOrdLeR (demoteCo r d)
demoteCo r (CSizeSub d1 d2 ka1 ka2 kb1 kb2) = CSizeSub (demoteCo r d1) (demoteCo r d2) (demoteKind r ka1) (demoteKind r ka2) (demoteKind r kb1) (demoteKind r kb2)
demoteCo r (CSizeSubL d) = CSizeSubL (demoteCo r d)
demoteCo r (CSizeSubR d) = CSizeSubR (demoteCo r d)
demoteCo r (CDelayed d1 d2 kmf1 kmf2 ki1 ki2 kf1 kf2) = CDelayed (demoteCo r d1) (demoteCo r d2) (demoteKind r kmf1) (demoteKind r kmf2) (demoteKind r ki1) (demoteKind r ki2) (demoteKind r kf1) (demoteKind r kf2)
demoteCo r (CDelayedSize d) = CDelayedSize (demoteRCo r d)
demoteCo r (CDelayedFn d) = CDelayedFn (demoteRCo r d)
demoteCo r (CSizeArr d1 d2 kp1 kp2 kb1 kb2) = CSizeArr (demoteCo r d1) (demoteCo r d2) (demoteKind r kp1) (demoteKind r kp2) (demoteKind r kb1) (demoteKind r kb2)
demoteCo r (CSizeArrDom d) = CSizeArrDom (demoteRCo r d)
demoteCo r (CSizeArrCod d) = CSizeArrCod (demoteCo r d)

-- | Transport a list of nominal coercions across 'DemoteRet'.
demoteCoArgs :: DemoteRet g g' -> CoArgs sig g kos ts1 ts2 -> CoArgs sig g' kos ts1 ts2
demoteCoArgs _ CoArgsNil = CoArgsNil
demoteCoArgs r (CoArgsCons c cs) = CoArgsCons (demoteCo r c) (demoteCoArgs r cs)

-- | Transport representational coercions across 'DemoteRet'.
demoteRCo :: DemoteRet g g' -> RCoHas sig g rco t1 t2 -> RCoHas sig g' rco t1 t2
demoteRCo r (RCRefl h) = RCRefl (demoteKind r h)
demoteRCo r (RCSym d) = RCSym (demoteRCo r d)
demoteRCo r (RCTrans d1 d2) = RCTrans (demoteRCo r d1) (demoteRCo r d2)
demoteRCo r (RCSub d) = RCSub (demoteCo r d)
demoteRCo r (RCCoArrRR d) = RCCoArrRR (demoteRCo r d)
demoteRCo r (RCCoArrLR d) = RCCoArrLR (demoteRCo r d)
demoteRCo r (RCVar l) = case lookupDemote r l of
    DLSame l' -> RCVar l'
demoteRCo r (RCNew ld ka) = RCNew ld (demoteKArgs r ka)
demoteRCo r (RCArr km dpi kpi1 kpi2 d1 ka1 ka2 d2 rb1 rb2) = RCArr (demoteKind r km) (demoteCo r dpi) (demoteKind r kpi1) (demoteKind r kpi2) (demoteRCo r d1) (demoteRuntime r ka1) (demoteRuntime r ka2) (demoteRCo r d2) (demoteRuntime r rb1) (demoteRuntime r rb2)
demoteRCo r (RCAll km wk kb1 kb2 d) = RCAll (demoteKind r km) (demoteWfKind r wk) (demoteKind (DRSame r) kb1) (demoteKind (DRSame r) kb2) (demoteRCo (DRSame r) d)
demoteRCo r (RCAllD skt dm km1 km2 dk wk1 wk2 kb1 kb2 db) =
    RCAllD
        skt
        (demoteCo r dm)
        (demoteKind r km1)
        (demoteKind r km2)
        (demoteKCo r dk)
        (demoteWfKind r wk1)
        (demoteWfKind r wk2)
        (demoteKind (DRSame r) kb1)
        (demoteKind (DRSame r) kb2)
        (demoteRCo (DRSame r) db)
demoteRCo r (RCReplay trk seen orig cur kw tr) =
    RCReplay trk (demoteWitness r seen) (demoteTy r orig) (demoteTy r cur) (demoteKind r kw) (demoteTrace r tr)
demoteRCo r (RCPackKind v dp kt dc) = RCPackKind (demoteValue r v) (demoteTy r dp) (demoteKind r kt) (demoteRCo r dc)
demoteRCo r (RCPackField v skt dp kt dc) = RCPackField (demoteValue r v) skt (demoteTy r dp) (demoteKind r kt) (demoteRCo r dc)
demoteRCo r (RCExists d h1 h2) = RCExists (demoteRCo r d) (demoteKind r h1) (demoteKind r h2)
demoteRCo r (RCPi origin kpi ka k1 k2 d) = RCPi origin (demoteKind r kpi) (demoteKind r ka) (demoteKind (DRSame r) k1) (demoteKind (DRSame r) k2) (demoteRCo (DRSame r) d)
demoteRCo r (RCPiD origin dpi kpi1 kpi2 d1 ka1 ka2 k1 k2 d2) =
    RCPiD origin (demoteCo r dpi) (demoteKind r kpi1) (demoteKind r kpi2) (demoteCo r d1) (demoteKind r ka1) (demoteKind r ka2) (demoteKind (DRSame r) k1) (demoteKind (DRSame r) k2) (demoteRCo (DRSame r) d2)
demoteRCo r (RCCon rsig lr drs k1 k2) = RCCon rsig lr (demoteRCoArgs r drs) (demoteKind r k1) (demoteKind r k2)
demoteRCo r (RCApp dr dc k1 k2) = RCApp (demoteRCo r dr) (demoteCo r dc) (demoteKind r k1) (demoteKind r k2)
demoteRCo r (RCFunDom v1 v2 d) = RCFunDom v1 v2 (demoteRCo r d)
demoteRCo r (RCFunInst v1 v2 d de) = RCFunInst v1 v2 (demoteRCo r d) (demoteTy r de)
demoteRCo r (RCDom d) = RCDom (demoteRCo r d)
demoteRCo r (RCSoloField ka kb d) = RCSoloField (demoteKind r ka) (demoteKind r kb) (demoteRCo r d)
demoteRCo r (RCCod d) = RCCod (demoteRCo r d)
demoteRCo r (RCInst d kt) = RCInst (demoteRCo r d) (demoteKind r kt)
demoteRCo r (RCInstK d kt) = RCInstK (demoteRCo r d) (demoteKind r kt)
demoteRCo r (RCInstArr shk d kt) = RCInstArr shk (demoteRCo r d) (demoteKind r kt)
demoteRCo r (RCPiDom d) = RCPiDom (demoteRCo r d)
demoteRCo r (RCInstR d de) = RCInstR (demoteRCo r d) (demoteTy r de)
demoteRCo r (RCCoInst d dco) = RCCoInst (demoteRCo r d) (demoteCo r dco)
demoteRCo r (RCCoInstR d dco) = RCCoInstR (demoteRCo r d) (demoteRCo r dco)
demoteRCo r (RCField d eqSp1 eqSp2 ld lc sl1 sl2 sa ok eq1 eq2) = RCField (demoteRCo r d) eqSp1 eqSp2 ld lc sl1 sl2 sa (demoteSlotsOk r ok) eq1 eq2
demoteRCo r (RCSizeArr d1 d2 kp1 kp2 kb1 kb2) = RCSizeArr (demoteCo r d1) (demoteRCo r d2) (demoteKind r kp1) (demoteKind r kp2) (demoteKind r kb1) (demoteKind r kb2)
demoteRCo r (RCSizeArrCod d) = RCSizeArrCod (demoteRCo r d)
demoteRCo r (RCUTuple drcos k1 k2) = RCUTuple (demoteRCoList r drcos) (demoteKUTupleTys r k1) (demoteKUTupleTys r k2)
demoteRCo r (RCUTupleElem d l1 l2) = RCUTupleElem (demoteRCo r d) l1 l2
demoteRCo r (RCUSum drcos k1 k2) = RCUSum (demoteRCoList r drcos) (demoteKUTupleTys r k1) (demoteKUTupleTys r k2)
demoteRCo r (RCUSumElem d l1 l2) = RCUSumElem (demoteRCo r d) l1 l2

-- | Transport a list of representational coercions across 'DemoteRet'.
demoteRCoList :: DemoteRet g g' -> RCoList sig g rcos ts1 ts2 -> RCoList sig g' rcos ts1 ts2
demoteRCoList _ RCoListNil = RCoListNil
demoteRCoList r (RCoListCons d rest) = RCoListCons (demoteRCo r d) (demoteRCoList r rest)

-- | Transport representational coercion arguments across 'DemoteRet'.
demoteRCoArgs :: DemoteRet g g' -> RCoArgs sig g rargs rs ts1 ts2 -> RCoArgs sig g' rargs rs ts1 ts2
demoteRCoArgs _ RCoArgsNil = RCoArgsNil
demoteRCoArgs r (RCoArgsNom d rest) = RCoArgsNom (demoteCo r d) (demoteRCoArgs r rest)
demoteRCoArgs r (RCoArgsRep d rest) = RCoArgsRep (demoteRCo r d) (demoteRCoArgs r rest)
demoteRCoArgs r (RCoArgsPhant rest) = RCoArgsPhant (demoteRCoArgs r rest)

-- | Transport constructor slot typing across 'DemoteRet'.
demoteSlotsOk :: DemoteRet g g' -> SlotsOkM m sig g slots xs kos es env -> SlotsOkM m sig g' slots xs kos es env
demoteSlotsOk _ SlotsNil = SlotsNil
demoteSlotsOk r (SlotsEx kx rest) = SlotsEx (demoteKind r kx) (demoteSlotsOk r rest)
demoteSlotsOk r (SlotsEq dk rest) = SlotsEq (demoteCo r dk) (demoteSlotsOk r rest)
demoteSlotsOk r (SlotsEqR dk rest) = SlotsEqR (demoteRCo r dk) (demoteSlotsOk r rest)
demoteSlotsOk r (SlotsField kf de rest) = SlotsField (demoteKind (demoteRel r) kf) (demoteTy r de) (demoteSlotsOk r rest)
demoteSlotsOk r (SlotsPrim de rest) = SlotsPrim (demoteTy r de) (demoteSlotsOk r rest)
demoteSlotsOk r (SlotsSizeOrd dev rest) = SlotsSizeOrd (demoteSizeOrd r dev) (demoteSlotsOk r rest)

-- | Transport sub-multiplicity coercions across 'DemoteRet'.
demoteSubMult :: DemoteRet g g' -> SubMultHas sig g sc t1 t2 -> SubMultHas sig g' sc t1 t2
demoteSubMult _ SMRefl = SMRefl
demoteSubMult r (SMOne km kw ka kb) = SMOne (demoteKind r km) (demoteKind r kw) (demoteRuntime r ka) (demoteRuntime r kb)
demoteSubMult r (SMArr km kpi ka1 ka2 kb1 kb2 sc1 sc2) =
    SMArr (demoteKind r km) (demoteKind r kpi) (demoteRuntime r ka1) (demoteRuntime r ka2) (demoteRuntime r kb1) (demoteRuntime r kb2) (demoteSubMult r sc1) (demoteSubMult r sc2)
demoteSubMult r (SMAll km wk kb1 kb2 sc) =
    SMAll (demoteKind r km) (demoteWfKind r wk) (demoteKind (DRSame r) kb1) (demoteKind (DRSame r) kb2) (demoteSubMult (DRSame r) sc)
demoteSubMult r (SMPi c1 c2 kpi ka kb1 kb2 sc) =
    SMPi c1 c2 (demoteKind r kpi) (demoteKind r ka) (demoteKind (DRSame r) kb1) (demoteKind (DRSame r) kb2) (demoteSubMult (DRSame r) sc)
demoteSubMult r (SMTrans d1 d2) = SMTrans (demoteSubMult r d1) (demoteSubMult r d2)

-- | Transport size-ordering evidence across 'DemoteRet'.
demoteSizeOrd :: DemoteRet g g' -> SizeOrdHas sig g ev p -> SizeOrdHas sig g' ev p
demoteSizeOrd r (SO_Var l) = case lookupDemote r l of
    DLSame l' -> SO_Var l'
demoteSizeOrd r (SO_CastLt dev c1 c2 k1 k2) = SO_CastLt (demoteSizeOrd r dev) (demoteCo r c1) (demoteCo r c2) (demoteKind r k1) (demoteKind r k2)
demoteSizeOrd r (SO_CastLe dev c1 c2 k1 k2) = SO_CastLe (demoteSizeOrd r dev) (demoteCo r c1) (demoteCo r c2) (demoteKind r k1) (demoteKind r k2)
demoteSizeOrd r (SO_ReflLe ki) = SO_ReflLe (demoteKind r ki)
demoteSizeOrd r (SO_ZeroLe ki) = SO_ZeroLe (demoteKind r ki)
demoteSizeOrd r (SO_UpLt ki) = SO_UpLt (demoteKind r ki)
demoteSizeOrd r (SO_TransLe d1 d2) = SO_TransLe (demoteSizeOrd r d1) (demoteSizeOrd r d2)
demoteSizeOrd r (SO_TransLt d1 d2) = SO_TransLt (demoteSizeOrd r d1) (demoteSizeOrd r d2)
demoteSizeOrd r (SO_TransLtLe d1 d2) = SO_TransLtLe (demoteSizeOrd r d1) (demoteSizeOrd r d2)
demoteSizeOrd r (SO_TransLeLt d1 d2) = SO_TransLeLt (demoteSizeOrd r d1) (demoteSizeOrd r d2)
demoteSizeOrd r (SO_LtToLe d) = SO_LtToLe (demoteSizeOrd r d)
demoteSizeOrd r (SO_UpMonoLe d) = SO_UpMonoLe (demoteSizeOrd r d)
demoteSizeOrd r (SO_UpMonoLt d) = SO_UpMonoLt (demoteSizeOrd r d)
demoteSizeOrd r (SO_LtUp d) = SO_LtUp (demoteSizeOrd r d)
demoteSizeOrd r (SO_UpLe d) = SO_UpLe (demoteSizeOrd r d)
demoteSizeOrd r (SO_MaxL ki kj) = SO_MaxL (demoteKind r ki) (demoteKind r kj)
demoteSizeOrd r (SO_MaxR ki kj) = SO_MaxR (demoteKind r ki) (demoteKind r kj)
demoteSizeOrd r (SO_MaxLubLe d1 d2) = SO_MaxLubLe (demoteSizeOrd r d1) (demoteSizeOrd r d2)
demoteSizeOrd r (SO_MaxLubLt d1 d2) = SO_MaxLubLt (demoteSizeOrd r d1) (demoteSizeOrd r d2)
demoteSizeOrd r (SO_FinInf ki) = SO_FinInf (demoteKind r ki)
demoteSizeOrd r (SO_LeInf kx) = SO_LeInf (demoteKind r kx)
demoteSizeOrd r (SO_ExtZeroLe kx) = SO_ExtZeroLe (demoteKind r kx)
demoteSizeOrd r (SO_FinMonoLe d) = SO_FinMonoLe (demoteSizeOrd r d)
demoteSizeOrd r (SO_FinUnpackLe d) = SO_FinUnpackLe (demoteSizeOrd r d)
demoteSizeOrd r (SO_FinLt d) = SO_FinLt (demoteSizeOrd r d)
demoteSizeOrd r (SO_FinUnpackLt d) = SO_FinUnpackLt (demoteSizeOrd r d)
demoteSizeOrd r (SO_ExtLtToLe d) = SO_ExtLtToLe (demoteSizeOrd r d)
demoteSizeOrd r (SO_ExtUpLe d) = SO_ExtUpLe (demoteSizeOrd r d)
demoteSizeOrd r (SO_ExtLtToUpLe d) = SO_ExtLtToUpLe (demoteSizeOrd r d)
demoteSizeOrd r (SO_ExtMaxLubLe d1 d2) = SO_ExtMaxLubLe (demoteSizeOrd r d1) (demoteSizeOrd r d2)

-- | Transport size-subtyping evidence across 'DemoteRet'.
demoteSizeSub :: DemoteRet g g' -> SizeSubHas sig g sc a b -> SizeSubHas sig g' sc a b
demoteSizeSub r (SSubVarEv l) = case lookupDemote r l of
    DLSame l' -> SSubVarEv l'
demoteSizeSub r (SSubCast dsc dco ka1 ka2 kb2) = SSubCast (demoteSizeSub r dsc) (demoteCo r dco) (demoteKind r ka1) (demoteKind r ka2) (demoteKind r kb2)
demoteSizeSub r (SSubRefl ka) = SSubRefl (demoteKind r ka)
demoteSizeSub r (SSubTrans d1 d2) = SSubTrans (demoteSizeSub r d1) (demoteSizeSub r d2)
demoteSizeSub r (SSubFun km kpi ka1 ka2 kb1 kb2 d1 d2) =
    SSubFun (demoteKind r km) (demoteKind r kpi) (demoteKind r ka1) (demoteKind r ka2) (demoteKind r kb1) (demoteKind r kb2) (demoteSizeSub r d1) (demoteSizeSub r d2)
demoteSizeSub r (SSubDelay kmf1 kmf2 ki kk kf kh dle dpw) =
    SSubDelay (demoteKind r kmf1) (demoteKind r kmf2) (demoteKind r ki) (demoteKind r kk) (demoteKind r kf) (demoteKind r kh) (demoteSizeOrd r dle) (demoteSizeSub (DRSame (DRSame r)) dpw)
demoteSizeSub r (SSubCov ld lk sl ka1 ka2 ki kj pc dev) =
    SSubCov ld lk sl (demoteKind r ka1) (demoteKind r ka2) (demoteKind r ki) (demoteKind r kj) pc (demoteSizeOrd r dev)
demoteSizeSub r (SSubContra ld lk sl ka1 ka2 ki kj pc dev) =
    SSubContra ld lk sl (demoteKind r ka1) (demoteKind r ka2) (demoteKind r ki) (demoteKind r kj) pc (demoteSizeOrd r dev)

demoteCloseCoSlotsOk :: DemoteRet g g' -> CloseCoSlotsOk sig g k x pre post slots plan -> CloseCoSlotsOk sig g' k x pre post slots plan
demoteCloseCoSlotsOk _ CCSNil = CCSNil
demoteCloseCoSlotsOk r (CCSPrim rest) = CCSPrim (demoteCloseCoSlotsOk r rest)
demoteCloseCoSlotsOk r (CCSFieldFresh fbMp fbF frMp frF rest) = CCSFieldFresh fbMp fbF frMp frF (demoteCloseCoSlotsOk r rest)
demoteCloseCoSlotsOk r (CCSFieldClose fbMp fbF frMp dok eq1 eq2 rest) =
    CCSFieldClose fbMp fbF frMp (demoteCloseCoTargetOk r dok) eq1 eq2 (demoteCloseCoSlotsOk r rest)

demoteCloseCoConsOk :: DemoteRet g g' -> CloseCoConsOk sig g x pre post cs plans -> CloseCoConsOk sig g' x pre post cs plans
demoteCloseCoConsOk _ CCCNil = CCCNil
demoteCloseCoConsOk r (CCCConsFresh fs rest) = CCCConsFresh fs (demoteCloseCoConsOk r rest)
demoteCloseCoConsOk r (CCCConsFields cs rest) = CCCConsFields (demoteCloseCoSlotsOk r cs) (demoteCloseCoConsOk r rest)

demoteCloseCoTargetOk :: DemoteRet g g' -> CloseCoTargetOk sig g tgt -> CloseCoTargetOk sig g' tgt
demoteCloseCoTargetOk r (CCTOkCon ld lk sl kInf kFin cc) =
    CCTOkCon ld lk sl (demoteKind r kInf) (demoteKind (DRSame r) kFin) (demoteCloseCoConsOk r cc)
demoteCloseCoTargetOk r (CCTOkDelay kmf kf) = CCTOkDelay (demoteKind r kmf) (demoteKind r kf)
demoteCloseCoTargetOk r (CCTOkArr kmf kmp ka dok) =
    CCTOkArr (demoteKind r kmf) (demoteKind r kmp) (demoteKind r ka) (demoteCloseCoTargetOk r dok)

-- | Transport typing derivations across 'DemoteRet'.
demoteTy :: DemoteRet g g' -> HasTypeM m sig g e a -> HasTypeM m sig g' e a
demoteTy _ TyMatch = TyMatch
demoteTy _ TyMultOne = TyMultOne
demoteTy _ TyMultMany = TyMultMany
demoteTy r (TyMultMul dp dq) = TyMultMul (demoteTy r dp) (demoteTy r dq)
demoteTy _ TySize0 = TySize0
demoteTy r (TySizeUp di) = TySizeUp (demoteTy r di)
demoteTy r (TySizeMax di dj) = TySizeMax (demoteTy r di) (demoteTy r dj)
demoteTy r (TySizeFin di) = TySizeFin (demoteTy r di)
demoteTy _ TySizeInfty = TySizeInfty
demoteTy r (TyVar l) = case lookupDemote r l of
    DLSame l' -> TyVar l'
demoteTy r (TyVarR l) = case lookupDemote r l of
    DLSame l' -> TyVarR l'
    DLTerm l' -> TyVar l'
demoteTy r (TyVarTR l) = case lookupDemote r l of
    DLSame l' -> TyVarTR l'
demoteTy _ TyLit = TyLit
demoteTy r (TyLam kpi cr ka de fr kb) = TyLam (demoteKind r kpi) cr (demoteKind r ka) (demoteTy (DRSame r) de) fr (demoteRuntime r kb)
demoteTy r (TyLamR kpi ka kb de) = TyLamR (demoteKind r kpi) (demoteKind r ka) (demoteKind (DRSame r) kb) (demoteTy (DRSame r) de)
demoteTy r (TyApp df de) = TyApp (demoteTy r df) (demoteTy r de)
demoteTy r (TyAppR df de) = TyAppR (demoteTy r df) (demoteTy r de)
demoteTy r (TyTLam wk kb de) = TyTLam (demoteWfKind r wk) (demoteKind (DRSame r) kb) (demoteTy (DRSame r) de)
demoteTy r (TyTApp de kt) = TyTApp (demoteTy r de) (demoteKind r kt)
demoteTy r (TyCoLam wrk1 wrk2 k1 k2 kb de) = TyCoLam (demoteWfResultKind r wrk1) (demoteWfResultKind r wrk2) (demoteKind r k1) (demoteKind r k2) (demoteKind (DRSame r) kb) (demoteTy (DRSame r) de)
demoteTy r (TyCoLamR k1 k2 kb de) = TyCoLamR (demoteKind r k1) (demoteKind r k2) (demoteKind (DRSame r) kb) (demoteTy (DRSame r) de)
demoteTy r (TyPack ks kw de) = TyPack (demoteKind r ks) (demoteKind r kw) (demoteTy r de)
demoteTy r (TyUnpack kpi trk k p b) = TyUnpack (demoteKind r kpi) trk (demoteKind r k) (demoteTy r p) (demoteTy (DRSame (DRSame r)) b)
demoteTy r (TyPrivateField trk k orig cur tr) = TyPrivateField trk (demoteKind r k) (demoteTy r orig) (demoteTy r cur) (demoteTrace r tr)
demoteTy r (TyObservedField obs q z tr) = TyObservedField (demoteWitness r obs) (demoteTy r q) (demoteTy r z) (demoteTrace r tr)
demoteTy r (TyObservedCase d ts ks p q tr l ka kr da) =
    TyObservedCase d ts (demoteKind r ks) (demoteTy r p) (demoteTy r q) (demoteTrace r tr) l (demoteKArgs (DRSame r) ka) (demoteRuntime r kr) (demoteAlts (DRSame (DRSame r)) da)
demoteTy r (TyUnpackNested d ts k p l ka kr arms) =
    TyUnpackNested d ts (demoteKind r k) (demoteTy r p) l (demoteKArgs (DRSame (DRSame r)) ka) (demoteRuntime r kr) (demoteAlts (DRSame (DRSame r)) arms)
demoteTy r (TyUnpackCase d ts k p l ka kr arms) =
    TyUnpackCase d ts (demoteKind r k) (demoteTy r p) l (demoteKArgs (DRSame r) ka) (demoteRuntime r kr) (demoteAlts (DRSame r) arms)
demoteTy r (TyUnpackPack kpi trk dp db) = TyUnpackPack (demoteKind r kpi) trk (demoteTy r dp) (demoteTy (DRSame (DRSame r)) db)
demoteTy r (TyCoApp df dco) = TyCoApp (demoteTy r df) (demoteCo r dco)
demoteTy r (TyCoAppR df dco) = TyCoAppR (demoteTy r df) (demoteRCo r dco)
demoteTy r (TyCast de c kt) = TyCast (demoteTy r de) (demoteCo r c) (demoteRuntime r kt)
demoteTy r (TyCastR de d kt) = TyCastR (demoteTy r de) (demoteRCo r d) (demoteRuntime r kt)
demoteTy r (TySubMult de sc) = TySubMult (demoteTy r de) (demoteSubMult r sc)
demoteTy r (TyCon ld lc kts slotsOk) = TyCon ld lc (demoteKArgs r kts) (demoteSlotsOk r slotsOk)
demoteTy r (TyCaseMatch de kr dm du) = TyCaseMatch (demoteTy r de) (demoteRuntime r kr) (demoteTy r dm) (demoteTy r du)
demoteTy r (TySolo ka de) = TySolo (demoteKind r ka) (demoteTy r de)
demoteTy r (TyCaseSolo mult de da kr) = TyCaseSolo mult (demoteTy r de) (demoteTy r da) (demoteRuntime r kr)
demoteTy r (TyIntAdd da db) = TyIntAdd (demoteTy r da) (demoteTy r db)
demoteTy r (TyPrimOp1 da) = TyPrimOp1 (demoteTy r da)
demoteTy r (TyPrimOp2 da db) = TyPrimOp2 (demoteTy r da) (demoteTy r db)
demoteTy r (TyUTuple us) = TyUTuple (demoteUTuple r us)
demoteTy r (TyCaseUTuple de ku kr darm) = TyCaseUTuple (demoteTy r de) (demoteKUTupleTys r ku) (demoteRuntime r kr) (demoteTy r darm)
demoteTy r (TyUSum ku li de) = TyUSum (demoteKUTupleTys r ku) li (demoteTy r de)
demoteTy r (TyCaseUSum de ku kr arms) = TyCaseUSum (demoteTy r de) (demoteKUTupleTys r ku) (demoteRuntime r kr) (demoteUSumAlts r arms)
demoteTy r (TyCaseLit de result valid ds df) = TyCaseLit (demoteTy r de) (demoteRuntime r result) valid (demoteLitBranches (DRSame r) ds) (demoteTy (DRSame r) df)
demoteTy r (TyCase kq de ld kts kr alts) = TyCase (demoteKind r kq) (demoteTy r de) ld (demoteKArgs r kts) (demoteRuntime r kr) (demoteAlts r alts)
demoteTy r (TyCaseR kq de ki co ld kts kr alts) = TyCaseR (demoteKind r kq) (demoteTy r de) (demoteKind r ki) (demoteCo r co) ld (demoteKArgs r kts) (demoteKind r kr) (demoteAltsR r alts)
demoteTy r (TyLet kpi ka de db fr li) = TyLet (demoteKind r kpi) (demoteKind r ka) (demoteTy r de) (demoteTy (DRSame r) db) fr li
demoteTy r (TyFix ka de) = TyFix (demoteKind r ka) (demoteTy (DRSame r) de)
demoteTy r (TyAbsurd c ap kr) = TyAbsurd (demoteCo r c) ap (demoteRuntime r kr)
demoteTy r (TySizeOrdLam isop kp ir kr de) = TySizeOrdLam isop (demoteKind r kp) ir (demoteKind r kr) (demoteTy (DRSame r) de)
demoteTy r (TySizeSubLam ka kb ir kr de) = TySizeSubLam (demoteKind r ka) (demoteKind r kb) ir (demoteKind r kr) (demoteTy (DRSame r) de)
demoteTy r (TySizeOrdApp df dev) = TySizeOrdApp (demoteTy r df) (demoteSizeOrd r dev)
demoteTy r (TySizeSubApp df dsc) = TySizeSubApp (demoteTy r df) (demoteSizeSub r dsc)
demoteTy r (TyDelay kmf ki kf dg) = TyDelay (demoteKind r kmf) (demoteKind r ki) (demoteKind r kf) (demoteTy r dg)
demoteTy r (TyForce dd kj dev) = TyForce (demoteTy r dd) (demoteKind r kj) (demoteSizeOrd r dev)
demoteTy r (TyCoerceSize de dsc) = TyCoerceSize (demoteTy r de) (demoteSizeSub r dsc)
demoteTy r (TyCloseCo dok dbody) = TyCloseCo (demoteCloseCoTargetOk r dok) (demoteTy (DRSame r) dbody)
demoteTy r (TyIdxFamily l ka kr) = TyIdxFamily l (demoteKArgs r ka) (demoteKind r kr)
demoteTy r (TyRepIndex iri kt) = TyRepIndex iri (demoteKind r kt)

-- | Transport ordinary case alternatives across 'DemoteRet'.
demoteAlts :: DemoteRet g g' -> AltsOkM m sig g q alts cs ts hr res -> AltsOkM m sig g' q alts cs ts hr res
demoteAlts _ AltsNil = AltsNil
demoteAlts r (AltsCons sm dx dxs) = AltsCons sm (demoteTy r dx) (demoteAlts r dxs)

-- | Transport retained case alternatives across 'DemoteRet'.
demoteAltsR :: DemoteRet g g' -> AltsROkM m sig g q alts cs ts i d j res -> AltsROkM m sig g' q alts cs ts i d j res
demoteAltsR _ AltsRNil = AltsRNil
demoteAltsR r (AltsRCons fo fm dx dxs) = AltsRCons fo fm (demoteTy r dx) (demoteAltsR r dxs)
demoteAltsR r (AltsRConsGadt grs sm dx dxs) = AltsRConsGadt grs sm (demoteTy r dx) (demoteAltsR r dxs)

-- | Transport runtime result types across 'DemoteRet'.
demoteRuntime :: DemoteRet g g' -> RuntimeType sig g h t -> RuntimeType sig g' h t
demoteRuntime r (RuntimeType kr d) = RuntimeType (demoteKind r kr) (demoteKind r d)

-- | Transport unboxed-tuple element typing across 'DemoteRet'.
demoteUTuple :: DemoteRet g g' -> UTupleExprsOkM m sig g rs ts es -> UTupleExprsOkM m sig g' rs ts es
demoteUTuple _ UTupleNil = UTupleNil
demoteUTuple r (UTupleCons kr kt de rest) = UTupleCons (demoteKind r kr) (demoteKind r kt) (demoteTy r de) (demoteUTuple r rest)

-- | Transport unboxed-sum alternatives across 'DemoteRet'.
demoteUSumAlts :: DemoteRet g g' -> USumAltsOkM m sig g rs ts hr r arms -> USumAltsOkM m sig g' rs ts hr r arms
demoteUSumAlts _ USumAltsNil = USumAltsNil
demoteUSumAlts r (USumAltsCons da rest) = USumAltsCons (demoteTy r da) (demoteUSumAlts r rest)

-- | Transport literal case branches across 'DemoteRet'.
demoteLitBranches :: DemoteRet g g' -> LitBranchesM m sig g ks es t -> LitBranchesM m sig g' ks es t
demoteLitBranches _ LBNil = LBNil
demoteLitBranches r (LBCons de ds) = LBCons (demoteTy r de) (demoteLitBranches r ds)

-- | Transport values across 'DemoteRet'.
demoteValue :: DemoteRet g g' -> Value sig g e -> Value sig g' e
demoteValue _ VLam = VLam
demoteValue _ VLamR = VLamR
demoteValue _ VTLam = VTLam
demoteValue _ VCoLam = VCoLam
demoteValue _ VCoLamR = VCoLamR
demoteValue _ VSizeOrdLam = VSizeOrdLam
demoteValue _ VSizeSubLam = VSizeSubLam
demoteValue _ VDelay = VDelay
demoteValue r (VCoerceSize eq v) = VCoerceSize eq (demoteValue r v)
demoteValue r (VCloseCo icv v) = VCloseCo icv (demoteValue (DRSame r) v)
demoteValue _ VSolo = VSolo
demoteValue _ VUTuple = VUTuple
demoteValue _ VUSum = VUSum
demoteValue _ VLit = VLit
demoteValue _ (VCon ready) = VCon ready
demoteValue _ VMatch = VMatch
demoteValue _ VMultOne = VMultOne
demoteValue _ VMultMany = VMultMany
demoteValue _ VMultMul = VMultMul
demoteValue _ VSize0 = VSize0
demoteValue _ VSizeUp = VSizeUp
demoteValue _ VSizeMax = VSizeMax
demoteValue _ VSizeFin = VSizeFin
demoteValue _ VSizeInfty = VSizeInfty
demoteValue r (VPack v) = VPack (demoteValue r v)
demoteValue r (VSubMult eq v) = VSubMult eq (demoteValue r v)
demoteValue r (VCastR cv) = VCastR (demoteCastRVal r cv)

-- | Transport delayed values across 'DemoteRet'.
demoteDelayValue :: DemoteRet g g' -> DelayValue sig g e -> DelayValue sig g' e
demoteDelayValue _ DVDelay = DVDelay
demoteDelayValue r (DVCoerceDelay v) = DVCoerceDelay (demoteValue r v)
demoteDelayValue r (DVCloseCoDelay v) = DVCloseCoDelay (demoteValue (DRSame r) v)

-- | Transport representational-cast values across 'DemoteRet'.
demoteCastRVal :: DemoteRet g g' -> CastRValue sig g v rco -> CastRValue sig g' v rco
demoteCastRVal _ (CRVLam lv) = CRVLam lv
demoteCastRVal _ CRVMatch = CRVMatch
demoteCastRVal _ CRVMultOne = CRVMultOne
demoteCastRVal _ CRVMultMany = CRVMultMany
demoteCastRVal _ CRVMultMul = CRVMultMul
demoteCastRVal _ CRVSize0 = CRVSize0
demoteCastRVal _ CRVSizeUp = CRVSizeUp
demoteCastRVal _ CRVSizeMax = CRVSizeMax
demoteCastRVal _ CRVSizeFin = CRVSizeFin
demoteCastRVal _ CRVSizeInfty = CRVSizeInfty
demoteCastRVal _ CRVSolo = CRVSolo
demoteCastRVal _ CRVUTuple = CRVUTuple
demoteCastRVal _ CRVUSum = CRVUSum
demoteCastRVal _ CRVLit = CRVLit
demoteCastRVal r (CRVPack v) = CRVPack (demoteValue r v)
demoteCastRVal r (CRVSubMult eq v) = CRVSubMult eq (demoteValue r v)
demoteCastRVal _ CRVDelay = CRVDelay
demoteCastRVal r (CRVCoerceSize eq v) = CRVCoerceSize eq (demoteValue r v)
demoteCastRVal r (CRVCloseCo icv v) = CRVCloseCo icv (demoteValue (DRSame r) v)
demoteCastRVal r (CRVNew ready neq d eq) = CRVNew ready neq (demoteRCo r d) eq
demoteCastRVal r (CRVCast ready d eq) = CRVCast ready (demoteRCo r d) eq

-- | Transport packed witness observations across 'DemoteRet'.
demoteWitness :: DemoteRet g g' -> PackedWitness sig g p schema w -> PackedWitness sig g' p schema w
demoteWitness r (BareWitness v) = BareWitness (demoteValue r v)
demoteWitness r (CastWitness v tags) = CastWitness (demoteValue r v) tags

-- | Transport primitive field reductions across 'DemoteRet'.
demotePrimField :: DemoteRet g g' -> PrimFieldReduction sig g e e' -> PrimFieldReduction sig g' e e'
demotePrimField r (FieldReduces st) = FieldReduces (demoteStep r st)
demotePrimField r (FieldDropsCast d) = FieldDropsCast (demoteRCo r d)

-- | Transport strict-field reductions across 'DemoteRet'.
demoteFieldStep :: DemoteRet g g' -> FieldStep ELit (PrimFieldReduction sig g) ord es fs -> FieldStep ELit (PrimFieldReduction sig g') ord es fs
demoteFieldStep r (FieldHere st) = FieldHere (demotePrimField r st)
demoteFieldStep r (FieldPastPrim st) = FieldPastPrim (demoteFieldStep r st)
demoteFieldStep r (FieldPastLazy t st) = FieldPastLazy t (demoteFieldStep r st)
demoteFieldStep r (FieldPastErased t st) = FieldPastErased t (demoteFieldStep r st)

-- | Transport small-step kernel reductions across 'DemoteRet'.
demoteStep :: DemoteRet g g' -> Step sig g e e' -> Step sig g' e e'
demoteStep r (SConField s) = SConField (demoteFieldStep r s)
demoteStep _ SBeta = SBeta
demoteStep _ SBetaR = SBetaR
demoteStep _ STBeta = STBeta
demoteStep _ SCoBeta = SCoBeta
demoteStep _ SCoBetaR = SCoBetaR
demoteStep r (SAppL st) = SAppL (demoteStep r st)
demoteStep r (STAppL st) = STAppL (demoteStep r st)
demoteStep r (SCoAppL st) = SCoAppL (demoteStep r st)
demoteStep r (SCoAppLR st) = SCoAppLR (demoteStep r st)
demoteStep _ (SUnpack trk) = SUnpack trk
demoteStep r (SSuspendScrut st) = SSuspendScrut (demoteStep r st)
demoteStep r (SSuspendPack trk v) = SSuspendPack trk (demoteValue r v)
demoteStep r (SSuspendCast trk v tags) = SSuspendCast trk (demoteValue r v) tags
demoteStep r (SObservedScrut st) = SObservedScrut (demoteStep r st)
demoteStep r (SObservedPack v) = SObservedPack (demoteValue r v)
demoteStep r (SObservedCast v tags) = SObservedCast (demoteValue r v) tags
demoteStep r (SObservedFieldScrut st) = SObservedFieldScrut (demoteStep r st)
demoteStep r (SObservedFieldPack v) = SObservedFieldPack (demoteValue r v)
demoteStep r (SObservedFieldCast v tags) = SObservedFieldCast (demoteValue r v) tags
demoteStep r (SNestedScrut st) = SNestedScrut (demoteStep r st)
demoteStep r (SNestedPack v) = SNestedPack (demoteValue r v)
demoteStep r (SNestedCast v tags) = SNestedCast (demoteValue r v) tags
demoteStep r (SOpenCaseScrut st) = SOpenCaseScrut (demoteStep r st)
demoteStep r (SOpenCasePack v) = SOpenCasePack (demoteValue r v)
demoteStep r (SOpenCaseCast v tags) = SOpenCaseCast (demoteValue r v) tags
demoteStep _ SUnpackPack = SUnpackPack
demoteStep r (SPackCong st) = SPackCong (demoteStep r st)
demoteStep _ SSubMultRefl = SSubMultRefl
demoteStep _ SSubMultTrans = SSubMultTrans
demoteStep r (SSubMultCong eq st) = SSubMultCong eq (demoteStep r st)
demoteStep r (SSubMultAppOne v) = SSubMultAppOne (demoteValue r v)
demoteStep r (SSubMultAppArr v) = SSubMultAppArr (demoteValue r v)
demoteStep r (SSubMultTApp v) = SSubMultTApp (demoteValue r v)
demoteStep r (SSubMultAppPi v) = SSubMultAppPi (demoteValue r v)
demoteStep r (SCastCong eq st) = SCastCong eq (demoteStep r st)
demoteStep _ (SCastLam lv) = SCastLam lv
demoteStep _ SCastMatch = SCastMatch
demoteStep _ SCastMultOne = SCastMultOne
demoteStep _ SCastMultMany = SCastMultMany
demoteStep _ SCastMultMul = SCastMultMul
demoteStep _ SCastSize0 = SCastSize0
demoteStep _ SCastSizeUp = SCastSizeUp
demoteStep _ SCastSizeMax = SCastSizeMax
demoteStep _ SCastSizeFin = SCastSizeFin
demoteStep _ SCastSizeInfty = SCastSizeInfty
demoteStep _ SCastLit = SCastLit
demoteStep r (SCastPack v) = SCastPack (demoteValue r v)
demoteStep r (SCastSubMult eq v) = SCastSubMult eq (demoteValue r v)
demoteStep _ SCastDelay = SCastDelay
demoteStep r (SCastCoerceSize eq v) = SCastCoerceSize eq (demoteValue r v)
demoteStep r (SCastCloseCo icv v) = SCastCloseCo icv (demoteValue (DRSame r) v)
demoteStep r (SCastCon ready d eq) = SCastCon ready (demoteCo r d) eq
demoteStep _ SCastTrans = SCastTrans
demoteStep _ SCastNomR = SCastNomR
demoteStep r (SPush ld lc ready d eq) = SPush ld lc ready (demoteCo r d) eq
demoteStep r (SCastRCong eq st) = SCastRCong eq (demoteStep r st)
demoteStep _ SCastRNom = SCastRNom
demoteStep _ SCastRTrans = SCastRTrans
demoteStep r (SPushRCon ready d eq) = SPushRCon ready (demoteRCo r d) eq
demoteStep _ SPushRApp = SPushRApp
demoteStep _ SPushRAppR = SPushRAppR
demoteStep r (SPushRAppSM fsm v) = SPushRAppSM fsm (demoteValue r v)
demoteStep r (SPushRAppCS v) = SPushRAppCS (demoteValue r v)
demoteStep r (SPushRAppCloseCo v) = SPushRAppCloseCo (demoteValue (DRSame r) v)
demoteStep r (SPushRTAppK d) = SPushRTAppK (demoteRCo r d)
demoteStep r (SPushRTAppArr shk d) = SPushRTAppArr shk (demoteRCo r d)
demoteStep r (SPushRTAppKSM v d) = SPushRTAppKSM (demoteValue r v) (demoteRCo r d)
demoteStep r (SPushRTAppArrSM v shk d) = SPushRTAppArrSM (demoteValue r v) shk (demoteRCo r d)
demoteStep _ SPushRCoApp = SPushRCoApp
demoteStep _ SPushRCoAppR = SPushRCoAppR
demoteStep _ (SCase ready l) = SCase ready l
demoteStep r (SCaseMatchScrut st) = SCaseMatchScrut (demoteStep r st)
demoteStep _ SCaseMatchM = SCaseMatchM
demoteStep _ SCaseMatchU = SCaseMatchU
demoteStep _ SCaseMatchCastM = SCaseMatchCastM
demoteStep _ SCaseMatchCastU = SCaseMatchCastU
demoteStep r (SCaseSoloScrut s) = SCaseSoloScrut (demoteStep r s)
demoteStep _ SCaseSolo = SCaseSolo
demoteStep r (SCaseSoloCast d) = SCaseSoloCast (demoteRCo r d)
demoteStep _ SCastSolo = SCastSolo
demoteStep _ SCastUTuple = SCastUTuple
demoteStep _ SCastUSum = SCastUSum
demoteStep r (SIntAddLeft s) = SIntAddLeft (demotePrimField r s)
demoteStep r (SIntAddRight s) = SIntAddRight (demotePrimField r s)
demoteStep _ SIntAddValues = SIntAddValues
demoteStep r (SPrimOp1Arg s) = SPrimOp1Arg (demotePrimField r s)
demoteStep _ (SPrimOp1Val eq) = SPrimOp1Val eq
demoteStep r (SPrimOp2Left s) = SPrimOp2Left (demotePrimField r s)
demoteStep r (SPrimOp2Right s) = SPrimOp2Right (demotePrimField r s)
demoteStep _ (SPrimOp2Val eq) = SPrimOp2Val eq
demoteStep r (SCaseUTupleScrut s) = SCaseUTupleScrut (demoteStep r s)
demoteStep _ SCaseUTuple = SCaseUTuple
demoteStep r (SCaseUTupleCast d sl) = SCaseUTupleCast (demoteRCo r d) sl
demoteStep r (SCaseUSumScrut s) = SCaseUSumScrut (demoteStep r s)
demoteStep _ (SCaseUSum l) = SCaseUSum l
demoteStep r (SCaseUSumCast d l) = SCaseUSumCast (demoteRCo r d) l
demoteStep r (SCaseLitScrut st) = SCaseLitScrut (demoteStep r st)
demoteStep _ SLitCase = SLitCase
demoteStep r (SLitCaseCast d) = SLitCaseCast (demoteRCo r d)
demoteStep r (SCaseScrut st) = SCaseScrut (demoteStep r st)
demoteStep _ (SCaseR ready l) = SCaseR ready l
demoteStep r (SCaseRScrut st) = SCaseRScrut (demoteStep r st)
demoteStep _ SLet = SLet
demoteStep _ SFix = SFix
demoteStep _ SSizeOrdBeta = SSizeOrdBeta
demoteStep _ SSizeSubBeta = SSizeSubBeta
demoteStep r (SSizeOrdAppL st) = SSizeOrdAppL (demoteStep r st)
demoteStep r (SSizeSubAppL st) = SSizeSubAppL (demoteStep r st)
demoteStep r (SForceCong st) = SForceCong (demoteStep r st)
demoteStep _ SForceBeta = SForceBeta
demoteStep r (SForceSubDelay v) = SForceSubDelay (demoteValue r v)
demoteStep r (SForceCloseCo v) = SForceCloseCo (demoteValue (DRSame r) v)
demoteStep r (SAppCloseCo v) = SAppCloseCo (demoteValue (DRSame r) v)
demoteStep _ SCoerceSizeRefl = SCoerceSizeRefl
demoteStep _ SCoerceSizeTrans = SCoerceSizeTrans
demoteStep _ SCoerceSizeCast = SCoerceSizeCast
demoteStep r (SCoerceSizeCong eq st) = SCoerceSizeCong eq (demoteStep r st)
demoteStep r (SCoerceSizeAppFun v) = SCoerceSizeAppFun (demoteValue r v)
demoteStep _ (SCoerceSizeConCov ready ld lc) = SCoerceSizeConCov ready ld lc
demoteStep _ (SCoerceSizeConContra ready ld lc) = SCoerceSizeConContra ready ld lc
demoteStep r (SCloseCoCong st) = SCloseCoCong (demoteStep (DRSame r) st)
demoteStep _ (SCloseCoCon ready lp pm) = SCloseCoCon ready lp pm
demoteStep r (SPushRSizeOrdAppLt d) = SPushRSizeOrdAppLt (demoteRCo r d)
demoteStep r (SPushRSizeOrdAppLe d) = SPushRSizeOrdAppLe (demoteRCo r d)
demoteStep r (SPushRSizeSubApp d) = SPushRSizeSubApp (demoteRCo r d)
demoteStep r (SPushRForce dv d) = SPushRForce (demoteDelayValue r dv) (demoteRCo r d)

-- | Transport multi-step kernel traces across 'DemoteRet'.
demoteTrace :: DemoteRet g g' -> StepsTo sig g p q -> StepsTo sig g' p q
demoteTrace _ StarRefl = StarRefl
demoteTrace r (StarStep st rest) = StarStep (demoteStep r st) (demoteTrace r rest)

-- ---------------------------------------------------------------------------
-- 2. Context demotion on TypedUsageOk and MultAppTree
-- ---------------------------------------------------------------------------

-- | Transport constructor slot usage across 'DemoteRet'.
demoteSlotsUsage :: DemoteRet g g' -> TypedSlotsUsageOk sig g slots xs kos es env delta -> TypedSlotsUsageOk sig g' slots xs kos es env delta
demoteSlotsUsage r (TSUNil (Is g)) = case (demoteTarget g r, demoteZeroCtx r) of
    (Is g', Refl) -> TSUNil (Is g')
demoteSlotsUsage r (TSUEx rest) = TSUEx (demoteSlotsUsage r rest)
demoteSlotsUsage r (TSUEq rest) = TSUEq (demoteSlotsUsage r rest)
demoteSlotsUsage r (TSUEqR rest) = TSUEqR (demoteSlotsUsage r rest)
demoteSlotsUsage r (TSUSizeOrd rest) = TSUSizeOrd (demoteSlotsUsage r rest)
demoteSlotsUsage r (TSUPrim e rest) = TSUPrim (demoteUsage r e) (demoteSlotsUsage r rest)
demoteSlotsUsage r (TSUField pm grade e rest) = case demoteLen r of
    Refl -> TSUField pm grade (demoteUsage r e) (demoteSlotsUsage r rest)

-- | Transport ordinary case alternative usage across 'DemoteRet'.
demoteAltsUsage :: DemoteRet g g' -> TypedAltsUsageOk sig g q alts cs ts hr res delta -> TypedAltsUsageOk sig g' q alts cs ts hr res delta
demoteAltsUsage r (TAUEmpty bf sl) = TAUEmpty bf (demoteSameLen r sl)
demoteAltsUsage r (TAUOne sm u) = TAUOne sm (demoteUsage r u)
demoteAltsUsage r (TAUCons sm u rest) = TAUCons sm (demoteUsage r u) (demoteAltsUsage r rest)

-- | Transport retained case alternative usage across 'DemoteRet'.
demoteAltsRUsage :: DemoteRet g g' -> TypedAltsRUsageOk sig g q alts cs ts idx d j res delta -> TypedAltsRUsageOk sig g' q alts cs ts idx d j res delta
demoteAltsRUsage r (TARUEmpty bf sl) = TARUEmpty bf (demoteSameLen r sl)
demoteAltsRUsage r (TARUOne fo fm u) = TARUOne fo fm (demoteUsage r u)
demoteAltsRUsage r (TARUCons fo fm u rest) = TARUCons fo fm (demoteUsage r u) (demoteAltsRUsage r rest)
demoteAltsRUsage r (TARUOneGadt grs sm u) = TARUOneGadt grs sm (demoteUsage r u)
demoteAltsRUsage r (TARUConsGadt grs sm u rest) = TARUConsGadt grs sm (demoteUsage r u) (demoteAltsRUsage r rest)

-- | Transport literal case branch usage across 'DemoteRet'.
demoteLitAltsUsage :: DemoteRet g g' -> TypedLitAltsUsageOk sig g p q ks arms def res delta -> TypedLitAltsUsageOk sig g' p q ks arms def res delta
demoteLitAltsUsage r (TLUNil def su) = TLUNil (demoteUsage (DRSame r) def) su
demoteLitAltsUsage r (TLUCons arm su rest) = TLUCons (demoteUsage (DRSame r) arm) su (demoteLitAltsUsage r rest)

-- | Transport 'TypedUsageOk' across 'DemoteRet' with identical usage vector.
demoteUsage :: DemoteRet g g' -> TypedUsageOk sig g e a delta -> TypedUsageOk sig g' e a delta
demoteUsage r (TUOVar (Is g) (Is x) l) = case (demoteTarget g r, demoteSingleCtx x r, lookupDemote r l) of
    (Is g', Refl, DLSame l') -> TUOVar (Is g') (Is x) l'
demoteUsage r (TUOVarR (Is g) (Is x) l) = case (demoteTarget g r, demoteSingleCtx x r, lookupDemote r l) of
    (Is g', Refl, DLSame l') -> TUOVarR (Is g') (Is x) l'
    (Is g', Refl, DLTerm l') -> TUOVar (Is g') (Is x) l'
demoteUsage r (TUOVarTR (Is g) (Is x) l) = case (demoteTarget g r, demoteSingleCtx x r, lookupDemote r l) of
    (Is g', Refl, DLSame l') -> TUOVarTR (Is g') (Is x) l'
demoteUsage r (TUOMatch (Is g)) = case (demoteTarget g r, demoteZeroCtx r) of
    (Is g', Refl) -> TUOMatch (Is g')
demoteUsage r (TUOMultOne (Is g)) = case (demoteTarget g r, demoteZeroCtx r) of
    (Is g', Refl) -> TUOMultOne (Is g')
demoteUsage r (TUOMultMany (Is g)) = case (demoteTarget g r, demoteZeroCtx r) of
    (Is g', Refl) -> TUOMultMany (Is g')
demoteUsage r (TUOMultMul p q) = TUOMultMul (demoteUsage r p) (demoteUsage r q)
demoteUsage r (TUOIntAdd a b) = TUOIntAdd (demoteUsage r a) (demoteUsage r b)
demoteUsage r (TUOLit (Is g)) = case (demoteTarget g r, demoteZeroCtx r) of
    (Is g', Refl) -> TUOLit (Is g')
demoteUsage r (TUOLam pm grade ih2 body su) = case demoteLen r of
    Refl -> TUOLam pm grade ih2 (demoteUsage (DRSame r) body) su
demoteUsage r (TUOLamR pm grade body su) = case demoteLen r of
    Refl -> TUOLamR pm grade (demoteUsage (DRSame r) body) su
demoteUsage r (TUOApp pm grade f e) = case demoteLen r of
    Refl -> TUOApp pm grade (demoteUsage r f) (demoteUsage r e)
demoteUsage r (TUOAppR pm grade f e) = case demoteLen r of
    Refl -> TUOAppR pm grade (demoteUsage r f) (demoteUsage r e)
demoteUsage r (TUOTLam body su) = TUOTLam (demoteUsage (DRSame r) body) su
demoteUsage r (TUOTApp f) = TUOTApp (demoteUsage r f)
demoteUsage r (TUOCoLam ik1 ik2 body su) = TUOCoLam ik1 ik2 (demoteUsage (DRSame r) body) su
demoteUsage r (TUOCoLamR body su) = TUOCoLamR (demoteUsage (DRSame r) body) su
demoteUsage r (TUOCoApp f) = TUOCoApp (demoteUsage r f)
demoteUsage r (TUOCoAppR f) = TUOCoAppR (demoteUsage r f)
demoteUsage r (TUOSizeOrdLam body su) = TUOSizeOrdLam (demoteUsage (DRSame r) body) su
demoteUsage r (TUOSizeOrdApp f) = TUOSizeOrdApp (demoteUsage r f)
demoteUsage r (TUOCast co e) = TUOCast (demoteCo r co) (demoteUsage r e)
demoteUsage r (TUOCastR rco e) = TUOCastR (demoteRCo r rco) (demoteUsage r e)
demoteUsage r (TUOSubMult sc e) = TUOSubMult (demoteSubMult r sc) (demoteUsage r e)
demoteUsage r (TUOCon ld lc slots) = TUOCon ld lc (demoteSlotsUsage r slots)
demoteUsage r (TUOSolo e) = TUOSolo (demoteUsage r e)
demoteUsage r (TUOCaseSolo pm grade prod arm) = case demoteLen r of
    Refl -> TUOCaseSolo pm grade (demoteUsage r prod) (demoteUsage r arm)
demoteUsage r (TUOCaseMatch q scrut m u) = TUOCaseMatch q (demoteUsage r scrut) (demoteUsage r m) (demoteUsage r u)
demoteUsage r (TUOCaseLit q scrut arms) = TUOCaseLit q (demoteUsage r scrut) (demoteLitAltsUsage r arms)
demoteUsage r (TUOCase qm grade ld scrut arms) = case demoteLen r of
    Refl -> TUOCase qm grade ld (demoteUsage r scrut) (demoteAltsUsage r arms)
demoteUsage r (TUOCaseR qm grade ld scrut arms) = case demoteLen r of
    Refl -> TUOCaseR qm grade ld (demoteUsage r scrut) (demoteAltsRUsage r arms)
demoteUsage r (TUOLet pm grade rhs body su ok) = case demoteLen r of
    Refl -> TUOLet pm grade (demoteUsage r rhs) (demoteUsage (DRSame r) body) su ok
demoteUsage r (TUOFix body) = TUOFix (demoteUsage (DRSame r) body)
demoteUsage r (TUOPack payload) = TUOPack (demoteUsage r payload)
demoteUsage r (TUOUnpack q grade p body su0 su1) = case demoteLen r of
    Refl -> TUOUnpack q grade (demoteUsage r p) (demoteUsage (DRSame (DRSame r)) body) su0 su1
demoteUsage r (TUOUnpackPack q grade p body su0 su1) = case demoteLen r of
    Refl -> TUOUnpackPack q grade (demoteUsage r p) (demoteUsage (DRSame (DRSame r)) body) su0 su1
demoteUsage r (TUOUnpackCase ld pkg arms su) = TUOUnpackCase ld (demoteUsage r pkg) (demoteAltsUsage (DRSame r) arms) su
demoteUsage r (TUOUnpackNested ld pkg arms su0 su1) = TUOUnpackNested ld (demoteUsage r pkg) (demoteAltsUsage (DRSame (DRSame r)) arms) su0 su1
demoteUsage r (TUOPrivateField cur) = TUOPrivateField (demoteUsage r cur)
demoteUsage r (TUOObservedField obs cur) = TUOObservedField (demoteWitness r obs) (demoteUsage r cur)
demoteUsage r (TUOObservedCase d0 ts ld orig cur arms su) =
    TUOObservedCase d0 ts ld (demoteUsage r orig) (demoteUsage r cur) (demoteAltsUsage (DRSame (DRSame r)) arms) su
demoteUsage r (TUOAbsurd co ap bf sl) = TUOAbsurd (demoteCo r co) ap bf (demoteSameLen r sl)

-- | Transport 'MultSlots' across 'DemoteRet'.
demoteMultSlots :: DemoteRet g g' -> MultSlots sig g slots xs kos es env delta -> MultSlots sig g' slots xs kos es env delta
demoteMultSlots r (MultSlotsNil (Is g)) = case (demoteTarget g r, demoteZeroCtx r) of
    (Is g', Refl) -> MultSlotsNil (Is g')
demoteMultSlots r (MultSlotsEx rest) = MultSlotsEx (demoteMultSlots r rest)
demoteMultSlots r (MultSlotsEq rest) = MultSlotsEq (demoteMultSlots r rest)
demoteMultSlots r (MultSlotsEqR rest) = MultSlotsEqR (demoteMultSlots r rest)
demoteMultSlots r (MultSlotsSizeOrd rest) = MultSlotsSizeOrd (demoteMultSlots r rest)
demoteMultSlots r (MultSlotsPrim e rest) = MultSlotsPrim (demoteMultAppTree r e) (demoteMultSlots r rest)
demoteMultSlots r (MultSlotsField grade sc mp e rest) = case demoteLen r of
    Refl -> MultSlotsField grade sc mp (demoteMultAppTree r e) (demoteMultSlots r rest)

-- | Transport 'MultLitArms' across 'DemoteRet'.
demoteMultLitArms :: DemoteRet g g' -> MultLitArms sig g p q ks arms def res delta -> MultLitArms sig g' p q ks arms def res delta
demoteMultLitArms r (MultLitDefault def su) = MultLitDefault (demoteMultAppTree (DRSame r) def) su
demoteMultLitArms r (MultLitArm arm su rest) = MultLitArm (demoteMultAppTree (DRSame r) arm) su (demoteMultLitArms r rest)

-- | Transport 'MultOrdArms' across 'DemoteRet'.
demoteMultOrdArms :: DemoteRet g g' -> MultOrdArms sig g q alts cs ts hr res delta -> MultOrdArms sig g' q alts cs ts hr res delta
demoteMultOrdArms r (MultOrdEmpty bf sl) = MultOrdEmpty bf (demoteSameLen r sl)
demoteMultOrdArms r (MultOrdOne sm arm) = MultOrdOne sm (demoteMultAppTree r arm)
demoteMultOrdArms r (MultOrdCons sm arm rest) = MultOrdCons sm (demoteMultAppTree r arm) (demoteMultOrdArms r rest)

-- | Transport 'MultRetainedArms' across 'DemoteRet'.
demoteMultRetainedArms :: DemoteRet g g' -> MultRetainedArms sig g q alts cs ts idx d j res delta -> MultRetainedArms sig g' q alts cs ts idx d j res delta
demoteMultRetainedArms r (MultRetainedEmpty bf sl) = MultRetainedEmpty bf (demoteSameLen r sl)
demoteMultRetainedArms r (MultRetainedOne fo fm arm) = MultRetainedOne fo fm (demoteMultAppTree r arm)
demoteMultRetainedArms r (MultRetainedCons fo fm arm rest) = MultRetainedCons fo fm (demoteMultAppTree r arm) (demoteMultRetainedArms r rest)
demoteMultRetainedArms r (MultRetainedOneGadt grs sm arm) = MultRetainedOneGadt grs sm (demoteMultAppTree r arm)
demoteMultRetainedArms r (MultRetainedConsGadt grs sm arm rest) = MultRetainedConsGadt grs sm (demoteMultAppTree r arm) (demoteMultRetainedArms r rest)

-- | Transport 'MultAppTree' across 'DemoteRet' across all 27 constructors.
demoteMultAppTree :: DemoteRet g g' -> MultAppTree sig g e a delta -> MultAppTree sig g' e a delta
demoteMultAppTree r (MultAppLeaf form u) = MultAppLeaf form (demoteUsage r u)
demoteMultAppTree r (MultAppMatch (Is g)) = case (demoteTarget g r, demoteZeroCtx r) of
    (Is g', Refl) -> MultAppMatch (Is g')
demoteMultAppTree r (MultAppMultOne (Is g)) = case (demoteTarget g r, demoteZeroCtx r) of
    (Is g', Refl) -> MultAppMultOne (Is g')
demoteMultAppTree r (MultAppMultMany (Is g)) = case (demoteTarget g r, demoteZeroCtx r) of
    (Is g', Refl) -> MultAppMultMany (Is g')
demoteMultAppTree r (MultAppMultMul p q) = MultAppMultMul (demoteMultAppTree r p) (demoteMultAppTree r q)
demoteMultAppTree r (MultAppIntAdd a b) = MultAppIntAdd (demoteMultAppTree r a) (demoteMultAppTree r b)
demoteMultAppTree r (MultAppNode p grade sc mp f x) = case demoteLen r of
    Refl -> MultAppNode p grade sc mp (demoteMultAppTree r f) (demoteMultAppTree r x)
demoteMultAppTree r (MultAppRetained p grade b sc mp f x) = case demoteLen r of
    Refl -> MultAppRetained p grade b sc mp (demoteMultAppTree r f) (demoteMultAppTree r x)
demoteMultAppTree r (MultAppType b f) = MultAppType b (demoteMultAppTree r f)
demoteMultAppTree r (MultAppCo b f) = MultAppCo b (demoteMultAppTree r f)
demoteMultAppTree r (MultAppRep b f) = MultAppRep b (demoteMultAppTree r f)
demoteMultAppTree r (MultAppOrder f) = MultAppOrder (demoteMultAppTree r f)
demoteMultAppTree r (MultAppLam p grade h2 dom res kp mp body su) = case demoteLen r of
    Refl -> MultAppLam p grade h2 dom res (demoteKind r kp) mp (demoteMultAppTree (DRSame r) body) su
demoteMultAppTree r (MultAppLamR p grade dom res kp mp body su) = case demoteLen r of
    Refl -> MultAppLamR p grade dom res (demoteKind r kp) mp (demoteMultAppTree (DRSame r) body) su
demoteMultAppTree r (MultAppTLam body su) = MultAppTLam (demoteMultAppTree (DRSame r) body) su
demoteMultAppTree r (MultAppCoLam ik1 ik2 body su) = MultAppCoLam ik1 ik2 (demoteMultAppTree (DRSame r) body) su
demoteMultAppTree r (MultAppRepLam body su) = MultAppRepLam (demoteMultAppTree (DRSame r) body) su
demoteMultAppTree r (MultAppOrderLam res body su) = MultAppOrderLam res (demoteMultAppTree (DRSame r) body) su
demoteMultAppTree r (MultAppCon ld lc slots) = MultAppCon ld lc (demoteMultSlots r slots)
demoteMultAppTree r (MultAppSolo field) = MultAppSolo (demoteMultAppTree r field)
demoteMultAppTree r (MultAppCaseSolo q grade mult mp prod arm) = case demoteLen r of
    Refl -> MultAppCaseSolo q grade mult mp (demoteMultAppTree r prod) (demoteMultAppTree r arm)
demoteMultAppTree r (MultAppMatchCase grade scrut m u) = MultAppMatchCase grade (demoteMultAppTree r scrut) (demoteMultAppTree r m) (demoteMultAppTree r u)
demoteMultAppTree r (MultAppLitCase p grade scrut arms) = MultAppLitCase p grade (demoteMultAppTree r scrut) (demoteMultLitArms r arms)
demoteMultAppTree r (MultAppOrdCase q grade d cs ts hr kq mp ld scrut arms) = case demoteLen r of
    Refl -> MultAppOrdCase q grade d cs ts hr (demoteKind r kq) mp ld (demoteMultAppTree r scrut) (demoteMultOrdArms r arms)
demoteMultAppTree r (MultAppRetainedCase q grade d cs ts kq mp ld scrut arms) = case demoteLen r of
    Refl -> MultAppRetainedCase q grade d cs ts (demoteKind r kq) mp ld (demoteMultAppTree r scrut) (demoteMultRetainedArms r arms)
demoteMultAppTree r (MultAppLet p grade dom res kp mp rhs body su ok) = case demoteLen r of
    Refl -> MultAppLet p grade dom res (demoteKind r kp) mp (demoteMultAppTree r rhs) (demoteMultAppTree (DRSame r) body) su ok
demoteMultAppTree r (MultAppFix a body) = MultAppFix a (demoteMultAppTree (DRSame r) body)
demoteMultAppTree r (MultAppAbsurd co ap bf sl) = MultAppAbsurd (demoteCo r co) ap bf (demoteSameLen r sl)
demoteMultAppTree r (MultAppCast co body) = MultAppCast (demoteCo r co) (demoteMultAppTree r body)
demoteMultAppTree r (MultAppCastR rco body) = MultAppCastR (demoteRCo r rco) (demoteMultAppTree r body)
demoteMultAppTree r (MultAppSubMult sc body) = MultAppSubMult (demoteSubMult r sc) (demoteMultAppTree r body)

-- ---------------------------------------------------------------------------
-- 3. Retained call-by-need beta and MultAppTree allocation helpers
-- ---------------------------------------------------------------------------

-- | The same annotation and binder depth determine the same grade.
multOfTyUniqueLocal :: MultOfTy depth mp p -> MultOfTy depth mp q -> p :~: q
multOfTyUniqueLocal MOOne MOOne = Refl
multOfTyUniqueLocal MOMany MOMany = Refl
multOfTyUniqueLocal MOVar MOVar = Refl
multOfTyUniqueLocal (MOMul p q) (MOMul p' q') = case multOfTyUniqueLocal p p' of
    Refl -> case multOfTyUniqueLocal q q' of Refl -> Refl

-- | Instantiating a fresh type at index zero yields its lowered form.
instFreshEq :: foreach (b :: Ty) (arg :: Expr) -> FreshTy Zero b -> instTm b arg :~: lowerTy b
instFreshEq b arg fresh = case lowerFresh b fresh of
    Refl -> substShiftTy Zero (termRepl arg) (lowerTy b)

{- | Allocate a retained beta argument as an unevaluated 'ELet' for any
retained visibility whenever the codomain does not mention index zero.
-}
preserveNeedRetainedBeta ::
    forall sig g mode vis mp dom body u0 db da.
    foreach (pm :: Mult) (b :: Ty) (arg :: Expr) ->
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
    LiveNeedStep sig g (EApp (ELamR mode vis mp dom body) arg) (ELet mp dom arg body) (instTm b arg) (addCtx db (scaleCtx pm da))
preserveNeedRetainedBeta pm b arg kmp kdom bodyTy argTy grade bodyUse su argUse fresh index =
    case instFreshEq b arg fresh of
        Refl ->
            let letUse = TUOLet (Is pm) grade argUse (demoteUsage DRHere bodyUse) su (letIndexToTermVarOk grade index)
             in case sameLenR (typedUsageLen letUse) of
                    Is bound ->
                        LiveNeedStep
                            (TyLet kmp kdom argTy (demoteTy DRHere bodyTy) fresh index)
                            letUse
                            (subCtxRefl bound)
                            NBeta

{- | Allocate a retained beta redex directly from packed typing and
'MultAppTree' derivations across all four retained visibilities when the
codomain does not mention index zero.
-}
preserveNeedRetainedBetaPacked ::
    forall a delta.
    foreach (sig :: Sig) (g :: List Entry) (mode :: TermMode) (vis :: RetVis) (mp :: Ty) (dom :: Ty) (body :: Expr) (arg :: Expr) ->
    HasType sig g (EApp (ELamR mode vis mp dom body) arg) a ->
    MultAppTree sig g (EApp (ELamR mode vis mp dom body) arg) a delta ->
    LetIndexOk mp body ->
    Maybe
        ( Tuple2
            (LiveNeedStep sig g (EApp (ELamR mode vis mp dom body) arg) (ELet mp dom arg body) a delta)
            (MultAppTree sig g (ELet mp dom arg body) a delta)
        )
preserveNeedRetainedBetaPacked sig g mode vis mp dom body _ (TyApp (TyLamR kmp kdom _ bodyTy) argTy) (MultAppNode _ pm _ grade (MultAppLamR _ _ _ r kp binderGrade bodyTree su) argTree) index =
    case typeOfD sig (ERet dom : g) body bodyTy of
        Is b -> case (retFunView mode vis mp dom b, retFunView mode vis mp dom r) of
            (RequiredUnused freshB, RequiredUnused _) -> case multOfTyUniqueLocal grade binderGrade of
                Refl ->
                    let letTree = MultAppLet mp pm dom r kp grade argTree (demoteMultAppTree DRHere bodyTree) su index
                        letUse = multTreeUsage letTree
                     in case sameLenR (typedUsageLen letUse) of
                            Is bound ->
                                Just
                                    ( LiveNeedStep
                                        (TyLet kmp kdom argTy (demoteTy DRHere bodyTy) freshB index)
                                        letUse
                                        (subCtxRefl bound)
                                        NBeta
                                    , letTree
                                    )
preserveNeedRetainedBetaPacked sig g mode vis mp dom body arg (TyAppR (TyLamR kmp kdom _ bodyTy) argTy) (MultAppRetained _ pm _ _ grade (MultAppLamR _ _ _ r kp binderGrade bodyTree su) argTree) index =
    case typeOfD sig (ERet dom : g) body bodyTy of
        Is b -> case (retFunView mode vis mp dom b, retFunView mode vis mp dom r) of
            (KeptRetained, KeptRetained) -> case (freshDecisionTy Zero b, freshDecisionTy Zero r) of
                (ProvenFresh freshB, ProvenFresh freshR) ->
                    case (instFreshEq b arg freshB, instFreshEq r arg freshR, multOfTyUniqueLocal grade binderGrade) of
                        (Refl, Refl, Refl) ->
                            let letTree = MultAppLet mp pm dom r kp grade argTree (demoteMultAppTree DRHere bodyTree) su index
                                letUse = multTreeUsage letTree
                             in case sameLenR (typedUsageLen letUse) of
                                    Is bound ->
                                        Just
                                            ( LiveNeedStep
                                                (TyLet kmp kdom argTy (demoteTy DRHere bodyTy) freshB index)
                                                letUse
                                                (subCtxRefl bound)
                                                NBeta
                                            , letTree
                                            )
                _ -> Nothing
preserveNeedRetainedBetaPacked _ _ _ _ _ _ _ _ _ _ _ = Nothing

-- | Retained call-by-need beta preserving both 'LiveNeedStep' and 'MultAppTree'.
preserveNeedRetainedBetaTree ::
    forall sig g mode vis mp dom b body arg pm u0 db da.
    foreach (mp :: Ty) (pm :: Mult) (dom :: Ty) (b :: Ty) (arg :: Expr) ->
    HasKind sig g mp (KVal TMultiplicity) ->
    HasKind sig g dom KType ->
    HasType sig (ERet dom : g) body b ->
    HasType sig g arg dom ->
    MultOfTy (lenCtx g) mp pm ->
    MultAppTree sig (ERet dom : g) body b (u0 : db) ->
    SubUsage u0 (UMult pm) ->
    MultAppTree sig g arg dom da ->
    FreshTy Zero b ->
    LetIndexOk mp body ->
    Tuple2
        (LiveNeedStep sig g (EApp (ELamR mode vis mp dom body) arg) (ELet mp dom arg body) (instTm b arg) (addCtx db (scaleCtx pm da)))
        (MultAppTree sig g (ELet mp dom arg body) (instTm b arg) (addCtx db (scaleCtx pm da)))
preserveNeedRetainedBetaTree mp pm dom b arg kmp kdom bodyTy argTy grade bodyTree su argTree fresh index =
    case instFreshEq b arg fresh of
        Refl ->
            ( preserveNeedRetainedBeta pm b arg kmp kdom bodyTy argTy grade (multTreeUsage bodyTree) su (multTreeUsage argTree) fresh index
            , MultAppLet mp pm dom b kmp grade argTree (demoteMultAppTree DRHere bodyTree) su index
            )

-- | Ordinary call-by-need beta preserving both 'LiveNeedStep' and 'MultAppTree'.
preserveNeedBetaTree ::
    forall sig g mode mp dom b body arg pm u0 db da.
    foreach (mp :: Ty) (pm :: Mult) (dom :: Ty) (b :: Ty) ->
    HasKind sig g mp (KVal TMultiplicity) ->
    HasKind sig g dom KType ->
    HasType sig (ETerm dom : g) body b ->
    HasType sig g arg dom ->
    MultOfTy (lenCtx g) mp pm ->
    MultAppTree sig (ETerm dom : g) body b (u0 : db) ->
    SubUsage u0 (UMult pm) ->
    MultAppTree sig g arg dom da ->
    FreshTy Zero b ->
    LetIndexOk mp body ->
    Tuple2
        (LiveNeedStep sig g (EApp (ELam mode mp dom body) arg) (ELet mp dom arg body) (lowerTy b) (addCtx db (scaleCtx pm da)))
        (MultAppTree sig g (ELet mp dom arg body) (lowerTy b) (addCtx db (scaleCtx pm da)))
preserveNeedBetaTree mp pm dom b kmp kdom bodyTy argTy grade bodyTree su argTree fresh index =
    let letUse = TUOLet (Is pm) grade (multTreeUsage argTree) (multTreeUsage bodyTree) su (letIndexToTermVarOk grade index)
     in case sameLenR (typedUsageLen letUse) of
            Is bound ->
                ( LiveNeedStep (TyLet kmp kdom argTy bodyTy fresh index) letUse (subCtxRefl bound) NBeta
                , MultAppLet mp pm dom b kmp grade argTree bodyTree su index
                )

-- | Fixpoint allocation preserving both 'LiveNeedStep' and 'MultAppTree'.
preserveNeedFixTree ::
    forall sig g a body u0 de.
    foreach (a :: Ty) ->
    HasKind sig g a KType ->
    HasType sig (ETerm a : g) body (shiftTy Zero a) ->
    MultAppTree sig (ETerm a : g) body (shiftTy Zero a) (u0 : de) ->
    Tuple2
        (LiveNeedStep sig g (EFix a body) (ELet TMultMany a (EFix a body) body) a (scaleCtx MMany de))
        (MultAppTree sig g (ELet TMultMany a (EFix a body) body) a (addCtx de (scaleCtx MMany (scaleCtx MMany de))))
preserveNeedFixTree a ka bodyTy bodyTree =
    case liftAppLowerShift a of
        Refl ->
            ( preserveNeedFix a (TyFix ka bodyTy) (TUOFix (multTreeUsage bodyTree))
            , case typedUsageLen (multTreeUsage bodyTree) of
                SameLenCons _ uHead _ ->
                    MultAppLet TMultMany MMany a (shiftTy Zero a) KMultMany MOMany (MultAppFix a bodyTree) bodyTree (subUsageManyLocal uHead) LetIndexMany
            )
  where
    subUsageManyLocal :: foreach (u :: Usage) -> SubUsage u (UMult MMany)
    subUsageManyLocal UBot = SUBot
    subUsageManyLocal UZero = SUZeroMany LM.SMRefl
    subUsageManyLocal (UMult _) = SUMult SMMany

-- ---------------------------------------------------------------------------
-- 4. Direct constructor and matchability case wrappers
-- ---------------------------------------------------------------------------

-- | Extract vanilla or GADT retained telescope evidence from 'AltsROk' at constructor position @i@.
lookupRetainedCon ::
    Lookup cs i (MkCon slots) ->
    AltsROk sig g q alts cs ts idx d j r ->
    Lookup alts i arm ->
    RetainedConSlots slots
lookupRetainedCon LHere (AltsRCons fo _ _ _) LHere = IsFieldsOf fo
lookupRetainedCon (LThere c) (AltsRCons _ _ _ rest) (LThere a) = lookupRetainedCon c rest a
lookupRetainedCon LHere (AltsRConsGadt grs _ _ _) LHere = IsGadtRetSlots grs
lookupRetainedCon (LThere c) (AltsRConsGadt _ _ _ rest) (LThere a) = lookupRetainedCon c rest a

-- | Existential wrapper around vanilla 'FieldsOf' or GADT 'NonVanillaRetSlots'.
type RetainedConSlots :: List Slot -> Type
data RetainedConSlots slots where
    IsFieldsOf :: FieldsOf slots mpis fs -> RetainedConSlots slots
    IsGadtRetSlots :: NonVanillaRetSlots slots -> RetainedConSlots slots

-- | A value-field-only telescope carries no existential types or coercion slots.
fieldsOfNoErased ::
    FieldsOf slots mpis fs ->
    SlotsOk sig g slots xs kos es env ->
    Tuple2 (xs :~: []) (kos :~: [])
fieldsOfNoErased FieldsOfNil SlotsNil = (Refl, Refl)
fieldsOfNoErased (FieldsOfCons fo) (SlotsField _ _ rest) = fieldsOfNoErased fo rest

-- | Select the branch target of a matchability case.
matchFlagTarget :: MatchFlag -> Expr -> Expr -> Expr
matchFlagTarget Matchable m _ = m
matchFlagTarget Unmatchable _ u = u

-- | Injectivity witness for 'tConApp'.
type ConAppEq :: Nat -> List Ty -> Nat -> List Ty -> Type
data ConAppEq d1 ts1 d2 ts2 where
    ConAppEq :: ConAppEq d ts d ts

-- | 'tConSpineAcc' on 'applyTyArgs' driven by 'KArgs'.
tConSpineAccKArgs ::
    forall sig g f ts ks env acc.
    KArgs sig g ts ks env ->
    tConSpineAcc (applyTyArgs f ts) acc :~: tConSpineAcc f (appendTys ts acc)
tConSpineAccKArgs KArgsNil = Refl
tConSpineAccKArgs (KArgsCons (_ :: HasKind sig g t kt) rest) =
    tConSpineAccKArgs @_ @_ @(TApp f t) @_ @_ @_ @acc rest

-- | Right identity of 'appendTys' driven by 'KArgs'.
appendTysNilKArgs ::
    forall sig g ts ks env.
    KArgs sig g ts ks env ->
    appendTys ts [] :~: ts
appendTysNilKArgs KArgsNil = Refl
appendTysNilKArgs (KArgsCons _ rest) = case appendTysNilKArgs rest of Refl -> Refl

-- | Injectivity of 'tConApp' driven by 'LookupAlg' and 'KArgs'.
tConAppInjKArgs ::
    forall sig g d1 ts1 d2 ks2 cs2 ts2 env2.
    foreach (d1 :: Nat) (ts1 :: List Ty) ->
    LookupAlg sig d2 ks2 cs2 ->
    KArgs sig g ts2 ks2 env2 ->
    tConApp d1 ts1 :~: tConApp d2 ts2 ->
    ConAppEq d1 ts1 d2 ts2
tConAppInjKArgs d1 ts1 _ ka2 eq = case tConSpineConApp d1 ts1 of
    Refl -> case tConSpineAccKArgs @_ @_ @(TCon d2) @_ @_ @_ @[] ka2 of
        Refl -> case appendTysNilKArgs ka2 of
            Refl -> case eq of
                Refl -> ConAppEq

-- | Injectivity of 'tConApp' from retained heads and argument lists.
tConAppInj ::
    foreach (d1 :: Nat) (ts1 :: List Ty) (d2 :: Nat) (ts2 :: List Ty) ->
    tConApp d1 ts1 :~: tConApp d2 ts2 ->
    ConAppEq d1 ts1 d2 ts2
tConAppInj d1 ts1 d2 ts2 eq = case (tConSpineConApp d1 ts1, tConSpineConApp d2 ts2, eq) of
    (Refl, Refl, Refl) -> ConAppEq

{- | Select and apply an ordinary constructor case arm across all six slot kinds
directly from packed typing and 'MultAppTree' derivations.
-}
preserveNeedCase ::
    forall bound arm.
    foreach (sig :: Sig) (g :: List Entry) (q :: Ty) (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (r :: Ty) (alts :: List Expr) ->
    HasType sig g (ECase q (ECon d i ts ord xs kos es) r alts) r ->
    MultAppTree sig g (ECase q (ECon d i ts ord xs kos es) r alts) r bound ->
    FieldsReady ELit ord es ->
    Lookup alts i arm ->
    LiveNeedStep sig g (ECase q (ECon d i ts ord xs kos es) r alts) (applyOrd ord arm xs kos es) r bound
preserveNeedCase sig g q d _ ts _ xs kos es r alts (TyCase _ (TyCon ldCon lcCon _ slotsTy) ldCase kaCase (RuntimeType _ kr) altsTy) (MultAppOrdCase _ m dUse _ tsUse hrU _ grade ldUse (MultAppCon ldConUse lcConUse slotsTree) armsTree) ready arm =
    case (tConAppInjKArgs d ts ldCase kaCase Refl, tConAppInj d ts dUse tsUse Refl, kindOfD sig g r kr) of
        (ConAppEq, ConAppEq, Is (KTy KClassSort hrT)) ->
            case (lookupAlgUnique ldCase ldCon, lookupAlgUnique ldCase ldUse, lookupAlgUnique ldCase ldConUse) of
                (AlgEq Refl Refl, AlgEq Refl Refl, AlgEq Refl Refl) ->
                    case lookupUnique lcCon lcConUse of
                        Refl -> case algConsVal sig ldCase of
                            Is cs -> case lookupVal cs lcCon of
                                Is (MkCon slots) ->
                                    preserveNeedCaseSlotsH sig m q ts slots xs kos es hrT hrU r alts grade ldCase kaCase lcCon arm ready slotsTy (multSlotsUsage slotsTree) altsTy (multOrdArmsUsage armsTree)
preserveNeedCase _ _ _ _ _ _ _ _ _ _ _ _ _ (MultAppOrdCase _ _ _ _ _ _ _ _ _ (MultAppLeaf (ErasedBetaBase b) _) _) _ _ = case b of {}
preserveNeedCase _ _ _ _ _ _ _ _ _ _ _ _ _ (MultAppLeaf (ErasedBetaBase b) _) _ _ = case b of {}

{- | Select and apply a retained constructor case arm directly from packed
typing and 'MultAppTree' derivations.
-}
preserveNeedCaseR ::
    forall bound arm.
    foreach (sig :: Sig) (g :: List Entry) (q :: Ty) (idx :: Ty) (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    HasType sig g (ECaseR q idx (ECon d i ts ord xs kos es) co r alts) r ->
    MultAppTree sig g (ECaseR q idx (ECon d i ts ord xs kos es) co r alts) r bound ->
    Lookup alts i arm ->
    LiveNeedStep sig g (ECaseR q idx (ECon d i ts ord xs kos es) co r alts) (ECoApp (applyOrd ord arm xs kos es) co) r bound
preserveNeedCaseR sig _ q idx d i ts _ xs kos es co r alts (TyCaseR _ (TyCon ldCon lcCon _ slotsTy) _ link ldCase kaCase _ altsTy) (MultAppRetainedCase _ m dUse _ tsUse _ grade ldUse (MultAppCon ldConUse lcConUse slotsTree) armsTree) arm =
    case (tConAppInjKArgs d ts ldCase kaCase Refl, tConAppInj d ts dUse tsUse Refl) of
        (ConAppEq, ConAppEq) ->
            case (lookupAlgUnique ldCase ldCon, lookupAlgUnique ldCase ldUse, lookupAlgUnique ldCase ldConUse) of
                (AlgEq Refl Refl, AlgEq Refl Refl, AlgEq Refl Refl) ->
                    case lookupUnique lcCon lcConUse of
                        Refl -> case algConsVal sig ldCase of
                            Is cs -> case lookupVal cs lcCon of
                                Is (MkCon slots) -> case lookupRetainedCon lcCon altsTy arm of
                                    IsFieldsOf fo -> case fieldsOfNoErased fo slotsTy of
                                        (Refl, Refl) -> case fieldsOfAllTagTm fo slotsTy of
                                            Refl ->
                                                preserveNeedCaseRFields sig m q d i ts slots es idx co r alts grade ldCase kaCase lcCon arm slotsTy (multSlotsUsage slotsTree) link altsTy (multRetainedArmsUsage armsTree)
                                    IsGadtRetSlots grs ->
                                        preserveNeedCaseRGadt sig m q d i ts slots xs kos es idx co r alts grade ldCase kaCase lcCon arm grs slotsTy (multSlotsUsage slotsTree) link altsTy (multRetainedArmsUsage armsTree)
preserveNeedCaseR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (MultAppRetainedCase _ _ _ _ _ _ _ _ (MultAppLeaf (ErasedBetaBase b) _) _) _ = case b of {}
preserveNeedCaseR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (MultAppLeaf (ErasedBetaBase b) _) _ = case b of {}

-- | Select either matchability case arm directly from packed typing and usage derivations.
preserveNeedCaseMatch ::
    forall r bound.
    foreach (sig :: Sig) (g :: List Entry) (flag :: MatchFlag) (m :: Expr) (u :: Expr) ->
    HasType sig g (ECaseMatch (EMatch flag) r m u) r ->
    TypedUsageOk sig g (ECaseMatch (EMatch flag) r m u) r bound ->
    LiveNeedStep sig g (ECaseMatch (EMatch flag) r m u) (matchFlagTarget flag m u) r bound
preserveNeedCaseMatch _ g Matchable _ _ (TyCaseMatch TyMatch _ mTy _) (TUOCaseMatch (Is q) (TUOMatch _) mUse uUse) =
    preserveNeedCaseMatchM g q mTy mUse uUse
preserveNeedCaseMatch _ g Unmatchable _ _ (TyCaseMatch TyMatch _ _ uTy) (TUOCaseMatch (Is q) (TUOMatch _) mUse uUse) =
    preserveNeedCaseMatchU g q uTy mUse uUse

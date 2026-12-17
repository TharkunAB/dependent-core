{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | General structural strengthening for the second kernel (Eisenberg's thesis,
Appendix C, Lemma C.11, parts 1 to 7).

Drops any unused binder @h@ at position @c@ witnessed by @Insert c h g g'@ —
including irrelevant type binders ('EType'), nominal and representational
coercion binders ('ECoer', 'ECoerR'), and unboxed term binders — without
requiring inhabitation of @h@.

Both shifted-syntax forms (@*StrengthenShift@ / @*StrengthenShiftEq@) and
freshness-based forms (@*Strengthen@ using "DHCore.Dep.Fresh") are exported.
-}
module DHCore.Dep.AppendixC.Strengthen (
    StrengthenKind (..),
    StrengthenKCo (..),
    StrengthenCo (..),
    StrengthenCoArgs (..),
    StrengthenRCo (..),
    StrengthenRCoList (..),
    StrengthenRCoArgs (..),
    StrengthenSubMult (..),
    StrengthenSizeOrd (..),
    StrengthenSizeSub (..),
    StrengthenTy (..),
    StrengthenRuntime (..),
    wfKindStrengthenShift (..),
    kindStrengthenShift (..),
    kindStrengthenShiftEq (..),
    kargsStrengthenShift (..),
    kfieldsStrengthenShift (..),
    krepTysStrengthenShift (..),
    kutupleTysStrengthenShift (..),
    matchHeadsStrengthenShift (..),
    kcoStrengthenShift (..),
    coStrengthenShift (..),
    coStrengthenShiftEq (..),
    coArgsStrengthenShift (..),
    rcoStrengthenShift (..),
    rcoStrengthenShiftEq (..),
    rcoListStrengthenShift (..),
    rcoArgsStrengthenShift (..),
    subMultStrengthenShift (..),
    subMultStrengthenShiftEq (..),
    sizeOrdStrengthenShift (..),
    sizeOrdStrengthenShiftEq (..),
    sizeSubStrengthenShift (..),
    sizeSubStrengthenShiftEq (..),
    tyStrengthenShift (..),
    tyStrengthenShiftEq (..),
    utupleExprsStrengthenShift (..),
    usumAltsStrengthenShift (..),
    altsStrengthenShift (..),
    altsRStrengthenShift (..),
    slotsOkStrengthenShift (..),
    slotsOkStrengthenShiftEnv (..),
    runtimeStrengthenShift (..),
    litBranchesStrengthenShift (..),
    wfEntryStrengthenShift (..),
    wfCtxStrengthen (..),
    StrengthenedWfKind (..),
    StrengthenedKind (..),
    StrengthenedCo (..),
    StrengthenedRCo (..),
    StrengthenedTy (..),
    StrengthenedStep (..),
    wfKindStrengthen (..),
    kindStrengthen (..),
    coStrengthen (..),
    rcoStrengthen (..),
    tyStrengthen (..),
    stepStrengthen (..),
    StrengthenStep (..),
    StrengthenSteps (..),
    WitnessStr (..),
    valueStrengthenShift (..),
    castRValStrengthenShift (..),
    witnessStrengthenShift (..),
    stepStrengthenShift (..),
    stepStrengthenShiftEq (..),
    stepsToStrengthenShift (..),
    stepsToStrengthenShiftEq (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.AlmostDevoid (devoidKUnshift, devoidUnshift)
import DHCore.Dep.AppendixC.Strengthen.Syntax (
    FunViewUnshift (..),
    InstSlotAtShiftInv (..),
    LookupShiftEInv (..),
    LookupShiftTyInv (..),
    LookupStr (..),
    ShiftConSpineInv (..),
    ShiftOneSwap (..),
    ShiftTwoSwap (..),
    apartStrengthen,
    dummyRepl,
    freshZeroUnshift,
    funViewUnshift,
    instSlotAtShiftInv,
    lamValueUnshift,
    lookupShiftEInv,
    lookupShiftTyInv,
    lookupStrengthen,
    readyUnshift,
    rigidHeadUnshift,
    sameHigherKindUnshift,
    sameKindTagUnshift,
    selectedStrengthen,
    shiftEInj,
    shiftKindInj,
    shiftOneSwap,
    shiftSubMultCoInj,
    shiftSubstFreshCo,
    shiftSubstFreshE,
    shiftSubstFreshK,
    shiftSubstFreshRCo,
    shiftSubstFreshSubMultCo,
    shiftSubstFreshTy,
    shiftTConSpineCastInv,
    shiftTConSpineInv,
    shiftTwoSwap,
    shiftTyInj,
    shiftTysInj,
    typeRetKindUnshift,
    unshiftE,
    unshiftTy,
 )
import DHCore.Dep.Context (
    Insert (..),
    Is (..),
    Is2 (..),
    algKinds,
    conPartsKArgs,
    fieldsMultsVal,
    fieldsVal,
    insertRel,
    lookupVal,
    slotVal,
    tConSpineConApp,
    tConSpineSound,
 )
import DHCore.Dep.Ends (
    allFreshPlan (..),
    applyOrd (..),
    conPushTy (..),
    kpushEs (..),
    kpushKos (..),
    kpushParams (..),
    kpushXs (..),
    planMatchesArgsShift,
    pushCloseCoEs (..),
    pushCloseCoKos (..),
    pushCloseCoXs (..),
    pushEsOrdR (..),
    pushKosOrdR (..),
    pushSizeSubEs (..),
    pushSizeSubKos (..),
    pushXsOrdR (..),
 )
import DHCore.Dep.Erase (eraseShiftTys, eraseTys (..))
import DHCore.Dep.Family.Equation (FamilyRule (..), executableRules (..), patternArgs (..))
import DHCore.Dep.Fresh (FreshCo, FreshE, FreshK, FreshRCo, FreshSubMultCo, FreshTy, LetIndexOk (..), letIndexSubst)
import DHCore.Dep.Lemmas (
    isAtomSizeSubShift,
    needsEvalSizeSubShift,
    shiftAppendTys,
    shiftCloseCoBodyTy,
    shiftCloseCoInftyTy,
    shiftInstK,
    shiftInstTy,
    shiftShiftTy,
    shiftShiftTys,
    shiftTConApp,
    substShiftE,
    substShiftSubMultCo,
    substShiftTy,
 )
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..))
import DHCore.Dep.Params (shiftParamsDK, shiftParamsDTy, shiftParamsKindU, shiftParamsListU, shiftParamsU, shiftShiftArgs, shiftTyArgs)
import DHCore.Dep.Prim (PrimLit (LInt), PrimTy (..), litType (..))
import DHCore.Dep.Prim.IntAdd (addMachineInt (..))
import DHCore.Dep.Prim.Ops (evalPrimOp1Lit (..), evalPrimOp2Lit (..), primOp1ArgTy (..), primOp1ResTy (..), primOp2Arg1Ty (..), primOp2Arg2Ty (..), primOp2ResTy (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Retained (mkRetFun (..), shiftRetFun)
import DHCore.Dep.Sig (
    AlgDecl (..),
    Con (..),
    Decl (..),
    Eqn (..),
    Lookup (..),
    LookupAlg (..),
    MultProd (..),
    Slot (..),
    galtRTy (..),
    galtTyH (..),
    shiftFieldPis (..),
    shiftSlotPis (..),
    slotOrder (..),
 )
import DHCore.Dep.Step (
    CastRValue (..),
    DelayValue (..),
    FunSubMult (..),
    LamValue (..),
    PackedWitness (..),
    PrimFieldReduction (..),
    Step (..),
    StepsTo,
    Value (..),
    pushedParts (..),
    stepTarget,
    stepUnique,
 )
import DHCore.Dep.StepLemmas (
    funSubMultSubst,
    lenTysShift,
    shiftAllDRight,
    shiftApplyTyArgs,
    shiftCall,
    shiftCallE,
    shiftCoArrRight,
    shiftCoLamBody,
    shiftCohRepl,
    shiftDummyArgs,
    shiftFixBody,
    shiftKCoFunRight,
    shiftKFunRight,
    shiftLamBody,
    shiftPackInst,
    shiftPackWitness,
    shiftPiDRight,
    shiftPushEsOrdR,
    shiftPushKosOrdR,
    shiftPushXsOrdR,
    shiftReflect,
    shiftRevTys,
    shiftTLamBody,
    shiftUTupleAltTy,
    shiftUnreflect,
    shiftUnreflects,
    shiftWitnessInst,
 )
import DHCore.Dep.StrictFields (FieldStep (..))
import DHCore.Dep.Syntax (
    Arg (..),
    CloseCoSlot (..),
    CloseCoTarget (..),
    Co (..),
    Expr (..),
    KCo (..),
    KTyClass (..),
    Kind (..),
    LevityVal (..),
    MatchFlag (..),
    RArg (..),
    RCo (..),
    SizeOrdEv (..),
    SizeOrdRel (..),
    SizeSort (..),
    SizeSubEv (..),
    SlotTag,
    SortTyCon (..),
    SubMultCo (..),
    TermMode (..),
    Ty (..),
    VarianceDir (..),
    adjustAllBody (..),
    adjustCoLamBody (..),
    adjustFixBody (..),
    adjustFunBody (..),
    adjustLamBody (..),
    adjustPackWitness (..),
    adjustTLamBody (..),
    altTy (..),
    appendTys (..),
    applyArgs (..),
    caseTerm (..),
    castUTupleElems (..),
    closeCoBodyTy (..),
    closeCoInftyTy (..),
    coerRepl (..),
    cohEvidence (..),
    dummyArgs (..),
    instCo (..),
    instKindCo (..),
    instRCo (..),
    instSizeSubDelay (..),
    instTm (..),
    instTy (..),
    isAtomSizeSub (..),
    isAtomSubMult (..),
    kConstraintRep (..),
    kType (..),
    kTypeRep (..),
    kVal (..),
    lenTys (..),
    lowerTy (..),
    openPackArms (..),
    openPackBody (..),
    primRepTy (..),
    reflect (..),
    repRepl (..),
    retainedCaseTerm (..),
    revTys (..),
    shiftArgs (..),
    shiftCloseCoPlans (..),
    shiftCloseCoSlots (..),
    shiftCloseCoTarget (..),
    shiftCo (..),
    shiftCos (..),
    shiftE (..),
    shiftEs (..),
    shiftKCo (..),
    shiftKind (..),
    shiftRArgs (..),
    shiftRCo (..),
    shiftRCos (..),
    shiftRepl (..),
    shiftSizeOrd (..),
    shiftSizeSub (..),
    shiftSubMultCo (..),
    shiftTy (..),
    shiftTys (..),
    sizeOrdPred (..),
    sizeOrdRepl (..),
    sizeSortKind (..),
    sizeSubRepl (..),
    substCo (..),
    substE (..),
    substEs (..),
    substKind (..),
    substParams (..),
    substParamsD (..),
    substParamsKind (..),
    substParamsKindD (..),
    substParamsList (..),
    substRCo (..),
    substSubMultCo (..),
    substTy (..),
    tConApp (..),
    termRepl (..),
    tyArgs (..),
    typeHeadLifted (..),
    typeRepl (..),
    unitBody (..),
    unreflect (..),
    unreflects (..),
    utupleAltTy (..),
 )
import DHCore.Dep.Typing (
    AltsOkM (..),
    AltsROkM (..),
    CloseCoConsOk (..),
    CloseCoSlotsOk (..),
    CloseCoTargetOk (..),
    CoArgs (..),
    CoHas (..),
    Entry (..),
    EvalMode,
    FieldMultsOk (..),
    HasKind (..),
    HasTypeM (..),
    IsCloseCoVal (..),
    IsConcreteLev (..),
    IsConcreteRep (..),
    IsConcreteReps (..),
    IsRepIndexTy (..),
    IsSizeOrdPred (..),
    KArgs (..),
    KCoHas (..),
    KFields (..),
    KRepTys (..),
    KUTupleTys (..),
    LitBranchesM (..),
    MatchHeads (..),
    RCoArgs (..),
    RCoHas (..),
    RCoList (..),
    Role,
    RuntimeType (..),
    SameLenTys (..),
    Sig,
    SizeOrdHas (..),
    SizeSubHas (..),
    SlotMultsOk (..),
    SlotsOkM (..),
    SoloArmMult (..),
    SomeRuntimeType (..),
    SubMultHas (..),
    USumAltsOkM (..),
    UTupleExprsOkM (..),
    WfKind (..),
    WfKindValHead (..),
    WfResultKind (..),
    declKind (..),
    declParams (..),
    isCastShift (..),
    isConcreteRepSubst,
    isRepIndexTySubst,
    isSizeOrdPredSubst,
    relCtx (..),
    sameLenKindsShift,
    shiftEntry (..),
 )
import DHCore.Dep.Weaken (algConsVal, shiftAltTy, shiftGAltRTy, shiftGAltTyH, shiftPrimRepTy, shiftSizeOrdPred, shiftSizeSortKind, stepWk)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Outcome of strengthening a kinding derivation for @shiftTy c t@.
type StrengthenKind :: Sig -> Nat -> List Entry -> Ty -> Kind -> Type
data StrengthenKind sig c g t k' where
    StrengthenKind ::
        Is k ->
        k' :~: shiftKind c k ->
        HasKind sig g t k ->
        StrengthenKind sig c g t k'

-- | Outcome of strengthening a kind coercion derivation for @shiftKCo c kco@.
type StrengthenKCo :: Sig -> Nat -> List Entry -> KCo -> Kind -> Kind -> Type
data StrengthenKCo sig c g kco k1' k2' where
    StrengthenKCo ::
        Is k1 ->
        Is k2 ->
        k1' :~: shiftKind c k1 ->
        k2' :~: shiftKind c k2 ->
        KCoHas sig g kco k1 k2 ->
        StrengthenKCo sig c g kco k1' k2'

-- | Outcome of strengthening a nominal coercion derivation for @shiftCo c co@.
type StrengthenCo :: Sig -> Nat -> List Entry -> Co -> Ty -> Ty -> Type
data StrengthenCo sig c g co t1' t2' where
    StrengthenCo ::
        Is t1 ->
        Is t2 ->
        t1' :~: shiftTy c t1 ->
        t2' :~: shiftTy c t2 ->
        CoHas sig g co t1 t2 ->
        StrengthenCo sig c g co t1' t2'

-- | Outcome of strengthening a list of nominal coercions.
type StrengthenCoArgs :: Sig -> Nat -> List Entry -> List Co -> List Ty -> List Ty -> Type
data StrengthenCoArgs sig c g kos ts1' ts2' where
    StrengthenCoArgs ::
        Is ts1 ->
        Is ts2 ->
        ts1' :~: shiftTys c ts1 ->
        ts2' :~: shiftTys c ts2 ->
        CoArgs sig g kos ts1 ts2 ->
        StrengthenCoArgs sig c g kos ts1' ts2'

-- | Outcome of strengthening a representational coercion derivation for @shiftRCo c rco@.
type StrengthenRCo :: Sig -> Nat -> List Entry -> RCo -> Ty -> Ty -> Type
data StrengthenRCo sig c g rco t1' t2' where
    StrengthenRCo ::
        Is t1 ->
        Is t2 ->
        t1' :~: shiftTy c t1 ->
        t2' :~: shiftTy c t2 ->
        RCoHas sig g rco t1 t2 ->
        StrengthenRCo sig c g rco t1' t2'

-- | Outcome of strengthening a list of representational coercions.
type StrengthenRCoList :: Sig -> Nat -> List Entry -> List RCo -> List Ty -> List Ty -> Type
data StrengthenRCoList sig c g rcos ts1' ts2' where
    StrengthenRCoList ::
        Is ts1 ->
        Is ts2 ->
        ts1' :~: shiftTys c ts1 ->
        ts2' :~: shiftTys c ts2 ->
        RCoList sig g rcos ts1 ts2 ->
        StrengthenRCoList sig c g rcos ts1' ts2'

-- | Outcome of strengthening a list of role-tagged coercion arguments.
type StrengthenRCoArgs :: Sig -> Nat -> List Entry -> List RArg -> List Role -> List Ty -> List Ty -> Type
data StrengthenRCoArgs sig c g rargs rs ts1' ts2' where
    StrengthenRCoArgs ::
        Is ts1 ->
        Is ts2 ->
        ts1' :~: shiftTys c ts1 ->
        ts2' :~: shiftTys c ts2 ->
        RCoArgs sig g rargs rs ts1 ts2 ->
        StrengthenRCoArgs sig c g rargs rs ts1' ts2'

-- | Outcome of strengthening a directional sub-multiplicity coercion derivation for @shiftSubMultCo c sc@.
type StrengthenSubMult :: Sig -> Nat -> List Entry -> SubMultCo -> Ty -> Ty -> Type
data StrengthenSubMult sig c g sc t1' t2' where
    StrengthenSubMult ::
        Is t1 ->
        Is t2 ->
        t1' :~: shiftTy c t1 ->
        t2' :~: shiftTy c t2 ->
        SubMultHas sig g sc t1 t2 ->
        StrengthenSubMult sig c g sc t1' t2'

-- | Outcome of strengthening a size-order evidence derivation for @shiftSizeOrd c ev@.
type StrengthenSizeOrd :: Sig -> Nat -> List Entry -> SizeOrdEv -> Ty -> Type
data StrengthenSizeOrd sig c g ev p' where
    StrengthenSizeOrd ::
        Is p ->
        p' :~: shiftTy c p ->
        SizeOrdHas sig g ev p ->
        StrengthenSizeOrd sig c g ev p'

-- | Outcome of strengthening a size-subtyping evidence derivation for @shiftSizeSub c sc@.
type StrengthenSizeSub :: Sig -> Nat -> List Entry -> SizeSubEv -> Ty -> Ty -> Type
data StrengthenSizeSub sig c g sc a' b' where
    StrengthenSizeSub ::
        Is a ->
        Is b ->
        a' :~: shiftTy c a ->
        b' :~: shiftTy c b ->
        SizeSubHas sig g sc a b ->
        StrengthenSizeSub sig c g sc a' b'

-- | Unshift 'IsSizeOrdPred' past 'shiftTy'.
isSizeOrdPredUnshift :: foreach (c :: Nat) (p :: Ty) -> IsSizeOrdPred (shiftTy c p) -> IsSizeOrdPred p
isSizeOrdPredUnshift _ (TSizeLt _ _ _) ISOPLt = ISOPLt
isSizeOrdPredUnshift _ (TSizeLe _ _ _) ISOPLe = ISOPLe

-- | Unshift 'IsConcreteLev' past 'shiftTy'.
isConcreteLevUnshift :: foreach (c :: Nat) (l :: Ty) -> IsConcreteLev (shiftTy c l) -> IsConcreteLev l
isConcreteLevUnshift _ (TLevVal _) ICLev = ICLev

-- | Unshift 'IsConcreteRep' past 'shiftTy'.
isConcreteRepUnshift :: foreach (c :: Nat) (r :: Ty) -> IsConcreteRep (shiftTy c r) -> IsConcreteRep r
isConcreteRepUnshift c (TRepBoxed l) (ICRBoxed cl) = ICRBoxed (isConcreteLevUnshift c l cl)
isConcreteRepUnshift _ (TRepScalar _) ICRScalar = ICRScalar
isConcreteRepUnshift c (TRepTuple rs) (ICRTuple crs) = ICRTuple (isConcreteRepsUnshift c rs crs)
isConcreteRepUnshift c (TRepSum rs) (ICRSum crs) = ICRSum (isConcreteRepsUnshift c rs crs)

-- | Unshift 'IsConcreteReps' past 'shiftTys'.
isConcreteRepsUnshift :: foreach (c :: Nat) (rs :: List Ty) -> IsConcreteReps (shiftTys c rs) -> IsConcreteReps rs
isConcreteRepsUnshift _ [] ICRsNil = ICRsNil
isConcreteRepsUnshift c (r : rs) (ICRsCons cr crs) = ICRsCons (isConcreteRepUnshift c r cr) (isConcreteRepsUnshift c rs crs)

-- | Unshift 'IsRepIndexTy' past 'shiftTy'.
isRepIndexTyUnshift :: foreach (c :: Nat) (t :: Ty) -> IsRepIndexTy (shiftTy c t) -> IsRepIndexTy t
isRepIndexTyUnshift _ (TLevVal _) IRILevVal = IRILevVal
isRepIndexTyUnshift _ (TRepBoxed _) IRIRepBoxed = IRIRepBoxed
isRepIndexTyUnshift _ (TRepScalar _) IRIRepScalar = IRIRepScalar
isRepIndexTyUnshift _ (TRepTuple _) IRIRepTuple = IRIRepTuple
isRepIndexTyUnshift _ (TRepSum _) IRIRepSum = IRIRepSum

-- | Unshift 'SameLenTys' past 'shiftTys'.
sameLenTysUnshift :: foreach (c :: Nat) (ts1 :: List Ty) (ts2 :: List Ty) -> SameLenTys (shiftTys c ts1) (shiftTys c ts2) -> SameLenTys ts1 ts2
sameLenTysUnshift _ [] [] SLTNil = SLTNil
sameLenTysUnshift c (_ : ts1) (_ : ts2) (SLTCons rest) = SLTCons (sameLenTysUnshift c ts1 ts2 rest)

-- | Match a shifted kind equality against @sizeSortKind s@.
expectKSizeSort :: foreach (c :: Nat) (s :: SizeSort) (k :: Kind) -> sizeSortKind s :~: shiftKind c k -> k :~: sizeSortKind s
expectKSizeSort c SortSize k eq = case shiftKindInj c (kVal TSize) k eq of Refl -> Refl
expectKSizeSort c SortExtSize k eq = case shiftKindInj c (kVal TExtSize) k eq of Refl -> Refl

-- | Outcome of strengthening a typing derivation for @shiftE c e@.
type StrengthenTy :: EvalMode -> Sig -> Nat -> List Entry -> Expr -> Ty -> Type
data StrengthenTy m sig c g e a' where
    StrengthenTy ::
        Is a ->
        a' :~: shiftTy c a ->
        HasTypeM m sig g e a ->
        StrengthenTy m sig c g e a'

-- | Outcome of strengthening a 'RuntimeType' derivation for @shiftTy c t@.
type StrengthenRuntime :: Sig -> Nat -> List Entry -> Ty -> Ty -> Type
data StrengthenRuntime sig c g t h' where
    StrengthenRuntime ::
        Is s ->
        Is rep ->
        h' :~: shiftTy c (TTypeHead s rep) ->
        RuntimeType sig g (TTypeHead s rep) t ->
        StrengthenRuntime sig c g t h'

-- | Lemma C.11 (shifted kind well-formedness): strengthen 'WfKind' past 'Insert'.
wfKindStrengthenShift ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (k :: Kind) ->
    Insert c en g g' ->
    WfKind sig g' (shiftKind c k) ->
    WfKind sig g k
wfKindStrengthenShift sig c g (KTy KClassSort h) ins wk = case wk of
    WfKTypeHead kr -> case unshiftTy c h Refl of
        Refl -> case h of
            TTypeHead _ r -> case kindStrengthenShift sig c g r ins kr of
                StrengthenKind (Is krk) eqr kr0 -> case expectKRep c krk eqr of
                    Refl -> WfKTypeHead kr0
wfKindStrengthenShift sig c g (KTy (KClassVal h) a) ins wk = case wk of
    WfKTy kr ka -> case unshiftTy c h Refl of
        Refl -> case h of
            TTypeHead s r -> case kindStrengthenShift sig c g r ins kr of
                StrengthenKind (Is krk) eqr kr0 -> case expectKRep c krk eqr of
                    Refl -> case kindStrengthenShift sig c g a ins ka of
                        StrengthenKind (Is kak) eqk ka0 -> case shiftKindInj c (KTy KClassSort (TTypeHead s r)) kak eqk of
                            Refl -> WfKTy kr0 ka0
wfKindStrengthenShift sig c g (KFun m k1 k2) ins (WfKFun km wk1 wk2 trk) =
    case kindStrengthenShift sig c g m ins km of
        StrengthenKind (Is kmk) eqm km0 -> case expectKMatch c kmk eqm of
            Refl ->
                WfKFun
                    km0
                    (wfKindStrengthenShift sig c g k1 ins wk1)
                    (wfKindStrengthenShift sig (Succ c) (EType k1 : g) k2 (InsS ins) wk2)
                    (typeRetKindUnshift (Succ c) k2 trk)
wfKindStrengthenShift sig c g (KCoFun t1 t2 k2) ins (WfKCoFun k1 ks wk2 trk) =
    case kindStrengthenShift sig c g t1 ins k1 of
        StrengthenKind _ Refl k10 -> case kindStrengthenShift sig c g t2 ins ks of
            StrengthenKind _ Refl ks0 ->
                WfKCoFun
                    k10
                    ks0
                    (wfKindStrengthenShift sig (Succ c) (ECoer t1 t2 : g) k2 (InsS ins) wk2)
                    (typeRetKindUnshift (Succ c) k2 trk)

-- | Strengthen 'WfResultKind' past 'Insert'.
wfResultKindStrengthenShift ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (k :: Kind) ->
    Insert c en g g' ->
    WfResultKind sig g' (shiftKind c k) ->
    WfResultKind sig g k
wfResultKindStrengthenShift sig c g k ins (WRKBind wk) = WRKBind (wfKindStrengthenShift sig c g k ins wk)
wfResultKindStrengthenShift _ c _ k _ WRKSort = case shiftKindInj c (KTy KClassSort TSort) k Refl of
    Refl -> WRKSort

-- | Strengthen 'WfKindValHead' past 'Insert'.
wfKindValHeadStrengthenShift ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (k :: Kind) ->
    Insert c en g g' ->
    WfKindValHead sig g' (shiftKind c k) ->
    WfKindValHead sig g k
wfKindValHeadStrengthenShift _ _ _ (KTy KClassSort _) _ WKHeadSort = WKHeadSort
wfKindValHeadStrengthenShift sig c g (KTy (KClassVal h) a) ins (WKHeadVal rt) =
    case runtimeStrengthenShift sig c g a ins rt of
        StrengthenRuntime (Is s) (Is rep) eqh rt0 -> case shiftTyInj c h (TTypeHead s rep) eqh of
            Refl -> WKHeadVal rt0
wfKindValHeadStrengthenShift _ _ _ (KFun _ _ _) _ WKHeadFun = WKHeadFun
wfKindValHeadStrengthenShift _ _ _ (KCoFun _ _ _) _ WKHeadCoFun = WKHeadCoFun

-- | Strengthen 'KRepTys' past 'Insert'.
krepTysStrengthenShift ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (rs :: List Ty) ->
    Insert c en g g' ->
    KRepTys sig g' (shiftTys c rs) ->
    KRepTys sig g rs
krepTysStrengthenShift _ _ _ [] _ KRepTysNil = KRepTysNil
krepTysStrengthenShift sig c g (r : rs) ins (KRepTysCons kr rest) =
    case kindStrengthenShift sig c g r ins kr of
        StrengthenKind (Is krk) eqr kr0 -> case expectKRep c krk eqr of
            Refl -> KRepTysCons kr0 (krepTysStrengthenShift sig c g rs ins rest)

-- | Strengthen 'KUTupleTys' past 'Insert'.
kutupleTysStrengthenShift ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (rs :: List Ty) (ts :: List Ty) ->
    Insert c en g g' ->
    KUTupleTys sig g' (shiftTys c rs) (shiftTys c ts) ->
    KUTupleTys sig g rs ts
kutupleTysStrengthenShift _ _ _ [] [] _ KUTupleTysNil = KUTupleTysNil
kutupleTysStrengthenShift sig c g (r : rs) (t : ts) ins (KUTupleTysCons kr kt rest) =
    case kindStrengthenShift sig c g r ins kr of
        StrengthenKind (Is krk) eqr kr0 -> case expectKRep c krk eqr of
            Refl -> case kindStrengthenShift sig c g t ins kt of
                StrengthenKind (Is ktk) eqt kt0 -> case shiftKindInj c (kTypeRep r) ktk eqt of
                    Refl -> KUTupleTysCons kr0 kt0 (kutupleTysStrengthenShift sig c g rs ts ins rest)
kutupleTysStrengthenShift _ _ _ [] (_ : _) _ ku = case ku of {}
kutupleTysStrengthenShift _ _ _ (_ : _) [] _ ku = case ku of {}

-- | Match a shifted kind equality against 'kType'.
expectKType :: foreach (c :: Nat) (k :: Kind) -> kType :~: shiftKind c k -> k :~: kType
expectKType c k eq = case shiftKindInj c kType k eq of Refl -> Refl

-- | Match a shifted kind equality against @kVal TMatchability@.
expectKMatch :: foreach (c :: Nat) (k :: Kind) -> kVal TMatchability :~: shiftKind c k -> k :~: kVal TMatchability
expectKMatch c k eq = case shiftKindInj c (kVal TMatchability) k eq of Refl -> Refl

-- | Match a shifted kind equality against @kVal TMultiplicity@.
expectKMult :: foreach (c :: Nat) (k :: Kind) -> kVal TMultiplicity :~: shiftKind c k -> k :~: kVal TMultiplicity
expectKMult c k eq = case shiftKindInj c (kVal TMultiplicity) k eq of Refl -> Refl

-- | Match a shifted kind equality against @kVal TRuntimeRep@.
expectKRep :: foreach (c :: Nat) (k :: Kind) -> kVal TRuntimeRep :~: shiftKind c k -> k :~: kVal TRuntimeRep
expectKRep c k eq = case shiftKindInj c (kVal TRuntimeRep) k eq of Refl -> Refl

-- | Match a shifted kind equality against @kVal TLevity@.
expectKLevity :: foreach (c :: Nat) (k :: Kind) -> kVal TLevity :~: shiftKind c k -> k :~: kVal TLevity
expectKLevity c k eq = case shiftKindInj c (kVal TLevity) k eq of Refl -> Refl

-- | Match a shifted kind equality against @kConstraintRep (TRepTuple [])@.
expectKZeroBit :: foreach (c :: Nat) (k :: Kind) -> kConstraintRep (TRepTuple []) :~: shiftKind c k -> k :~: kConstraintRep (TRepTuple [])
expectKZeroBit c k eq = case shiftKindInj c (kConstraintRep (TRepTuple [])) k eq of Refl -> Refl

-- | Recover a branch multiplicity across a shift.
soloArmMultUnshift :: foreach (c :: Nat) (q :: Ty) -> SoloArmMult (shiftTy c q) -> SoloArmMult q
soloArmMultUnshift c q SoloOne = case shiftTyInj c TMultOne q Refl of Refl -> SoloOne
soloArmMultUnshift c q SoloMany = case shiftTyInj c TMultMany q Refl of Refl -> SoloMany

-- | Match a shifted type equality against 'TMultOne'.
expectTMultOne :: foreach (c :: Nat) (t :: Ty) -> TMultOne :~: shiftTy c t -> t :~: TMultOne
expectTMultOne c t eq = case shiftTyInj c TMultOne t eq of Refl -> Refl

-- | Match a shifted type equality against 'TMultMany'.
expectTMultMany :: foreach (c :: Nat) (t :: Ty) -> TMultMany :~: shiftTy c t -> t :~: TMultMany
expectTMultMany c t eq = case shiftTyInj c TMultMany t eq of Refl -> Refl

-- | 'shiftSubMultCo' preserves 'isAtomSubMult'.
isAtomSubMultShift :: foreach (c :: Nat) (sc :: SubMultCo) -> isAtomSubMult (shiftSubMultCo c sc) :~: isAtomSubMult sc
isAtomSubMultShift _ (SMCoRefl _) = Refl
isAtomSubMultShift _ (SMCoOne _ _ _ _ _ _ _) = Refl
isAtomSubMultShift _ (SMCoArr _ _ _ _ _ _ _) = Refl
isAtomSubMultShift _ (SMCoAll _ _ _ _) = Refl
isAtomSubMultShift _ (SMCoPi _ _ _ _ _) = Refl
isAtomSubMultShift _ (SMCoTrans _ _) = Refl

-- | 'FunSubMult' strengthens past a shift.
funSubMultUnshift :: foreach (c :: Nat) (sc :: SubMultCo) -> FunSubMult (shiftSubMultCo c sc) -> FunSubMult sc
funSubMultUnshift c sc fsm = case substShiftSubMultCo c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) sc of
    Refl -> funSubMultSubst c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) fsm

-- | 'LetIndexOk' strengthens past a shift.
letIndexUnshift :: foreach (c :: Nat) (mp :: Ty) (body :: Expr) -> LetIndexOk (shiftTy c mp) (shiftE (Succ c) body) -> LetIndexOk mp body
letIndexUnshift c mp body li =
    case substShiftTy c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) mp of
        Refl -> case substShiftE (Succ c) (shiftRepl Zero (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody))) body of
            Refl -> letIndexSubst c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) (shiftTy c mp) (shiftE (Succ c) body) li

-- | Outcome of strengthening 'MultProd' past a shift.
type MultProdStr :: Nat -> Ty -> Ty -> Ty -> Type
data MultProdStr c q m p' where
    MultProdStr :: Is p -> p' :~: shiftTy c p -> MultProd q m p -> MultProdStr c q m p'

-- | Strengthen 'MultProd' past a shift.
multProdUnshift :: foreach (c :: Nat) (q :: Ty) (m :: Ty) -> MultProd (shiftTy c q) (shiftTy c m) p' -> MultProdStr c q m p'
multProdUnshift c q m MPOneL = case expectTMultOne c q Refl of
    Refl -> MultProdStr (Is m) Refl MPOneL
multProdUnshift c q m MPOneR = case expectTMultOne c m Refl of
    Refl -> MultProdStr (Is q) Refl MPOneR
multProdUnshift c q _ MPManyL = case expectTMultMany c q Refl of
    Refl -> MultProdStr (Is TMultMany) Refl MPManyL
multProdUnshift c _ m MPManyR = case expectTMultMany c m Refl of
    Refl -> MultProdStr (Is TMultMany) Refl MPManyR
multProdUnshift _ q m MPMul = MultProdStr (Is (TMultMul q m)) Refl MPMul

-- | Outcome of strengthening 'FieldMultsOk' past a shift.
type FieldMultsStr :: Nat -> Ty -> List Ty -> List Arg -> List Ty -> Type
data FieldMultsStr c q mpis env pis' where
    FieldMultsStr :: Is pis -> pis' :~: shiftFieldPis c pis -> FieldMultsOk q mpis env pis -> FieldMultsStr c q mpis env pis'

-- | Strengthen 'FieldMultsOk' past a shift.
fieldMultsUnshift ::
    foreach (c :: Nat) (q :: Ty) (mpis :: List Ty) (env :: List Arg) ->
    FieldMultsOk (shiftTy c q) mpis (shiftArgs c env) pis' ->
    FieldMultsStr c q mpis env pis'
fieldMultsUnshift _ _ [] _ FieldMultsNil = FieldMultsStr (Is []) Refl FieldMultsNil
fieldMultsUnshift c q (m : ms) env (FieldMultsCons mp rest) =
    case shiftParamsDTy Zero c env m of
        Refl -> case multProdUnshift c q (substParamsD Zero env m) mp of
            MultProdStr (Is p) Refl mp0 ->
                case shiftShiftTy (LEZero :: LE Zero c) q of
                    Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
                        Refl -> case fieldMultsUnshift (Succ c) (shiftTy Zero q) ms (ArgTy (TVar Zero) : shiftArgs Zero env) rest of
                            FieldMultsStr (Is ps) Refl rest0 -> FieldMultsStr (Is (p : ps)) Refl (FieldMultsCons mp0 rest0)

-- | Outcome of strengthening 'SlotMultsOk' past a shift.
type SlotMultsStr :: Nat -> Ty -> List Slot -> List Arg -> List Ty -> Type
data SlotMultsStr c q slots env pis' where
    SlotMultsStr :: Is pis -> pis' :~: shiftSlotPis c slots pis -> SlotMultsOk q slots env pis -> SlotMultsStr c q slots env pis'

-- | Strengthen 'SlotMultsOk' past a shift.
slotMultsUnshift ::
    foreach (c :: Nat) (q :: Ty) (slots :: List Slot) (env :: List Arg) ->
    SlotMultsOk (shiftTy c q) slots (shiftArgs c env) pis' ->
    SlotMultsStr c q slots env pis'
slotMultsUnshift _ _ [] _ SlotMultsNil = SlotMultsStr (Is []) Refl SlotMultsNil
slotMultsUnshift c q (SEx _ : slots) env (SlotMultsEx rest) =
    case shiftShiftTy (LEZero :: LE Zero c) q of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> case slotMultsUnshift (Succ c) (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) rest of
                SlotMultsStr pis eq rest0 -> SlotMultsStr pis eq (SlotMultsEx rest0)
slotMultsUnshift c q (SEq _ _ _ : slots) env (SlotMultsEq rest) =
    case shiftShiftTy (LEZero :: LE Zero c) q of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> case slotMultsUnshift (Succ c) (shiftTy Zero q) slots (ArgCo (CoVar Zero) : shiftArgs Zero env) rest of
                SlotMultsStr pis eq rest0 -> SlotMultsStr pis eq (SlotMultsEq rest0)
slotMultsUnshift c q (SEqR _ : slots) env (SlotMultsEqR rest) =
    case shiftShiftTy (LEZero :: LE Zero c) q of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> case slotMultsUnshift (Succ c) (shiftTy Zero q) slots (shiftArgs Zero env) rest of
                SlotMultsStr pis eq rest0 -> SlotMultsStr pis eq (SlotMultsEqR rest0)
slotMultsUnshift c q (SPrimField _ : slots) env (SlotMultsPrim rest) =
    case slotMultsUnshift c q slots env rest of
        SlotMultsStr pis eq rest0 -> SlotMultsStr pis eq (SlotMultsPrim rest0)
slotMultsUnshift c q (SSizeOrd _ _ _ _ : slots) env (SlotMultsSizeOrd rest) =
    case slotMultsUnshift c q slots env rest of
        SlotMultsStr pis eq rest0 -> SlotMultsStr pis eq (SlotMultsSizeOrd rest0)
slotMultsUnshift c q (SField m _ : slots) env (SlotMultsField mp rest) =
    case shiftParamsDTy Zero c env m of
        Refl -> case multProdUnshift c q (substParamsD Zero env m) mp of
            MultProdStr (Is p) Refl mp0 ->
                case shiftShiftTy (LEZero :: LE Zero c) q of
                    Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
                        Refl -> case slotMultsUnshift (Succ c) (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) rest of
                            SlotMultsStr (Is ps) Refl rest0 -> SlotMultsStr (Is (p : ps)) Refl (SlotMultsField mp0 rest0)

-- | Lemma C.11 part 1 (kinding, shifted form): strengthen 'HasKind' past 'Insert'.
kindStrengthenShift ::
    forall en g' k'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (t :: Ty) ->
    Insert c en g g' ->
    HasKind sig g' (shiftTy c t) k' ->
    StrengthenKind sig c g t k'
kindStrengthenShift _ _ _ TMatchability _ KMatchability = StrengthenKind (Is kType) Refl KMatchability
kindStrengthenShift _ _ _ TMultiplicity _ KMultiplicity = StrengthenKind (Is kType) Refl KMultiplicity
kindStrengthenShift _ _ _ TMultOne _ KMultOne = StrengthenKind (Is (kVal TMultiplicity)) Refl KMultOne
kindStrengthenShift _ _ _ TMultMany _ KMultMany = StrengthenKind (Is (kVal TMultiplicity)) Refl KMultMany
kindStrengthenShift sig c g (TMultMul p q) ins (KMultMul kp kq) =
    case kindStrengthenShift sig c g p ins kp of
        StrengthenKind (Is kpk) eqp kp0 -> case expectKMult c kpk eqp of
            Refl -> case kindStrengthenShift sig c g q ins kq of
                StrengthenKind (Is kqk) eqq kq0 -> case expectKMult c kqk eqq of
                    Refl -> StrengthenKind (Is (kVal TMultiplicity)) Refl (KMultMul kp0 kq0)
kindStrengthenShift _ _ _ TSize _ KSize = StrengthenKind (Is kType) Refl KSize
kindStrengthenShift _ _ _ TExtSize _ KExtSize = StrengthenKind (Is kType) Refl KExtSize
kindStrengthenShift _ _ _ TSize0 _ KSize0 = StrengthenKind (Is (kVal TSize)) Refl KSize0
kindStrengthenShift sig c g (TSolo a) ins (KSolo ka) = case kindStrengthenShift sig c g a ins ka of
    StrengthenKind (Is ak) eq ka0 -> case expectKType c ak eq of
        Refl -> StrengthenKind (Is (kTypeRep (TRepTuple [TRepBoxed (TLevVal LevLifted)]))) Refl (KSolo ka0)
kindStrengthenShift sig c g (TTypeHead _ r) ins (KTypeHead kr) = case kindStrengthenShift sig c g r ins kr of
    StrengthenKind (Is krk) eqr kr0 -> case expectKRep c krk eqr of
        Refl -> StrengthenKind (Is (KTy KClassSort TSort)) Refl (KTypeHead kr0)
kindStrengthenShift _ _ _ TLevity _ KLevity = StrengthenKind (Is kType) Refl KLevity
kindStrengthenShift _ _ _ (TLevVal _) _ KLevVal = StrengthenKind (Is (kVal TLevity)) Refl KLevVal
kindStrengthenShift _ _ _ TRuntimeRep _ KRuntimeRep = StrengthenKind (Is kType) Refl KRuntimeRep
kindStrengthenShift sig c g (TRepBoxed l) ins (KRepBoxed kl) = case kindStrengthenShift sig c g l ins kl of
    StrengthenKind (Is klk) eql kl0 -> case expectKLevity c klk eql of
        Refl -> StrengthenKind (Is (kVal TRuntimeRep)) Refl (KRepBoxed kl0)
kindStrengthenShift _ _ _ (TRepScalar _) _ KRepScalar = StrengthenKind (Is (kVal TRuntimeRep)) Refl KRepScalar
kindStrengthenShift sig c g (TRepTuple rs) ins (KRepTuple krs) =
    StrengthenKind (Is (kVal TRuntimeRep)) Refl (KRepTuple (krepTysStrengthenShift sig c g rs ins krs))
kindStrengthenShift sig c g (TRepSum rs) ins (KRepSum krs) =
    StrengthenKind (Is (kVal TRuntimeRep)) Refl (KRepSum (krepTysStrengthenShift sig c g rs ins krs))
kindStrengthenShift sig c g (TStatePrim s) ins (KStatePrim ks) = case kindStrengthenShift sig c g s ins ks of
    StrengthenKind (Is ksk) eqs ks0 -> case expectKType c ksk eqs of
        Refl -> StrengthenKind (Is (kTypeRep (TRepTuple []))) Refl (KStatePrim ks0)
kindStrengthenShift sig c g (TUnboxedTuple rs ts) ins (KUTuple ku) =
    StrengthenKind (Is (kTypeRep (TRepTuple rs))) Refl (KUTuple (kutupleTysStrengthenShift sig c g rs ts ins ku))
kindStrengthenShift sig c g (TUnboxedSum rs ts) ins (KUSum ku) =
    StrengthenKind (Is (kTypeRep (TRepSum rs))) Refl (KUSum (kutupleTysStrengthenShift sig c g rs ts ins ku))
kindStrengthenShift sig c g (TSizeUp i) ins (KSizeUp ki) =
    case kindStrengthenShift sig c g i ins ki of
        StrengthenKind (Is kik) eqi ki0 -> case shiftKindInj c (kVal TSize) kik eqi of
            Refl -> StrengthenKind (Is (kVal TSize)) Refl (KSizeUp ki0)
kindStrengthenShift sig c g (TSizeMax i j) ins (KSizeMax ki kj) =
    case kindStrengthenShift sig c g i ins ki of
        StrengthenKind (Is kik) eqi ki0 -> case shiftKindInj c (kVal TSize) kik eqi of
            Refl -> case kindStrengthenShift sig c g j ins kj of
                StrengthenKind (Is kjk) eqj kj0 -> case shiftKindInj c (kVal TSize) kjk eqj of
                    Refl -> StrengthenKind (Is (kVal TSize)) Refl (KSizeMax ki0 kj0)
kindStrengthenShift sig c g (TSizeFin i) ins (KSizeFin ki) =
    case kindStrengthenShift sig c g i ins ki of
        StrengthenKind (Is kik) eqi ki0 -> case shiftKindInj c (kVal TSize) kik eqi of
            Refl -> StrengthenKind (Is (kVal TExtSize)) Refl (KSizeFin ki0)
kindStrengthenShift _ _ _ TSizeInfty _ KSizeInfty = StrengthenKind (Is (kVal TExtSize)) Refl KSizeInfty
kindStrengthenShift sig c g (TSizeLt s i j) ins (KSizeLt ki kj) =
    case kindStrengthenShift sig c g i ins ki of
        StrengthenKind (Is kik) eqi ki0 -> case shiftKindInj c (kVal TSize) kik eqi of
            Refl -> case kindStrengthenShift sig c g j ins kj of
                StrengthenKind (Is kjk) eqj kj0 -> case expectKSizeSort c s kjk eqj of
                    Refl -> StrengthenKind (Is (kConstraintRep (TRepTuple []))) Refl (KSizeLt ki0 kj0)
kindStrengthenShift sig c g (TSizeLe s i j) ins (KSizeLe ki kj) =
    case kindStrengthenShift sig c g i ins ki of
        StrengthenKind (Is kik) eqi ki0 -> case expectKSizeSort c s kik eqi of
            Refl -> case kindStrengthenShift sig c g j ins kj of
                StrengthenKind (Is kjk) eqj kj0 -> case expectKSizeSort c s kjk eqj of
                    Refl -> StrengthenKind (Is (kConstraintRep (TRepTuple []))) Refl (KSizeLe ki0 kj0)
kindStrengthenShift sig c g (TSizeSub a b) ins (KSizeSub ka kb) =
    case kindStrengthenShift sig c g a ins ka of
        StrengthenKind (Is kak) eqa ka0 -> case expectKType c kak eqa of
            Refl -> case kindStrengthenShift sig c g b ins kb of
                StrengthenKind (Is kbk) eqb kb0 -> case expectKType c kbk eqb of
                    Refl -> StrengthenKind (Is (kConstraintRep (TRepTuple []))) Refl (KSizeSub ka0 kb0)
kindStrengthenShift sig c g (TDelayed s mf i f) ins (KDelayed kmf ki kf) =
    case kindStrengthenShift sig c g mf ins kmf of
        StrengthenKind (Is kmfk) eqmf kmf0 -> case expectKMatch c kmfk eqmf of
            Refl -> case kindStrengthenShift sig c g i ins ki of
                StrengthenKind (Is kik) eqi ki0 -> case expectKSizeSort c s kik eqi of
                    Refl -> case kindStrengthenShift sig c g f ins kf of
                        StrengthenKind (Is kfk) Refl kf0 -> case kfk of
                            KFun mf' kdom kres -> case shiftTyInj c mf mf' Refl of
                                Refl -> case shiftKindInj c (kVal TSize) kdom Refl of
                                    Refl -> case expectKType (Succ c) kres Refl of
                                        Refl -> StrengthenKind (Is kType) Refl (KDelayed kmf0 ki0 kf0)
kindStrengthenShift sig c g (TSizeArr p b) ins (KSizeArr kp kb) =
    case kindStrengthenShift sig c g p ins kp of
        StrengthenKind (Is kpk) eqp kp0 -> case expectKZeroBit c kpk eqp of
            Refl -> case kindStrengthenShift sig c g b ins kb of
                StrengthenKind (Is kbk) eqb kb0 -> case expectKType c kbk eqb of
                    Refl -> StrengthenKind (Is kType) Refl (KSizeArr kp0 kb0)
kindStrengthenShift sig c g (TVar x) ins (KVarT l wh) = case lookupStrengthen c g x ins l of
    LookupStr (Is (EType k0)) Refl l0 ->
        StrengthenKind (Is k0) Refl (KVarT l0 (wfKindValHeadStrengthenShift sig c (relCtx g) k0 (insertRel g ins) wh))
    LookupStr (Is (ETerm _)) eq _ -> case eq of {}
    LookupStr (Is (ERet _)) eq _ -> case eq of {}
    LookupStr (Is (ECoer _ _)) eq _ -> case eq of {}
    LookupStr (Is (ECoerR _ _)) eq _ -> case eq of {}
    LookupStr (Is (ETypeR _)) eq _ -> case eq of {}
    LookupStr (Is (ESizeOrd _)) eq _ -> case eq of {}
    LookupStr (Is (ESizeSub _ _)) eq _ -> case eq of {}
kindStrengthenShift sig c g (TVar x) ins (KVarTR l rt) = case lookupStrengthen c g x ins l of
    LookupStr (Is (ETypeR a0)) Refl l0 -> case runtimeStrengthenShift sig c (relCtx g) a0 (insertRel g ins) rt of
        StrengthenRuntime (Is s) (Is rep) Refl rt0 ->
            StrengthenKind (Is (KTy (KClassVal (TTypeHead s rep)) a0)) Refl (KVarTR l0 rt0)
    LookupStr (Is (EType _)) eq _ -> case eq of {}
    LookupStr (Is (ETerm _)) eq _ -> case eq of {}
    LookupStr (Is (ERet _)) eq _ -> case eq of {}
    LookupStr (Is (ECoer _ _)) eq _ -> case eq of {}
    LookupStr (Is (ECoerR _ _)) eq _ -> case eq of {}
    LookupStr (Is (ESizeOrd _)) eq _ -> case eq of {}
    LookupStr (Is (ESizeSub _ _)) eq _ -> case eq of {}
kindStrengthenShift sig c g (TVar x) ins (KVarR l rt) = case lookupStrengthen c g x ins l of
    LookupStr (Is (ERet a0)) Refl l0 -> case runtimeStrengthenShift sig c (relCtx g) a0 (insertRel g ins) rt of
        StrengthenRuntime (Is s) (Is rep) Refl rt0 ->
            StrengthenKind (Is (KTy (KClassVal (TTypeHead s rep)) a0)) Refl (KVarR l0 rt0)
    LookupStr (Is (EType _)) eq _ -> case eq of {}
    LookupStr (Is (ETerm _)) eq _ -> case eq of {}
    LookupStr (Is (ECoer _ _)) eq _ -> case eq of {}
    LookupStr (Is (ECoerR _ _)) eq _ -> case eq of {}
    LookupStr (Is (ETypeR _)) eq _ -> case eq of {}
    LookupStr (Is (ESizeOrd _)) eq _ -> case eq of {}
    LookupStr (Is (ESizeSub _ _)) eq _ -> case eq of {}
kindStrengthenShift sig c g (TVar x) ins (KVarO l rt) = case lookupStrengthen c g x ins l of
    LookupStr (Is (ETerm a0)) Refl l0 -> case runtimeStrengthenShift sig c (relCtx g) a0 (insertRel g ins) rt of
        StrengthenRuntime (Is s) (Is rep) Refl rt0 ->
            StrengthenKind (Is (KTy (KClassVal (TTypeHead s rep)) a0)) Refl (KVarO l0 rt0)
    LookupStr (Is (EType _)) eq _ -> case eq of {}
    LookupStr (Is (ERet _)) eq _ -> case eq of {}
    LookupStr (Is (ECoer _ _)) eq _ -> case eq of {}
    LookupStr (Is (ECoerR _ _)) eq _ -> case eq of {}
    LookupStr (Is (ETypeR _)) eq _ -> case eq of {}
    LookupStr (Is (ESizeOrd _)) eq _ -> case eq of {}
    LookupStr (Is (ESizeSub _ _)) eq _ -> case eq of {}
kindStrengthenShift _ c _ (TPrim p) _ KPrim = case shiftPrimRepTy c p of
    Refl -> StrengthenKind (Is (kTypeRep (primRepTy p))) Refl KPrim
kindStrengthenShift sig c g (TArr _ m mp h1 h2 a b) ins (KArr km kmp kr1 kr2 ka kb) =
    case unshiftTy c h1 Refl of
        Refl -> case h1 of
            TTypeHead s1 r1 -> case unshiftTy c h2 Refl of
                Refl -> case h2 of
                    TTypeHead s2 r2 ->
                        case kindStrengthenShift sig c g m ins km of
                            StrengthenKind (Is kmk) eqm km0 -> case expectKMatch c kmk eqm of
                                Refl -> case kindStrengthenShift sig c g mp ins kmp of
                                    StrengthenKind (Is kmpk) eqmp kmp0 -> case expectKMult c kmpk eqmp of
                                        Refl -> case kindStrengthenShift sig c g r1 ins kr1 of
                                            StrengthenKind (Is kr1k) eqr1 kr10 -> case expectKRep c kr1k eqr1 of
                                                Refl -> case kindStrengthenShift sig c g r2 ins kr2 of
                                                    StrengthenKind (Is kr2k) eqr2 kr20 -> case expectKRep c kr2k eqr2 of
                                                        Refl -> case kindStrengthenShift sig c g a ins ka of
                                                            StrengthenKind (Is kak) eqa ka0 -> case shiftKindInj c (KTy KClassSort (TTypeHead s1 r1)) kak eqa of
                                                                Refl -> case kindStrengthenShift sig c g b ins kb of
                                                                    StrengthenKind (Is kbk) eqb kb0 -> case shiftKindInj c (KTy KClassSort (TTypeHead s2 r2)) kbk eqb of
                                                                        Refl -> StrengthenKind (Is kType) Refl (KArr km0 kmp0 kr10 kr20 ka0 kb0)
kindStrengthenShift sig c g (TAll _ m k b) ins (KAll km wk kb) =
    case kindStrengthenShift sig c g m ins km of
        StrengthenKind (Is kmk) eqm km0 -> case expectKMatch c kmk eqm of
            Refl -> case kindStrengthenShift sig (Succ c) (EType k : g) b (InsS ins) kb of
                StrengthenKind (Is kbk) eqb kb0 -> case expectKType (Succ c) kbk eqb of
                    Refl -> StrengthenKind (Is kType) Refl (KAll km0 (wfKindStrengthenShift sig c g k ins wk) kb0)
kindStrengthenShift sig c g (TExists _ k b) ins (KExists wk kb) =
    case kindStrengthenShift sig (Succ c) (EType k : g) b (InsS ins) kb of
        StrengthenKind (Is kbk) eqb kb0 -> case expectKType (Succ c) kbk eqb of
            Refl -> StrengthenKind (Is kType) Refl (KExists (wfKindStrengthenShift sig c g k ins wk) kb0)
kindStrengthenShift sig c g (TPi tm vis mp a b) ins (KPi eqPi kmp ka kb) =
    case shiftRetFun c tm vis mp a b of
        Refl -> case shiftTyInj c (mkRetFun tm vis mp a b) (TPi tm vis mp a b) eqPi of
            eqPi0 -> case kindStrengthenShift sig c g mp ins kmp of
                StrengthenKind (Is kmpk) eqmp kmp0 -> case expectKMult c kmpk eqmp of
                    Refl -> case kindStrengthenShift sig c g a ins ka of
                        StrengthenKind (Is kak) eqa ka0 -> case expectKType c kak eqa of
                            Refl -> case kindStrengthenShift sig (Succ c) (ERet a : g) b (InsS ins) kb of
                                StrengthenKind (Is kbk) eqb kb0 -> case expectKType (Succ c) kbk eqb of
                                    Refl -> StrengthenKind (Is kType) Refl (KPi eqPi0 kmp0 ka0 kb0)
kindStrengthenShift sig c g (TCoArr k1 k2 t1 t2 b) ins (KCoArr wrk1 wrk2 kt1 kt2 kb) =
    case kindStrengthenShift sig c g t1 ins kt1 of
        StrengthenKind (Is k1') eq1 kt10 -> case shiftKindInj c k1 k1' eq1 of
            Refl -> case kindStrengthenShift sig c g t2 ins kt2 of
                StrengthenKind (Is k2') eq2 kt20 -> case shiftKindInj c k2 k2' eq2 of
                    Refl -> case kindStrengthenShift sig (Succ c) (ECoer t1 t2 : g) b (InsS ins) kb of
                        StrengthenKind (Is kbk) eqb kb0 -> case expectKType (Succ c) kbk eqb of
                            Refl ->
                                StrengthenKind
                                    (Is kType)
                                    Refl
                                    (KCoArr (wfResultKindStrengthenShift sig c g k1 ins wrk1) (wfResultKindStrengthenShift sig c g k2 ins wrk2) kt10 kt20 kb0)
kindStrengthenShift sig c g (TCoArrR t1 t2 b) ins (KCoArrR k1 k2 kb) =
    case kindStrengthenShift sig c g t1 ins k1 of
        StrengthenKind (Is kk1) eq1 k10 -> case expectKType c kk1 eq1 of
            Refl -> case kindStrengthenShift sig c g t2 ins k2 of
                StrengthenKind (Is kk2) eq2 k20 -> case expectKType c kk2 eq2 of
                    Refl -> case kindStrengthenShift sig (Succ c) (ECoerR t1 t2 : g) b (InsS ins) kb of
                        StrengthenKind (Is kbk) eqb kb0 -> case expectKType (Succ c) kbk eqb of
                            Refl -> StrengthenKind (Is kType) Refl (KCoArrR k10 k20 kb0)
kindStrengthenShift sig c _ (TCon _) _ (KCon l) = case lookupVal sig l of
    Is decl -> case shiftParamsKindU c [] (declKind (declParams decl)) of
        Refl -> StrengthenKind (Is (substParamsKind [] (declKind (declParams decl)))) Refl (KCon l)
kindStrengthenShift sig c g (TApp f a) ins (KApp hf ha trk) =
    case kindStrengthenShift sig c g f ins hf of
        StrengthenKind (Is (KFun _ k1 k2)) Refl hf0 ->
            case kindStrengthenShift sig c g a ins ha of
                StrengthenKind (Is k1') eq1 ha0 -> case shiftKindInj c k1 k1' eq1 of
                    Refl -> case shiftInstK Zero c LEZero (typeRepl a) k2 of
                        Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect a) of
                            Refl -> case shiftUnreflect c a of
                                Refl ->
                                    StrengthenKind
                                        (Is (substKind Zero (typeRepl a) k2))
                                        Refl
                                        (KApp hf0 ha0 (typeRetKindUnshift (Succ c) k2 trk))
        StrengthenKind (Is (KTy KClassSort _)) eq _ -> case eq of {}
        StrengthenKind (Is (KTy (KClassVal _) _)) eq _ -> case eq of {}
        StrengthenKind (Is (KCoFun _ _ _)) eq _ -> case eq of {}
kindStrengthenShift sig c g (TCApp f co) ins (KCApp hf dco trk) =
    case kindStrengthenShift sig c g f ins hf of
        StrengthenKind (Is (KCoFun t1 t2 k)) Refl hf0 ->
            case coStrengthenShift sig c (relCtx g) co (insertRel g ins) dco of
                StrengthenCo (Is t1') (Is t2') eq1 eq2 dco0 ->
                    case shiftTyInj c t1 t1' eq1 of
                        Refl -> case shiftTyInj c t2 t2' eq2 of
                            Refl -> case shiftInstK Zero c LEZero (coerRepl co) k of
                                Refl ->
                                    StrengthenKind
                                        (Is (substKind Zero (coerRepl co) k))
                                        Refl
                                        (KCApp hf0 dco0 (typeRetKindUnshift (Succ c) k trk))
        StrengthenKind (Is (KTy KClassSort _)) eq _ -> case eq of {}
        StrengthenKind (Is (KTy (KClassVal _) _)) eq _ -> case eq of {}
        StrengthenKind (Is (KFun _ _ _)) eq _ -> case eq of {}
kindStrengthenShift sig c g (TCast t kco) ins (KCast shk ht hk) =
    case kindStrengthenShift sig c g t ins ht of
        StrengthenKind (Is k1) eqK1 ht0 ->
            case kcoStrengthenShift sig c g kco ins hk of
                StrengthenKCo (Is k1') (Is k2) Refl Refl hk0 -> case shiftKindInj c k1' k1 eqK1 of
                    Refl ->
                        StrengthenKind
                            (Is k2)
                            Refl
                            (KCast (sameHigherKindUnshift c k1' k2 shk) ht0 hk0)
kindStrengthenShift sig c g (THidden p) ins (KHidden trk dp) =
    case tyStrengthenShift sig c (relCtx g) p (insertRel g ins) dp of
        StrengthenTy (Is tp) eq dp0 -> case eq of
            Refl -> case unshiftTy c tp Refl of
                Refl -> case tp of
                    TExists _ k _ -> StrengthenKind (Is k) Refl (KHidden (typeRetKindUnshift c k trk) dp0)
kindStrengthenShift sig c g (TFam _ args) ins (KFamily l ka) = case lookupVal sig l of
    Is (MkFamilyDecl ks _ _) -> StrengthenKind (Is kType) Refl (KFamily l (kargsStrengthenShift sig c g args ks [] ins ka))
kindStrengthenShift sig c g (TFam _ args) ins (KIdxFamily l ka kr) = case lookupVal sig l of
    Is (MkIdxFamilyDecl ks res _ _) -> case shiftRevTys c args of
        Refl -> case shiftParamsU c (revTys args) res of
            Refl -> case kindStrengthenShift sig c g (substParams (revTys args) res) ins kr of
                StrengthenKind (Is kkr) eqr kr0 -> case expectKType c kkr eqr of
                    Refl -> StrengthenKind (Is (kVal (substParams (revTys args) res))) Refl (KIdxFamily l (kargsStrengthenShift sig c g args ks [] ins ka) kr0)
kindStrengthenShift sig c g (TPro d _ ts fs) ins (KPro l ka lc fo kf) =
    case algKinds sig l of
        Is ks -> case algConsVal sig l of
            Is cs -> case lookupVal cs lc of
                Is (MkCon slots) -> case fieldsVal slots fo of
                    Is fts -> case shiftRevTys c ts of
                        Refl -> case shiftTyArgs c (revTys ts) of
                            Refl -> case shiftApplyTyArgs c (TCon d) ts of
                                Refl ->
                                    StrengthenKind
                                        (Is (kVal (tConApp d ts)))
                                        Refl
                                        (KPro l (kargsStrengthenShift sig c g ts ks [] ins ka) lc fo (kfieldsStrengthenShift sig c g fs fts (tyArgs (revTys ts)) ins kf))
kindStrengthenShift sig c g (TTm e) ins (KTm de rt eq) =
    case tyStrengthenShift sig c (relCtx g) e (insertRel g ins) de of
        StrengthenTy (Is a) Refl de0 -> case runtimeStrengthenShift sig c (relCtx g) a (insertRel g ins) rt of
            StrengthenRuntime (Is s) (Is rep) Refl rt0 -> case shiftReflect c e of
                Refl -> StrengthenKind (Is (KTy (KClassVal (TTypeHead s rep)) a)) Refl (KTm de0 rt0 (shiftTyInj c (reflect e) (TTm e) eq))

-- | Strengthen 'KArgs' past 'Insert'.
kargsStrengthenShift ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    Insert c en g g' ->
    KArgs sig g' (shiftTys c ts) ks (shiftTys c env) ->
    KArgs sig g ts ks env
kargsStrengthenShift _ _ _ [] [] _ _ KArgsNil = KArgsNil
kargsStrengthenShift sig c g (t : ts) (k : ks) env ins (KArgsCons hk ka) =
    case shiftParamsKindU c env k of
        Refl -> case kindStrengthenShift sig c g t ins hk of
            StrengthenKind (Is k0) eq hk0 -> case shiftKindInj c (substParamsKind env k) k0 eq of
                Refl -> KArgsCons hk0 (kargsStrengthenShift sig c g ts ks (t : env) ins ka)
kargsStrengthenShift _ _ _ [] (_ : _) _ _ ka = case ka of {}
kargsStrengthenShift _ _ _ (_ : _) [] _ _ ka = case ka of {}

-- | Strengthen 'KFields' past 'Insert'.
kfieldsStrengthenShift ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (fs :: List Ty) (fts :: List Ty) (env :: List Arg) ->
    Insert c en g g' ->
    KFields sig g' (shiftTys c fs) fts (shiftArgs c env) ->
    KFields sig g fs fts env
kfieldsStrengthenShift _ _ _ [] [] _ _ KFieldsNil = KFieldsNil
kfieldsStrengthenShift sig c g (f : fs) (ft : fts) env ins (KFieldsCons kf hk rest) =
    case shiftParamsDTy Zero c env ft of
        Refl -> case kindStrengthenShift sig c (relCtx g) (substParamsD Zero env ft) (insertRel g ins) kf of
            StrengthenKind (Is kfk) eqkf kf0 -> case expectKType c kfk eqkf of
                Refl -> case kindStrengthenShift sig c g f ins hk of
                    StrengthenKind (Is k0) eq hk0 -> case shiftKindInj c (kVal (substParamsD Zero env ft)) k0 eq of
                        Refl -> KFieldsCons kf0 hk0 (kfieldsStrengthenShift sig c g fs fts (ArgTy f : env) ins rest)
kfieldsStrengthenShift _ _ _ [] (_ : _) _ _ kf = case kf of {}
kfieldsStrengthenShift _ _ _ (_ : _) [] _ _ kf = case kf of {}

-- | Strengthen 'MatchHeads' past 'Insert'.
matchHeadsStrengthenShift ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (f1 :: Ty) (f2 :: Ty) ->
    Insert c en g g' ->
    MatchHeads sig g' (shiftTy c f1) (shiftTy c f2) ->
    MatchHeads sig g f1 f2
matchHeadsStrengthenShift _ c _ f1 f2 _ (MHsRigid h1 h2) = MHsRigid (rigidHeadUnshift c f1 h1) (rigidHeadUnshift c f2 h2)
matchHeadsStrengthenShift sig c g f1 f2 ins (MHsSameKind hk1 hk2) =
    case kindStrengthenShift sig c g f1 ins hk1 of
        StrengthenKind (Is k1) eq1 hk10 -> case kindStrengthenShift sig c g f2 ins hk2 of
            StrengthenKind (Is k2) eq2 hk20 -> case k1 of
                KFun mf d r -> case eq1 of
                    Refl -> case shiftKindInj c (KFun mf d r) k2 eq2 of
                        Refl -> case shiftTyInj c mf (TTm (EMatch Matchable)) Refl of
                            Refl -> MHsSameKind hk10 hk20
                KTy KClassSort _ -> case eq1 of {}
                KTy (KClassVal _) _ -> case eq1 of {}
                KCoFun _ _ _ -> case eq1 of {}

-- | Lemma C.11 part 2 (nominal coercions, shifted form): strengthen 'CoHas' past 'Insert'.
coStrengthenShift ::
    forall en g' t1' t2'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (co :: Co) ->
    Insert c en g g' ->
    CoHas sig g' (shiftCo c co) t1' t2' ->
    StrengthenCo sig c g co t1' t2'
coStrengthenShift sig c g (CoRefl t) ins (CRefl h) = case kindStrengthenShift sig c g t ins h of
    StrengthenKind _ _ h0 -> StrengthenCo (Is t) (Is t) Refl Refl (CRefl h0)
coStrengthenShift sig c g (CoSym co) ins (CSym d) = case coStrengthenShift sig c g co ins d of
    StrengthenCo t1 t2 Refl Refl d0 -> StrengthenCo t2 t1 Refl Refl (CSym d0)
coStrengthenShift sig c g (CoTrans c1 c2) ins (CTrans d1 d2) =
    case coStrengthenShift sig c g c1 ins d1 of
        StrengthenCo t1 (Is t2) Refl Refl d10 -> case coStrengthenShift sig c g c2 ins d2 of
            StrengthenCo (Is t2') t3 eq2 Refl d20 -> case shiftTyInj c t2 t2' eq2 of
                Refl -> StrengthenCo t1 t3 Refl Refl (CTrans d10 d20)
coStrengthenShift _ c g (CoVar x) ins (CVar l) = case lookupStrengthen c g x ins l of
    LookupStr (Is (ECoer t1 t2)) Refl l0 -> StrengthenCo (Is t1) (Is t2) Refl Refl (CVar l0)
    LookupStr (Is (EType _)) eq _ -> case eq of {}
    LookupStr (Is (ETerm _)) eq _ -> case eq of {}
    LookupStr (Is (ERet _)) eq _ -> case eq of {}
    LookupStr (Is (ECoerR _ _)) eq _ -> case eq of {}
    LookupStr (Is (ETypeR _)) eq _ -> case eq of {}
    LookupStr (Is (ESizeOrd _)) eq _ -> case eq of {}
    LookupStr (Is (ESizeSub _ _)) eq _ -> case eq of {}
coStrengthenShift sig c g (CoFamily f _ ts pats) ins (CFamily l li ka chosen) =
    case lookupVal sig l of
        Is (MkFamilyDecl _ mode rules) -> case lookupVal (executableRules mode rules) li of
            Is (MkFamilyRule binds ps rhs) -> case shiftRevTys c ts of
                Refl -> case shiftParamsListU c (revTys ts) (patternArgs Zero ps) of
                    Refl -> case shiftParamsU c (revTys ts) rhs of
                        Refl -> case shiftTysInj c pats (substParamsList (revTys ts) (patternArgs Zero ps)) Refl of
                            Refl -> case eraseShiftTys c (substParamsList (revTys ts) (patternArgs Zero ps)) of
                                Refl -> case eraseShiftTys c (revTys ts) of
                                    Refl ->
                                        StrengthenCo
                                            (Is (TFam f (substParamsList (revTys ts) (patternArgs Zero ps))))
                                            (Is (substParams (revTys ts) rhs))
                                            Refl
                                            Refl
                                            ( CFamily
                                                l
                                                li
                                                (kargsStrengthenShift sig c g ts binds [] ins ka)
                                                (selectedStrengthen c (executableRules mode rules) (eraseTys (substParamsList (revTys ts) (patternArgs Zero ps))) (eraseTys (revTys ts)) chosen)
                                            )
coStrengthenShift sig c g (CoFamilyCong f cs) ins (CFamilyCong l ds ka kb) =
    case lookupVal sig l of
        Is (MkFamilyDecl ks _ _) -> case coArgsStrengthenShift sig c g cs ins ds of
            StrengthenCoArgs (Is as) (Is bs) Refl Refl ds0 ->
                StrengthenCo
                    (Is (TFam f as))
                    (Is (TFam f bs))
                    Refl
                    Refl
                    (CFamilyCong l ds0 (kargsStrengthenShift sig c g as ks [] ins ka) (kargsStrengthenShift sig c g bs ks [] ins kb))
coStrengthenShift sig c g (CoFamily f _ ts pats) ins (CFamilyIdx l li ka chosen) =
    case lookupVal sig l of
        Is (MkIdxFamilyDecl _ _ mode rules) -> case lookupVal (executableRules mode rules) li of
            Is (MkFamilyRule binds ps rhs) -> case shiftRevTys c ts of
                Refl -> case shiftParamsListU c (revTys ts) (patternArgs Zero ps) of
                    Refl -> case shiftParamsU c (revTys ts) rhs of
                        Refl -> case shiftTysInj c pats (substParamsList (revTys ts) (patternArgs Zero ps)) Refl of
                            Refl -> case eraseShiftTys c (substParamsList (revTys ts) (patternArgs Zero ps)) of
                                Refl -> case eraseShiftTys c (revTys ts) of
                                    Refl ->
                                        StrengthenCo
                                            (Is (TFam f (substParamsList (revTys ts) (patternArgs Zero ps))))
                                            (Is (substParams (revTys ts) rhs))
                                            Refl
                                            Refl
                                            ( CFamilyIdx
                                                l
                                                li
                                                (kargsStrengthenShift sig c g ts binds [] ins ka)
                                                (selectedStrengthen c (executableRules mode rules) (eraseTys (substParamsList (revTys ts) (patternArgs Zero ps))) (eraseTys (revTys ts)) chosen)
                                            )
coStrengthenShift sig c g (CoFamilyCong f cs) ins (CFamilyIdxCong l ds ka kb kra krb) =
    case lookupVal sig l of
        Is (MkIdxFamilyDecl ks res _ _) -> case coArgsStrengthenShift sig c g cs ins ds of
            StrengthenCoArgs (Is as) (Is bs) Refl Refl ds0 -> case shiftRevTys c as of
                Refl -> case shiftRevTys c bs of
                    Refl -> case shiftParamsU c (revTys as) res of
                        Refl -> case shiftParamsU c (revTys bs) res of
                            Refl -> case kindStrengthenShift sig c g (substParams (revTys as) res) ins kra of
                                StrengthenKind (Is kka) eqa kra0 -> case expectKType c kka eqa of
                                    Refl -> case kindStrengthenShift sig c g (substParams (revTys bs) res) ins krb of
                                        StrengthenKind (Is kkb) eqb krb0 -> case expectKType c kkb eqb of
                                            Refl ->
                                                StrengthenCo
                                                    (Is (TFam f as))
                                                    (Is (TFam f bs))
                                                    Refl
                                                    Refl
                                                    (CFamilyIdxCong l ds0 (kargsStrengthenShift sig c g as ks [] ins ka) (kargsStrengthenShift sig c g bs ks [] ins kb) kra0 krb0)
coStrengthenShift sig c g (CoCon d kos) ins (CCon ks k1 k2) =
    case coArgsStrengthenShift sig c g kos ins ks of
        StrengthenCoArgs (Is ts1) (Is ts2) Refl Refl ks0 ->
            case shiftApplyTyArgs c (TCon d) ts1 of
                Refl -> case shiftApplyTyArgs c (TCon d) ts2 of
                    Refl -> case kindStrengthenShift sig c g (tConApp d ts1) ins k1 of
                        StrengthenKind _ _ k10 -> case kindStrengthenShift sig c g (tConApp d ts2) ins k2 of
                            StrengthenKind _ _ k20 -> StrengthenCo (Is (tConApp d ts1)) (Is (tConApp d ts2)) Refl Refl (CCon ks0 k10 k20)
coStrengthenShift sig c g (CoApp c1 c2) ins (CApp d1 d2 k1 k2) =
    case coStrengthenShift sig c g c1 ins d1 of
        StrengthenCo (Is f1) (Is f2) Refl Refl d10 ->
            case coStrengthenShift sig c g c2 ins d2 of
                StrengthenCo (Is a1) (Is a2) Refl Refl d20 ->
                    case kindStrengthenShift sig c g (TApp f1 a1) ins k1 of
                        StrengthenKind _ Refl k10 ->
                            case kindStrengthenShift sig c g (TApp f2 a2) ins k2 of
                                StrengthenKind _ Refl k20 -> StrengthenCo (Is (TApp f1 a1)) (Is (TApp f2 a2)) Refl Refl (CApp d10 d20 k10 k20)
coStrengthenShift sig c g (CoAppE c1 c2) ins (CAppE d1 d2 de1 de2) =
    case coStrengthenShift sig c g c1 ins d1 of
        StrengthenCo (Is f1) (Is f2) Refl Refl d10 ->
            case coStrengthenShift sig c g c2 ins d2 of
                StrengthenCo (Is a1) (Is a2) Refl Refl d20 ->
                    case shiftUnreflect c f1 of
                        Refl -> case shiftUnreflect c f2 of
                            Refl -> case shiftUnreflect c a1 of
                                Refl -> case shiftUnreflect c a2 of
                                    Refl -> case tyStrengthenShift sig c (relCtx g) (EApp (unreflect f1) (unreflect a1)) (insertRel g ins) de1 of
                                        StrengthenTy _ _ de10 -> case tyStrengthenShift sig c (relCtx g) (EApp (unreflect f2) (unreflect a2)) (insertRel g ins) de2 of
                                            StrengthenTy _ _ de20 ->
                                                StrengthenCo
                                                    (Is (TTm (EApp (unreflect f1) (unreflect a1))))
                                                    (Is (TTm (EApp (unreflect f2) (unreflect a2))))
                                                    Refl
                                                    Refl
                                                    (CAppE d10 d20 de10 de20)
coStrengthenShift sig c g (CoCApp c0 c1 c2) ins (CCApp d0 k1 k2) =
    case coStrengthenShift sig c g c0 ins d0 of
        StrengthenCo (Is f1) (Is f2) Refl Refl d00 ->
            case kindStrengthenShift sig c g (TCApp f1 c1) ins k1 of
                StrengthenKind _ Refl k10 ->
                    case kindStrengthenShift sig c g (TCApp f2 c2) ins k2 of
                        StrengthenKind _ Refl k20 -> StrengthenCo (Is (TCApp f1 c1)) (Is (TCApp f2 c2)) Refl Refl (CCApp d00 k10 k20)
coStrengthenShift sig c g (CoAppL co) ins (CAppL hs d) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is u1) (Is u2) eq1 eq2 d0 -> case eq1 of
            Refl -> case unshiftTy c u1 Refl of
                Refl -> case u1 of
                    TApp f1 _ -> case eq2 of
                        Refl -> case unshiftTy c u2 Refl of
                            Refl -> case u2 of
                                TApp f2 _ ->
                                    StrengthenCo (Is f1) (Is f2) Refl Refl (CAppL (matchHeadsStrengthenShift sig c g f1 f2 ins hs) d0)
coStrengthenShift sig c g (CoAppR co) ins (CAppR hs d) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is u1) (Is u2) eq1 eq2 d0 -> case eq1 of
            Refl -> case unshiftTy c u1 Refl of
                Refl -> case u1 of
                    TApp f1 a1 -> case eq2 of
                        Refl -> case unshiftTy c u2 Refl of
                            Refl -> case u2 of
                                TApp f2 a2 ->
                                    StrengthenCo (Is a1) (Is a2) Refl Refl (CAppR (matchHeadsStrengthenShift sig c g f1 f2 ins hs) d0)
coStrengthenShift sig c g (CoPro d i ts kos) ins (CPro ks k1 k2) =
    case coArgsStrengthenShift sig c g kos ins ks of
        StrengthenCoArgs (Is fs1) (Is fs2) Refl Refl ks0 ->
            case kindStrengthenShift sig c g (TPro d i ts fs1) ins k1 of
                StrengthenKind _ _ k10 -> case kindStrengthenShift sig c g (TPro d i ts fs2) ins k2 of
                    StrengthenKind _ _ k20 -> StrengthenCo (Is (TPro d i ts fs1)) (Is (TPro d i ts fs2)) Refl Refl (CPro ks0 k10 k20)
coStrengthenShift sig c g (CoStep e e') ins (CStep st de' de) =
    case tyStrengthenShift sig c (relCtx g) e' (insertRel g ins) de' of
        StrengthenTy (Is a0') eq' de0' -> case tyStrengthenShift sig c (relCtx g) e (insertRel g ins) de of
            StrengthenTy (Is a0) eq de0 -> case eq' of
                Refl -> case eq of
                    Refl -> case shiftTyInj c a0' a0 Refl of
                        Refl -> case shiftReflect c e' of
                            Refl -> StrengthenCo (Is (TTm e)) (Is (reflect e')) Refl Refl (CStep (stepStrengthenShiftEq sig c (relCtx g) e e' (insertRel g ins) st) de0' de0)
coStrengthenShift sig c g (CoNth _ co) ins (CNthCon d eq1 eq2 l1 l2) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is u1) (Is u2) Refl Refl d0 ->
            case shiftTConSpineInv c u1 eq1 of
                ShiftConSpineInv (Is ts1) Refl eq10 ->
                    case shiftTConSpineInv c u2 eq2 of
                        ShiftConSpineInv (Is ts2) Refl eq20 ->
                            case lookupShiftTyInv c ts1 l1 of
                                LookupShiftTyInv t1 Refl l10 ->
                                    case lookupShiftTyInv c ts2 l2 of
                                        LookupShiftTyInv t2 Refl l20 ->
                                            StrengthenCo t1 t2 Refl Refl (CNthCon d0 eq10 eq20 l10 l20)
coStrengthenShift sig c g (CoNth _ co) ins (CNthPro d l1 l2) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is u1) (Is u2) eq1 eq2 d0 -> case eq1 of
            Refl -> case unshiftTy c u1 Refl of
                Refl -> case u1 of
                    TPro _ _ _ fs1 -> case eq2 of
                        Refl -> case unshiftTy c u2 Refl of
                            Refl -> case u2 of
                                TPro _ _ _ fs2 ->
                                    case lookupShiftTyInv c fs1 l1 of
                                        LookupShiftTyInv f1 Refl l10 ->
                                            case lookupShiftTyInv c fs2 l2 of
                                                LookupShiftTyInv f2 Refl l20 ->
                                                    StrengthenCo f1 f2 Refl Refl (CNthPro d0 l10 l20)
coStrengthenShift sig c g (CoCaseR q i k1 k2 r s ks) ins (CCaseR di dr ds dks dl du) =
    case coStrengthenShift sig c g i ins di of
        StrengthenCo (Is i1) (Is i2) Refl Refl di0 ->
            case coStrengthenShift sig c g r ins dr of
                StrengthenCo (Is r1) (Is r2) Refl Refl dr0 ->
                    case coStrengthenShift sig c g s ins ds of
                        StrengthenCo (Is s1) (Is s2) Refl Refl ds0 ->
                            case coArgsStrengthenShift sig c g ks ins dks of
                                StrengthenCoArgs (Is as) (Is bs) Refl Refl dks0 ->
                                    case shiftUnreflect c s1 of
                                        Refl -> case shiftUnreflect c s2 of
                                            Refl -> case shiftUnreflects c as of
                                                Refl -> case shiftUnreflects c bs of
                                                    Refl ->
                                                        case tyStrengthenShift sig c (relCtx g) (retainedCaseTerm q i1 k1 r1 s1 as) (insertRel g ins) dl of
                                                            StrengthenTy (Is r1') eq1 dl0 -> case shiftTyInj c r1 r1' eq1 of
                                                                Refl -> case tyStrengthenShift sig c (relCtx g) (retainedCaseTerm q i2 k2 r2 s2 bs) (insertRel g ins) du of
                                                                    StrengthenTy (Is r2') eq2 du0 -> case shiftTyInj c r2 r2' eq2 of
                                                                        Refl ->
                                                                            StrengthenCo
                                                                                (Is (TTm (retainedCaseTerm q i1 k1 r1 s1 as)))
                                                                                (Is (TTm (retainedCaseTerm q i2 k2 r2 s2 bs)))
                                                                                Refl
                                                                                Refl
                                                                                (CCaseR di0 dr0 ds0 dks0 dl0 du0)
coStrengthenShift sig c g (CoCase q r s ks) ins (CCase dr ds dks dl du) =
    case coStrengthenShift sig c g r ins dr of
        StrengthenCo (Is r1) (Is r2) Refl Refl dr0 ->
            case coStrengthenShift sig c g s ins ds of
                StrengthenCo (Is s1) (Is s2) Refl Refl ds0 ->
                    case coArgsStrengthenShift sig c g ks ins dks of
                        StrengthenCoArgs (Is as) (Is bs) Refl Refl dks0 ->
                            case shiftUnreflect c s1 of
                                Refl -> case shiftUnreflect c s2 of
                                    Refl -> case shiftUnreflects c as of
                                        Refl -> case shiftUnreflects c bs of
                                            Refl ->
                                                case tyStrengthenShift sig c (relCtx g) (caseTerm q r1 s1 as) (insertRel g ins) dl of
                                                    StrengthenTy (Is r1') eq1 dl0 -> case shiftTyInj c r1 r1' eq1 of
                                                        Refl -> case tyStrengthenShift sig c (relCtx g) (caseTerm q r2 s2 bs) (insertRel g ins) du of
                                                            StrengthenTy (Is r2') eq2 du0 -> case shiftTyInj c r2 r2' eq2 of
                                                                Refl ->
                                                                    StrengthenCo
                                                                        (Is (TTm (caseTerm q r1 s1 as)))
                                                                        (Is (TTm (caseTerm q r2 s2 bs)))
                                                                        Refl
                                                                        Refl
                                                                        (CCase dr0 ds0 dks0 dl0 du0)
coStrengthenShift sig c g (CoCall f kos) ins (CCall ks d1 d2) =
    case coArgsStrengthenShift sig c g kos ins ks of
        StrengthenCoArgs (Is ts1) (Is ts2) Refl Refl ks0 ->
            case shiftCall c f ts1 of
                Refl -> case shiftCall c f ts2 of
                    Refl -> case shiftCallE c f ts1 of
                        Refl -> case shiftCallE c f ts2 of
                            Refl -> case tyStrengthenShift sig c (relCtx g) (applyArgs f (unreflects ts1)) (insertRel g ins) d1 of
                                StrengthenTy _ _ d10 -> case tyStrengthenShift sig c (relCtx g) (applyArgs f (unreflects ts2)) (insertRel g ins) d2 of
                                    StrengthenTy _ _ d20 -> StrengthenCo (Is (reflect (applyArgs f (unreflects ts1)))) (Is (reflect (applyArgs f (unreflects ts2)))) Refl Refl (CCall ks0 d10 d20)
coStrengthenShift sig c g (CoMultMul c1 c2) ins (CMultMul d1 d2 kp1 kp2 kq1 kq2) =
    case coStrengthenShift sig c g c1 ins d1 of
        StrengthenCo (Is p1) (Is p2) Refl Refl d10 ->
            case coStrengthenShift sig c g c2 ins d2 of
                StrengthenCo (Is q1) (Is q2) Refl Refl d20 ->
                    case kindStrengthenShift sig c g p1 ins kp1 of
                        StrengthenKind (Is kp1k) eqp1 kp10 -> case expectKMult c kp1k eqp1 of
                            Refl -> case kindStrengthenShift sig c g p2 ins kp2 of
                                StrengthenKind (Is kp2k) eqp2 kp20 -> case expectKMult c kp2k eqp2 of
                                    Refl -> case kindStrengthenShift sig c g q1 ins kq1 of
                                        StrengthenKind (Is kq1k) eqq1 kq10 -> case expectKMult c kq1k eqq1 of
                                            Refl -> case kindStrengthenShift sig c g q2 ins kq2 of
                                                StrengthenKind (Is kq2k) eqq2 kq20 -> case expectKMult c kq2k eqq2 of
                                                    Refl -> StrengthenCo (Is (TMultMul p1 q1)) (Is (TMultMul p2 q2)) Refl Refl (CMultMul d10 d20 kp10 kp20 kq10 kq20)
coStrengthenShift sig c g (CoSelMult co) ins (CSelMult v1 v2 d) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is t1) (Is t2) Refl Refl d0 ->
            case funViewUnshift c t1 v1 of
                FunViewUnshift (Is mp1) _ _ Refl Refl Refl v10 ->
                    case funViewUnshift c t2 v2 of
                        FunViewUnshift (Is mp2) _ _ Refl Refl Refl v20 ->
                            StrengthenCo (Is mp1) (Is mp2) Refl Refl (CSelMult v10 v20 d0)
coStrengthenShift sig c g (CoSelMultR rco) ins (CSelMultR v1 v2 d) =
    case rcoStrengthenShift sig c g rco ins d of
        StrengthenRCo (Is t1) (Is t2) Refl Refl d0 ->
            case funViewUnshift c t1 v1 of
                FunViewUnshift (Is mp1) _ _ Refl Refl Refl v10 ->
                    case funViewUnshift c t2 v2 of
                        FunViewUnshift (Is mp2) _ _ Refl Refl Refl v20 ->
                            StrengthenCo (Is mp1) (Is mp2) Refl Refl (CSelMultR v10 v20 d0)
coStrengthenShift sig c g (CoArr tm m cpi c1 c2) ins (CArr km dpi kpi1 kpi2 d1 ra1 ra2 d2 rb1 rb2) =
    case kindStrengthenShift sig c g m ins km of
        StrengthenKind (Is kmk) eqm km0 -> case expectKMatch c kmk eqm of
            Refl -> case coStrengthenShift sig c g cpi ins dpi of
                StrengthenCo (Is mp1) (Is mp2) Refl Refl dpi0 ->
                    case kindStrengthenShift sig c g mp1 ins kpi1 of
                        StrengthenKind (Is kmp1k) eqmp1 kpi10 -> case expectKMult c kmp1k eqmp1 of
                            Refl -> case kindStrengthenShift sig c g mp2 ins kpi2 of
                                StrengthenKind (Is kmp2k) eqmp2 kpi20 -> case expectKMult c kmp2k eqmp2 of
                                    Refl -> case coStrengthenShift sig c g c1 ins d1 of
                                        StrengthenCo (Is a1) (Is a2) Refl Refl d10 ->
                                            case runtimeStrengthenShift sig c g a1 ins ra1 of
                                                StrengthenRuntime (Is s1) (Is r1) Refl ra10 ->
                                                    case runtimeStrengthenShift sig c g a2 ins ra2 of
                                                        StrengthenRuntime (Is s1') (Is r1') Refl ra20 ->
                                                            case coStrengthenShift sig c g c2 ins d2 of
                                                                StrengthenCo (Is b1) (Is b2) Refl Refl d20 ->
                                                                    case runtimeStrengthenShift sig c g b1 ins rb1 of
                                                                        StrengthenRuntime (Is s2) (Is r2) Refl rb10 ->
                                                                            case runtimeStrengthenShift sig c g b2 ins rb2 of
                                                                                StrengthenRuntime (Is s2') (Is r2') Refl rb20 ->
                                                                                    StrengthenCo
                                                                                        (Is (TArr tm m mp1 (TTypeHead s1 r1) (TTypeHead s2 r2) a1 b1))
                                                                                        (Is (TArr tm m mp2 (TTypeHead s1' r1') (TTypeHead s2' r2') a2 b2))
                                                                                        Refl
                                                                                        Refl
                                                                                        (CArr km0 dpi0 kpi10 kpi20 d10 ra10 ra20 d20 rb10 rb20)
coStrengthenShift sig c g (CoAllD tm cm kco cb) ins (CAllD skt dm km1 km2 dk wk1 wk2 kb1 kb2 db) =
    case coStrengthenShift sig c g cm ins dm of
        StrengthenCo (Is mf1) (Is mf2) Refl Refl dm0 ->
            case kindStrengthenShift sig c g mf1 ins km1 of
                StrengthenKind (Is km1k) eqm1 km10 -> case expectKMatch c km1k eqm1 of
                    Refl -> case kindStrengthenShift sig c g mf2 ins km2 of
                        StrengthenKind (Is km2k) eqm2 km20 -> case expectKMatch c km2k eqm2 of
                            Refl -> case kcoStrengthenShift sig c g kco ins dk of
                                StrengthenKCo (Is k1) (Is k2) Refl Refl dk0 ->
                                    case coStrengthenShift sig (Succ c) (EType k1 : g) cb (InsS ins) db of
                                        StrengthenCo (Is b1) (Is b2) Refl Refl db0 ->
                                            case kindStrengthenShift sig (Succ c) (EType k1 : g) b1 (InsS ins) kb1 of
                                                StrengthenKind (Is kb1k) eqb1 kb10 -> case expectKType (Succ c) kb1k eqb1 of
                                                    Refl -> case kindStrengthenShift sig (Succ c) (EType k1 : g) b2 (InsS ins) kb2 of
                                                        StrengthenKind (Is kb2k) eqb2 kb20 -> case expectKType (Succ c) kb2k eqb2 of
                                                            Refl -> case shiftAllDRight c k1 kco b2 of
                                                                Refl ->
                                                                    StrengthenCo
                                                                        (Is (TAll tm mf1 k1 b1))
                                                                        (Is (TAll tm mf2 k2 (adjustAllBody k1 kco b2)))
                                                                        Refl
                                                                        Refl
                                                                        ( CAllD
                                                                            (sameKindTagUnshift c k1 k2 skt)
                                                                            dm0
                                                                            km10
                                                                            km20
                                                                            dk0
                                                                            (wfKindStrengthenShift sig c g k1 ins wk1)
                                                                            (wfKindStrengthenShift sig c g k2 ins wk2)
                                                                            kb10
                                                                            kb20
                                                                            db0
                                                                        )
coStrengthenShift sig c g (CoAll tm m k co) ins (CAll km wk kb1 kb2 d) =
    case kindStrengthenShift sig c g m ins km of
        StrengthenKind (Is kmk) eqm km0 -> case expectKMatch c kmk eqm of
            Refl -> case coStrengthenShift sig (Succ c) (EType k : g) co (InsS ins) d of
                StrengthenCo (Is b1) (Is b2) Refl Refl d0 ->
                    case kindStrengthenShift sig (Succ c) (EType k : g) b1 (InsS ins) kb1 of
                        StrengthenKind (Is kb1k) eqb1 kb10 -> case expectKType (Succ c) kb1k eqb1 of
                            Refl -> case kindStrengthenShift sig (Succ c) (EType k : g) b2 (InsS ins) kb2 of
                                StrengthenKind (Is kb2k) eqb2 kb20 -> case expectKType (Succ c) kb2k eqb2 of
                                    Refl -> StrengthenCo (Is (TAll tm m k b1)) (Is (TAll tm m k b2)) Refl Refl (CAll km0 (wfKindStrengthenShift sig c g k ins wk) kb10 kb20 d0)
coStrengthenShift sig c g (CoExists flag scoped) ins (CExists d h1 h2) =
    case coStrengthenShift sig c g scoped ins d of
        StrengthenCo (Is u1) (Is u2) Refl Refl d0 -> case u1 of
            TAll tm1 m1 k1 b1 -> case m1 of
                TTm e1 -> case e1 of
                    EMatch Unmatchable -> case u2 of
                        TAll tm2 m2 k2 b2 -> case m2 of
                            TTm e2 -> case e2 of
                                EMatch Unmatchable ->
                                    case kindStrengthenShift sig c g (TAll ModeP (TTm (EMatch Unmatchable)) k1 b1) ins h1 of
                                        StrengthenKind (Is kk1) eq1 h10 -> case expectKType c kk1 eq1 of
                                            Refl -> case kindStrengthenShift sig c g (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) ins h2 of
                                                StrengthenKind (Is kk2) eq2 h20 -> case expectKType c kk2 eq2 of
                                                    Refl -> StrengthenCo (Is (TExists flag k1 b1)) (Is (TExists flag k2 b2)) Refl Refl (CExists d0 h10 h20)
coStrengthenShift sig c g (CoPi tm vl vr mp a co) ins (CPi v kmp ka k1 k2 d) =
    case kindStrengthenShift sig c g mp ins kmp of
        StrengthenKind (Is kmpk) eqmp kmp0 -> case expectKMult c kmpk eqmp of
            Refl -> case kindStrengthenShift sig c g a ins ka of
                StrengthenKind (Is kak) eqa ka0 -> case expectKType c kak eqa of
                    Refl -> case coStrengthenShift sig (Succ c) (ERet a : g) co (InsS ins) d of
                        StrengthenCo (Is b1) (Is b2) Refl Refl d0 ->
                            case kindStrengthenShift sig (Succ c) (ERet a : g) b1 (InsS ins) k1 of
                                StrengthenKind (Is kk1) eq1 k10 -> case expectKType (Succ c) kk1 eq1 of
                                    Refl -> case kindStrengthenShift sig (Succ c) (ERet a : g) b2 (InsS ins) k2 of
                                        StrengthenKind (Is kk2) eq2 k20 -> case expectKType (Succ c) kk2 eq2 of
                                            Refl -> case shiftRetFun c tm vl mp a b1 of
                                                Refl -> case shiftRetFun c tm vr mp a b2 of
                                                    Refl -> StrengthenCo (Is (mkRetFun tm vl mp a b1)) (Is (mkRetFun tm vr mp a b2)) Refl Refl (CPi v kmp0 ka0 k10 k20 d0)
coStrengthenShift sig c g (CoPiD tm vl vr cpi c1 c2) ins (CPiD v dpi kmp1 kmp2 d1 ka1 ka2 k1 k2 d2) =
    case coStrengthenShift sig c g cpi ins dpi of
        StrengthenCo (Is mp1) (Is mp2) Refl Refl dpi0 ->
            case kindStrengthenShift sig c g mp1 ins kmp1 of
                StrengthenKind (Is kmp1k) eqmp1 kmp10 -> case expectKMult c kmp1k eqmp1 of
                    Refl -> case kindStrengthenShift sig c g mp2 ins kmp2 of
                        StrengthenKind (Is kmp2k) eqmp2 kmp20 -> case expectKMult c kmp2k eqmp2 of
                            Refl -> case coStrengthenShift sig c g c1 ins d1 of
                                StrengthenCo (Is a1) (Is a2) Refl Refl d10 ->
                                    case kindStrengthenShift sig c g a1 ins ka1 of
                                        StrengthenKind (Is kk1) eq1 ka10 -> case expectKType c kk1 eq1 of
                                            Refl -> case kindStrengthenShift sig c g a2 ins ka2 of
                                                StrengthenKind (Is kk2) eq2 ka20 -> case expectKType c kk2 eq2 of
                                                    Refl -> case coStrengthenShift sig (Succ c) (ERet a1 : g) c2 (InsS ins) d2 of
                                                        StrengthenCo (Is b1) (Is b2) Refl Refl d20 ->
                                                            case kindStrengthenShift sig (Succ c) (ERet a1 : g) b1 (InsS ins) k1 of
                                                                StrengthenKind (Is kb1) eqb1 k10 -> case expectKType (Succ c) kb1 eqb1 of
                                                                    Refl -> case kindStrengthenShift sig (Succ c) (ERet a1 : g) b2 (InsS ins) k2 of
                                                                        StrengthenKind (Is kb2) eqb2 k20 -> case expectKType (Succ c) kb2 eqb2 of
                                                                            Refl -> case shiftRetFun c tm vl mp1 a1 b1 of
                                                                                Refl -> case shiftRetFun c tm vr mp2 a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1)))) of
                                                                                    Refl -> case shiftPiDRight c c1 b2 of
                                                                                        Refl ->
                                                                                            StrengthenCo
                                                                                                (Is (mkRetFun tm vl mp1 a1 b1))
                                                                                                (Is (mkRetFun tm vr mp2 a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1))))))
                                                                                                Refl
                                                                                                Refl
                                                                                                (CPiD v dpi0 kmp10 kmp20 d10 ka10 ka20 k10 k20 d20)
coStrengthenShift sig c g (CoCoArr e1 e2 b) ins (CCoArr kt1 ks1 kt2 ks2 kb1 kb2 d1 d2 db ad) =
    case coStrengthenShift sig c g e1 ins d1 of
        StrengthenCo (Is t1) (Is t2) Refl Refl d10 ->
            case coStrengthenShift sig c g e2 ins d2 of
                StrengthenCo (Is s1) (Is s2) Refl Refl d20 ->
                    case kindStrengthenShift sig c g t1 ins kt1 of
                        StrengthenKind (Is k1) Refl kt10 ->
                            case kindStrengthenShift sig c g s1 ins ks1 of
                                StrengthenKind (Is k1') Refl ks10 ->
                                    case kindStrengthenShift sig c g t2 ins kt2 of
                                        StrengthenKind (Is k2) Refl kt20 ->
                                            case kindStrengthenShift sig c g s2 ins ks2 of
                                                StrengthenKind (Is k2') Refl ks20 ->
                                                    case coStrengthenShift sig (Succ c) (ECoer t1 s1 : g) b (InsS ins) db of
                                                        StrengthenCo (Is b1) (Is b2) Refl Refl db0 ->
                                                            case kindStrengthenShift sig (Succ c) (ECoer t1 s1 : g) b1 (InsS ins) kb1 of
                                                                StrengthenKind (Is kb1k) eqb1 kb10 -> case expectKType (Succ c) kb1k eqb1 of
                                                                    Refl -> case kindStrengthenShift sig (Succ c) (ECoer t1 s1 : g) b2 (InsS ins) kb2 of
                                                                        StrengthenKind (Is kb2k) eqb2 kb20 -> case expectKType (Succ c) kb2k eqb2 of
                                                                            Refl -> case shiftCoArrRight c e1 e2 b2 of
                                                                                Refl ->
                                                                                    StrengthenCo
                                                                                        (Is (TCoArr k1 k1' t1 s1 b1))
                                                                                        (Is (TCoArr k2 k2' t2 s2 (instCo (shiftTy (Succ Zero) b2) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))))))
                                                                                        Refl
                                                                                        Refl
                                                                                        (CCoArr kt10 ks10 kt20 ks20 kb10 kb20 d10 d20 db0 (devoidUnshift (Succ c) (True : []) b ad))
coStrengthenShift sig c g (CoPiDom co) ins (CPiDom d) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is u1) (Is u2) Refl Refl d0 -> case u1 of
            TPi _ _ _ a1 _ -> case u2 of
                TPi _ _ _ a2 _ -> StrengthenCo (Is a1) (Is a2) Refl Refl (CPiDom d0)
coStrengthenShift sig c g (CoDom co) ins (CDom v1 v2 d) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is t1) (Is t2) Refl Refl d0 ->
            case funViewUnshift c t1 v1 of
                FunViewUnshift _ (Is a1) _ Refl Refl Refl v10 ->
                    case funViewUnshift c t2 v2 of
                        FunViewUnshift _ (Is a2) _ Refl Refl Refl v20 ->
                            StrengthenCo (Is a1) (Is a2) Refl Refl (CDom v10 v20 d0)
coStrengthenShift sig c g (CoCod co) ins (CCod d) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is u1) (Is u2) Refl Refl d0 -> case unshiftTy c u1 Refl of
            Refl -> case u1 of
                TArr _ _ _ _ _ _ b1 -> case unshiftTy c u2 Refl of
                    Refl -> case u2 of
                        TArr _ _ _ _ _ _ b2 ->
                            StrengthenCo (Is b1) (Is b2) Refl Refl (CCod d0)
coStrengthenShift sig c g (CoInst co arg) ins (CInst d da kt1 kt2) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is u1) (Is u2) Refl Refl d0 -> case u1 of
            TAll _ _ k1 b1 -> case u2 of
                TAll _ _ k2 b2 -> case coStrengthenShift sig c g arg ins da of
                    StrengthenCo (Is t1) (Is t2) Refl Refl da0 ->
                        case kindStrengthenShift sig c g t1 ins kt1 of
                            StrengthenKind (Is kk1) eq1 kt1' -> case shiftKindInj c k1 kk1 eq1 of
                                Refl -> case kindStrengthenShift sig c g t2 ins kt2 of
                                    StrengthenKind (Is kk2) eq2 kt2' -> case shiftKindInj c k2 kk2 eq2 of
                                        Refl -> case shiftInstTy Zero c LEZero (typeRepl t1) b1 of
                                            Refl -> case shiftInstTy Zero c LEZero (typeRepl t2) b2 of
                                                Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t1) of
                                                    Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t2) of
                                                        Refl -> case shiftUnreflect c t1 of
                                                            Refl -> case shiftUnreflect c t2 of
                                                                Refl -> StrengthenCo (Is (instTy b1 t1)) (Is (instTy b2 t2)) Refl Refl (CInst d0 da0 kt1' kt2')
coStrengthenShift sig c g (CoInstR co arg) ins (CInstR d da kt1 kt2) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is u1) (Is u2) Refl Refl d0 -> case u1 of
            TPi _ _ _ a1 b1 -> case u2 of
                TPi _ _ _ a2 b2 -> case coStrengthenShift sig c g arg ins da of
                    StrengthenCo (Is t1) (Is t2) Refl Refl da0 ->
                        case kindStrengthenShift sig c g t1 ins kt1 of
                            StrengthenKind (Is kk1) eq1 kt1' -> case shiftKindInj c (kVal a1) kk1 eq1 of
                                Refl -> case kindStrengthenShift sig c g t2 ins kt2 of
                                    StrengthenKind (Is kk2) eq2 kt2' -> case shiftKindInj c (kVal a2) kk2 eq2 of
                                        Refl -> case shiftInstTy Zero c LEZero (typeRepl t1) b1 of
                                            Refl -> case shiftInstTy Zero c LEZero (typeRepl t2) b2 of
                                                Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t1) of
                                                    Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t2) of
                                                        Refl -> case shiftUnreflect c t1 of
                                                            Refl -> case shiftUnreflect c t2 of
                                                                Refl -> StrengthenCo (Is (instTy b1 t1)) (Is (instTy b2 t2)) Refl Refl (CInstR d0 da0 kt1' kt2')
coStrengthenShift sig c g (CoCoInst co c1 c2) ins (CCoInst d dc1 dc2) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is u1) (Is u2) Refl Refl d0 -> case u1 of
            TCoArr _ _ l1 r1 b1 -> case u2 of
                TCoArr _ _ l2 r2 b2 -> case coStrengthenShift sig c g c1 ins dc1 of
                    StrengthenCo (Is l1') (Is r1') eql1 eqr1 dc10 -> case shiftTyInj c l1 l1' eql1 of
                        Refl -> case shiftTyInj c r1 r1' eqr1 of
                            Refl -> case coStrengthenShift sig c g c2 ins dc2 of
                                StrengthenCo (Is l2') (Is r2') eql2 eqr2 dc20 -> case shiftTyInj c l2 l2' eql2 of
                                    Refl -> case shiftTyInj c r2 r2' eqr2 of
                                        Refl -> case shiftInstTy Zero c LEZero (coerRepl c1) b1 of
                                            Refl -> case shiftInstTy Zero c LEZero (coerRepl c2) b2 of
                                                Refl -> StrengthenCo (Is (instCo b1 c1)) (Is (instCo b2 c2)) Refl Refl (CCoInst d0 dc10 dc20)
coStrengthenShift sig c g (CoGReflFun h scoped) ins (CGReflFun kt) =
    case kindStrengthenShift sig c g (TCast h scoped) ins kt of
        StrengthenKind _ Refl kt0 -> StrengthenCo (Is h) (Is (TCast h scoped)) Refl Refl (CGReflFun kt0)
coStrengthenShift sig c g (CoGRefl t co) ins (CGRefl kt d kc) =
    case kindStrengthenShift sig c g t ins kt of
        StrengthenKind (Is (KTy (KClassVal _) a1)) Refl kt0 ->
            case coStrengthenShift sig c g co ins d of
                StrengthenCo (Is a1') (Is a2'') eq1 Refl d0 -> case shiftTyInj c a1 a1' eq1 of
                    Refl -> case shiftUnreflect c t of
                        Refl -> case kindStrengthenShift sig c g (TTm (ECast (unreflect t) co)) ins kc of
                            StrengthenKind (Is (KTy (KClassVal _) a2_)) Refl kc0 -> case shiftTyInj c a2'' a2_ Refl of
                                Refl -> StrengthenCo (Is t) (Is (TTm (ECast (unreflect t) co))) Refl Refl (CGRefl kt0 d0 kc0)
                            StrengthenKind (Is (KTy KClassSort _)) eqk _ -> case eqk of {}
                            StrengthenKind (Is (KFun _ _ _)) eqk _ -> case eqk of {}
                            StrengthenKind (Is (KCoFun _ _ _)) eqk _ -> case eqk of {}
        StrengthenKind (Is (KTy KClassSort _)) eq _ -> case eq of {}
        StrengthenKind (Is (KFun _ _ _)) eq _ -> case eq of {}
        StrengthenKind (Is (KCoFun _ _ _)) eq _ -> case eq of {}
coStrengthenShift sig c g (CoFieldR j k xs kos es rco) ins (CFieldR r eqSp1 eqSp2 ld lc sl1 sl2 sa ok eq1 eq2) =
    case rcoStrengthenShift sig c g rco ins r of
        StrengthenRCo (Is u1) (Is u2) Refl Refl r0 ->
            case shiftTConSpineInv c u1 eqSp1 of
                ShiftConSpineInv (Is ts1) Refl eqSp10 ->
                    case shiftTConSpineInv c u2 eqSp2 of
                        ShiftConSpineInv (Is ts2) Refl eqSp20 ->
                            case algKinds sig ld of
                                Is ks -> case sameLenKindsShift c ks ts1 of
                                    Refl -> case sameLenKindsShift c ks ts2 of
                                        Refl -> case slotVal sig ld lc sa of
                                            Is2 slots _ -> case shiftRevTys c ts1 of
                                                Refl -> case shiftRevTys c ts2 of
                                                    Refl -> case shiftPushXsOrdR c (slotOrder slots) j rco xs Zero xs kos es of
                                                        Refl -> case shiftPushKosOrdR c (slotOrder slots) j rco xs Zero kos es kos es of
                                                            Refl -> case shiftPushEsOrdR c (slotOrder slots) j rco xs Zero kos es kos es of
                                                                Refl ->
                                                                    case instSlotAtShiftInv c slots k (revTys ts1) xs kos es eq1 of
                                                                        InstSlotAtShiftInv t1 Refl eq10 ->
                                                                            case instSlotAtShiftInv
                                                                                c
                                                                                slots
                                                                                k
                                                                                (revTys ts2)
                                                                                (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
                                                                                (pushKosOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                                                                                (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                                                                                eq2 of
                                                                                InstSlotAtShiftInv t2 Refl eq20 ->
                                                                                    StrengthenCo
                                                                                        t1
                                                                                        t2
                                                                                        Refl
                                                                                        Refl
                                                                                        (CFieldR r0 eqSp10 eqSp20 ld lc sl1 sl2 sa (slotsOkStrengthenShift sig c g slots xs kos es (revTys ts1) ins ok) eq10 eq20)
coStrengthenShift sig c g (CoCoArrL rco) ins (CCoArrL r) =
    case rcoStrengthenShift sig c g rco ins r of
        StrengthenRCo (Is w1) (Is w2) Refl Refl r0 -> case w1 of
            TCoArr _ _ t1 _ _ -> case w2 of
                TCoArr _ _ u1 _ _ -> StrengthenCo (Is t1) (Is u1) Refl Refl (CCoArrL r0)
coStrengthenShift sig c g (CoCoArrR rco) ins (CCoArrR r) =
    case rcoStrengthenShift sig c g rco ins r of
        StrengthenRCo (Is w1) (Is w2) Refl Refl r0 -> case w1 of
            TCoArr _ _ _ t2 _ -> case w2 of
                TCoArr _ _ _ u2 _ -> StrengthenCo (Is t2) (Is u2) Refl Refl (CCoArrR r0)
coStrengthenShift sig c g (CoKindDom kco) ins (CKindDom dk) =
    case kcoStrengthenShift sig c g kco ins dk of
        StrengthenKCo (Is (KTy (KClassVal _) a1)) (Is (KTy (KClassVal _) a2)) Refl Refl dk0 ->
            StrengthenCo (Is a1) (Is a2) Refl Refl (CKindDom dk0)
        StrengthenKCo (Is (KTy KClassSort _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenKCo (Is (KFun _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenKCo (Is (KCoFun _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenKCo (Is (KTy (KClassVal _) _)) (Is (KTy KClassSort _)) Refl eq2 _ -> case eq2 of {}
        StrengthenKCo (Is (KTy (KClassVal _) _)) (Is (KFun _ _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenKCo (Is (KTy (KClassVal _) _)) (Is (KCoFun _ _ _)) Refl eq2 _ -> case eq2 of {}
coStrengthenShift sig c g (CoKindDom kco) ins (CKindDomSort dk) =
    case kcoStrengthenShift sig c g kco ins dk of
        StrengthenKCo (Is (KTy KClassSort h1)) (Is (KTy KClassSort h2)) Refl Refl dk0 ->
            StrengthenCo (Is h1) (Is h2) Refl Refl (CKindDomSort dk0)
        StrengthenKCo (Is (KTy (KClassVal _) _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenKCo (Is (KFun _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenKCo (Is (KCoFun _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenKCo (Is (KTy KClassSort _)) (Is (KTy (KClassVal _) _)) Refl eq2 _ -> case eq2 of {}
        StrengthenKCo (Is (KTy KClassSort _)) (Is (KFun _ _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenKCo (Is (KTy KClassSort _)) (Is (KCoFun _ _ _)) Refl eq2 _ -> case eq2 of {}
coStrengthenShift sig c g (CoLam tm mp ca cb) ins (CLam kmp da icr1 icr2 ka1 ka2 db du1 fr1 rb1 du2 fr2 rb2) =
    case kindStrengthenShift sig c g mp ins kmp of
        StrengthenKind (Is kmpk) eqmp kmp0 -> case expectKMult c kmpk eqmp of
            Refl -> case coStrengthenShift sig c g ca ins da of
                StrengthenCo (Is a1) (Is a2) Refl Refl da0 ->
                    case kindStrengthenShift sig c g a1 ins ka1 of
                        StrengthenKind (Is (KTy KClassSort h1)) Refl ka10 -> case unshiftTy c h1 Refl of
                            Refl -> case h1 of
                                TTypeHead _ r1 ->
                                    case kindStrengthenShift sig c g a2 ins ka2 of
                                        StrengthenKind (Is (KTy KClassSort h2)) Refl ka20 -> case unshiftTy c h2 Refl of
                                            Refl -> case h2 of
                                                TTypeHead _ r2 ->
                                                    case coStrengthenShift sig (Succ c) (ETerm a1 : g) cb (InsS ins) db of
                                                        StrengthenCo (Is u1) (Is u2) Refl Refl db0 ->
                                                            case shiftUnreflect (Succ c) u1 of
                                                                Refl -> case shiftUnreflect (Succ c) u2 of
                                                                    Refl -> case tyStrengthenShift sig (Succ c) (ETerm a1 : relCtx g) (unreflect u1) (InsS (insertRel g ins)) du1 of
                                                                        StrengthenTy (Is b1) Refl du10 ->
                                                                            case shiftInstTy Zero c LEZero (coerRepl (CoRefl unitBody)) b1 of
                                                                                Refl -> case runtimeStrengthenShift sig c g (lowerTy b1) ins rb1 of
                                                                                    StrengthenRuntime (Is sr) (Is rr) Refl rb10 ->
                                                                                        case tyStrengthenShift sig (Succ c) (ETerm a1 : relCtx g) (unreflect u2) (InsS (insertRel g ins)) du2 of
                                                                                            StrengthenTy (Is b2) Refl du20 ->
                                                                                                case shiftInstTy Zero c LEZero (coerRepl (CoRefl unitBody)) b2 of
                                                                                                    Refl -> case runtimeStrengthenShift sig c g (lowerTy b2) ins rb2 of
                                                                                                        StrengthenRuntime (Is sr2) (Is rr2) eqr2 rb20 ->
                                                                                                            case shiftTyInj c (TTypeHead sr rr) (TTypeHead sr2 rr2) eqr2 of
                                                                                                                Refl -> case shiftLamBody c ca (unreflect u2) of
                                                                                                                    Refl ->
                                                                                                                        StrengthenCo
                                                                                                                            (Is (TTm (ELam tm mp a1 (unreflect u1))))
                                                                                                                            (Is (TTm (ELam tm mp a2 (adjustLamBody ca (unreflect u2)))))
                                                                                                                            Refl
                                                                                                                            Refl
                                                                                                                            ( CLam
                                                                                                                                kmp0
                                                                                                                                da0
                                                                                                                                (isConcreteRepUnshift c r1 icr1)
                                                                                                                                (isConcreteRepUnshift c r2 icr2)
                                                                                                                                ka10
                                                                                                                                ka20
                                                                                                                                db0
                                                                                                                                du10
                                                                                                                                (freshZeroUnshift c b1 fr1)
                                                                                                                                rb10
                                                                                                                                du20
                                                                                                                                (freshZeroUnshift c b2 fr2)
                                                                                                                                rb20
                                                                                                                            )
                                        StrengthenKind (Is (KTy (KClassVal _) _)) eq2 _ -> case eq2 of {}
                                        StrengthenKind (Is (KFun _ _ _)) eq2 _ -> case eq2 of {}
                                        StrengthenKind (Is (KCoFun _ _ _)) eq2 _ -> case eq2 of {}
                        StrengthenKind (Is (KTy (KClassVal _) _)) eq1 _ -> case eq1 of {}
                        StrengthenKind (Is (KFun _ _ _)) eq1 _ -> case eq1 of {}
                        StrengthenKind (Is (KCoFun _ _ _)) eq1 _ -> case eq1 of {}
coStrengthenShift sig c g (CoLamR tm vl vr mp ca cb) ins (CLamR v kmp da ka1 ka2 db kr1 du1 kr2 du2) =
    case kindStrengthenShift sig c g mp ins kmp of
        StrengthenKind (Is kmpk) eqmp kmp0 -> case expectKMult c kmpk eqmp of
            Refl -> case coStrengthenShift sig c g ca ins da of
                StrengthenCo (Is a1) (Is a2) Refl Refl da0 ->
                    case kindStrengthenShift sig c g a1 ins ka1 of
                        StrengthenKind (Is kk1) eq1 ka10 -> case expectKType c kk1 eq1 of
                            Refl -> case kindStrengthenShift sig c g a2 ins ka2 of
                                StrengthenKind (Is kk2) eq2 ka20 -> case expectKType c kk2 eq2 of
                                    Refl -> case coStrengthenShift sig (Succ c) (ERet a1 : g) cb (InsS ins) db of
                                        StrengthenCo (Is u1) (Is u2) Refl Refl db0 ->
                                            case shiftUnreflect (Succ c) u1 of
                                                Refl -> case shiftUnreflect (Succ c) u2 of
                                                    Refl -> case tyStrengthenShift sig (Succ c) (ERet a1 : relCtx g) (unreflect u1) (InsS (insertRel g ins)) du1 of
                                                        StrengthenTy (Is r1) Refl du10 ->
                                                            case kindStrengthenShift sig (Succ c) (ERet a1 : relCtx g) r1 (InsS (insertRel g ins)) kr1 of
                                                                StrengthenKind (Is kr1k) eqr1 kr10 -> case expectKType (Succ c) kr1k eqr1 of
                                                                    Refl -> case tyStrengthenShift sig (Succ c) (ERet a1 : relCtx g) (unreflect u2) (InsS (insertRel g ins)) du2 of
                                                                        StrengthenTy (Is r2) Refl du20 ->
                                                                            case kindStrengthenShift sig (Succ c) (ERet a1 : relCtx g) r2 (InsS (insertRel g ins)) kr2 of
                                                                                StrengthenKind (Is kr2k) eqr2 kr20 -> case expectKType (Succ c) kr2k eqr2 of
                                                                                    Refl -> case shiftLamBody c ca (unreflect u2) of
                                                                                        Refl ->
                                                                                            StrengthenCo
                                                                                                (Is (TTm (ELamR tm vl mp a1 (unreflect u1))))
                                                                                                (Is (TTm (ELamR tm vr mp a2 (adjustLamBody ca (unreflect u2)))))
                                                                                                Refl
                                                                                                Refl
                                                                                                (CLamR v kmp0 da0 ka10 ka20 db0 kr10 du10 kr20 du20)
coStrengthenShift sig c g (CoTLam tm kco cb) ins (CTLam skt dk wk1 wk2 db kr1 du1 kr2 du2) =
    case kcoStrengthenShift sig c g kco ins dk of
        StrengthenKCo (Is k1) (Is k2) Refl Refl dk0 ->
            case coStrengthenShift sig (Succ c) (EType k1 : g) cb (InsS ins) db of
                StrengthenCo (Is u1) (Is u2) Refl Refl db0 ->
                    case shiftUnreflect (Succ c) u1 of
                        Refl -> case shiftUnreflect (Succ c) u2 of
                            Refl -> case tyStrengthenShift sig (Succ c) (EType k1 : relCtx g) (unreflect u1) (InsS (insertRel g ins)) du1 of
                                StrengthenTy (Is r1) Refl du10 ->
                                    case kindStrengthenShift sig (Succ c) (EType k1 : relCtx g) r1 (InsS (insertRel g ins)) kr1 of
                                        StrengthenKind (Is kr1k) eqr1 kr10 -> case expectKType (Succ c) kr1k eqr1 of
                                            Refl -> case tyStrengthenShift sig (Succ c) (EType k1 : relCtx g) (unreflect u2) (InsS (insertRel g ins)) du2 of
                                                StrengthenTy (Is r2) Refl du20 ->
                                                    case kindStrengthenShift sig (Succ c) (EType k1 : relCtx g) r2 (InsS (insertRel g ins)) kr2 of
                                                        StrengthenKind (Is kr2k) eqr2 kr20 -> case expectKType (Succ c) kr2k eqr2 of
                                                            Refl -> case shiftTLamBody c k1 kco (unreflect u2) of
                                                                Refl ->
                                                                    StrengthenCo
                                                                        (Is (TTm (ETLam tm k1 (unreflect u1))))
                                                                        (Is (TTm (ETLam tm k2 (adjustTLamBody k1 kco (unreflect u2)))))
                                                                        Refl
                                                                        Refl
                                                                        ( CTLam
                                                                            (sameKindTagUnshift c k1 k2 skt)
                                                                            dk0
                                                                            (wfKindStrengthenShift sig c g k1 ins wk1)
                                                                            (wfKindStrengthenShift sig c g k2 ins wk2)
                                                                            db0
                                                                            kr10
                                                                            du10
                                                                            kr20
                                                                            du20
                                                                        )
coStrengthenShift sig c g (CoCoLam e1 e2 cb) ins (CCoLam kt1 ks1 kt2 ks2 d1 d2 db ad kr1 du1 kr2 du2) =
    case coStrengthenShift sig c g e1 ins d1 of
        StrengthenCo (Is t1) (Is t2) Refl Refl d10 ->
            case coStrengthenShift sig c g e2 ins d2 of
                StrengthenCo (Is s1) (Is s2) Refl Refl d20 ->
                    case kindStrengthenShift sig c g t1 ins kt1 of
                        StrengthenKind _ Refl kt10 ->
                            case kindStrengthenShift sig c g s1 ins ks1 of
                                StrengthenKind _ Refl ks10 ->
                                    case kindStrengthenShift sig c g t2 ins kt2 of
                                        StrengthenKind _ Refl kt20 ->
                                            case kindStrengthenShift sig c g s2 ins ks2 of
                                                StrengthenKind _ Refl ks20 ->
                                                    case coStrengthenShift sig (Succ c) (ECoer t1 s1 : g) cb (InsS ins) db of
                                                        StrengthenCo (Is u1) (Is u2) Refl Refl db0 ->
                                                            case shiftUnreflect (Succ c) u1 of
                                                                Refl -> case shiftUnreflect (Succ c) u2 of
                                                                    Refl -> case tyStrengthenShift sig (Succ c) (ECoer t1 s1 : relCtx g) (unreflect u1) (InsS (insertRel g ins)) du1 of
                                                                        StrengthenTy (Is r1) Refl du10 ->
                                                                            case kindStrengthenShift sig (Succ c) (ECoer t1 s1 : relCtx g) r1 (InsS (insertRel g ins)) kr1 of
                                                                                StrengthenKind (Is kr1k) eqr1 kr10 -> case expectKType (Succ c) kr1k eqr1 of
                                                                                    Refl -> case tyStrengthenShift sig (Succ c) (ECoer t1 s1 : relCtx g) (unreflect u2) (InsS (insertRel g ins)) du2 of
                                                                                        StrengthenTy (Is r2) Refl du20 ->
                                                                                            case kindStrengthenShift sig (Succ c) (ECoer t1 s1 : relCtx g) r2 (InsS (insertRel g ins)) kr2 of
                                                                                                StrengthenKind (Is kr2k) eqr2 kr20 -> case expectKType (Succ c) kr2k eqr2 of
                                                                                                    Refl -> case shiftCoLamBody c e1 e2 (unreflect u2) of
                                                                                                        Refl ->
                                                                                                            StrengthenCo
                                                                                                                (Is (TTm (ECoLam t1 s1 (unreflect u1))))
                                                                                                                (Is (TTm (ECoLam t2 s2 (adjustCoLamBody e1 e2 (unreflect u2)))))
                                                                                                                Refl
                                                                                                                Refl
                                                                                                                ( CCoLam
                                                                                                                    kt10
                                                                                                                    ks10
                                                                                                                    kt20
                                                                                                                    ks20
                                                                                                                    d10
                                                                                                                    d20
                                                                                                                    db0
                                                                                                                    (devoidUnshift (Succ c) (True : []) cb ad)
                                                                                                                    kr10
                                                                                                                    du10
                                                                                                                    kr20
                                                                                                                    du20
                                                                                                                )
coStrengthenShift sig c g (CoFix ca cb) ins (CFix da ka1 ka2 db du1 du2) =
    case coStrengthenShift sig c g ca ins da of
        StrengthenCo (Is a1) (Is a2) Refl Refl da0 ->
            case kindStrengthenShift sig c g a1 ins ka1 of
                StrengthenKind (Is kk1) eq1 ka10 -> case expectKType c kk1 eq1 of
                    Refl -> case kindStrengthenShift sig c g a2 ins ka2 of
                        StrengthenKind (Is kk2) eq2 ka20 -> case expectKType c kk2 eq2 of
                            Refl -> case coStrengthenShift sig (Succ c) (ETerm a1 : g) cb (InsS ins) db of
                                StrengthenCo (Is u1) (Is u2) Refl Refl db0 ->
                                    case shiftUnreflect (Succ c) u1 of
                                        Refl -> case shiftUnreflect (Succ c) u2 of
                                            Refl -> case shiftShiftTy (LEZero :: LE Zero c) a1 of
                                                Refl -> case tyStrengthenShift sig (Succ c) (ETerm a1 : relCtx g) (unreflect u1) (InsS (insertRel g ins)) du1 of
                                                    StrengthenTy (Is r1) eqr1 du10 -> case shiftTyInj (Succ c) (shiftTy Zero a1) r1 eqr1 of
                                                        Refl -> case tyStrengthenShift sig (Succ c) (ETerm a1 : relCtx g) (unreflect u2) (InsS (insertRel g ins)) du2 of
                                                            StrengthenTy (Is r2) eqr2 du20 -> case shiftTyInj (Succ c) (shiftTy Zero a1) r2 eqr2 of
                                                                Refl -> case shiftFixBody c ca (unreflect u2) of
                                                                    Refl ->
                                                                        StrengthenCo
                                                                            (Is (TTm (EFix a1 (unreflect u1))))
                                                                            (Is (TTm (EFix a2 (adjustFixBody ca (unreflect u2)))))
                                                                            Refl
                                                                            Refl
                                                                            (CFix da0 ka10 ka20 db0 du10 du20)
coStrengthenShift sig c g (CoLet mp ca ce cb) ins (CLet kmp da ka1 ka2 de dv1 dv2 db du1 fr1 li1 du2 fr2 li2) =
    case kindStrengthenShift sig c g mp ins kmp of
        StrengthenKind (Is kmpk) eqmp kmp0 -> case expectKMult c kmpk eqmp of
            Refl -> case coStrengthenShift sig c g ca ins da of
                StrengthenCo (Is a1) (Is a2) Refl Refl da0 ->
                    case kindStrengthenShift sig c g a1 ins ka1 of
                        StrengthenKind (Is kk1) eq1 ka10 -> case expectKType c kk1 eq1 of
                            Refl -> case kindStrengthenShift sig c g a2 ins ka2 of
                                StrengthenKind (Is kk2) eq2 ka20 -> case expectKType c kk2 eq2 of
                                    Refl -> case coStrengthenShift sig c g ce ins de of
                                        StrengthenCo (Is v1) (Is v2) Refl Refl de0 ->
                                            case shiftUnreflect c v1 of
                                                Refl -> case shiftUnreflect c v2 of
                                                    Refl -> case tyStrengthenShift sig c (relCtx g) (unreflect v1) (insertRel g ins) dv1 of
                                                        StrengthenTy (Is ta1) eqa1 dv10 -> case shiftTyInj c a1 ta1 eqa1 of
                                                            Refl -> case tyStrengthenShift sig c (relCtx g) (unreflect v2) (insertRel g ins) dv2 of
                                                                StrengthenTy (Is ta2) eqa2 dv20 -> case shiftTyInj c a2 ta2 eqa2 of
                                                                    Refl -> case coStrengthenShift sig (Succ c) (ETerm a1 : g) cb (InsS ins) db of
                                                                        StrengthenCo (Is u1) (Is u2) Refl Refl db0 ->
                                                                            case shiftUnreflect (Succ c) u1 of
                                                                                Refl -> case shiftUnreflect (Succ c) u2 of
                                                                                    Refl -> case tyStrengthenShift sig (Succ c) (ETerm a1 : relCtx g) (unreflect u1) (InsS (insertRel g ins)) du1 of
                                                                                        StrengthenTy (Is r1) Refl du10 ->
                                                                                            case tyStrengthenShift sig (Succ c) (ETerm a1 : relCtx g) (unreflect u2) (InsS (insertRel g ins)) du2 of
                                                                                                StrengthenTy (Is r2) Refl du20 ->
                                                                                                    case shiftLamBody c ca (unreflect u2) of
                                                                                                        Refl ->
                                                                                                            StrengthenCo
                                                                                                                (Is (TTm (ELet mp a1 (unreflect v1) (unreflect u1))))
                                                                                                                (Is (TTm (ELet mp a2 (unreflect v2) (adjustLamBody ca (unreflect u2)))))
                                                                                                                Refl
                                                                                                                Refl
                                                                                                                (CLet kmp0 da0 ka10 ka20 de0 dv10 dv20 db0 du10 (freshZeroUnshift c r1 fr1) (letIndexUnshift c mp (unreflect u1) li1) du20 (freshZeroUnshift c r2 fr2) (letIndexUnshift c mp (unreflect u2) li2))
coStrengthenShift sig c g (CoAbsurd dr c1 c2) ins (CAbsurd ddr rr1 rr2 dc1 ap1 dc2 ap2) =
    case coStrengthenShift sig c g dr ins ddr of
        StrengthenCo (Is r1) (Is r2) Refl Refl ddr0 ->
            case runtimeStrengthenShift sig c g r1 ins rr1 of
                StrengthenRuntime _ _ _ rr10 ->
                    case runtimeStrengthenShift sig c g r2 ins rr2 of
                        StrengthenRuntime _ _ _ rr20 ->
                            case coStrengthenShift sig c (relCtx g) c1 (insertRel g ins) dc1 of
                                StrengthenCo (Is t1) (Is s1) Refl Refl dc10 ->
                                    case coStrengthenShift sig c (relCtx g) c2 (insertRel g ins) dc2 of
                                        StrengthenCo (Is t2) (Is s2) Refl Refl dc20 ->
                                            StrengthenCo
                                                (Is (TTm (EAbsurd r1 c1)))
                                                (Is (TTm (EAbsurd r2 c2)))
                                                Refl
                                                Refl
                                                (CAbsurd ddr0 rr10 rr20 dc10 (apartStrengthen c t1 s1 ap1) dc20 (apartStrengthen c t2 s2 ap2))
coStrengthenShift sig c g (CoTypeHead s cr) ins (CTypeHead d kr1 kr2) = case coStrengthenShift sig c g cr ins d of
    StrengthenCo (Is r1) (Is r2) Refl Refl d0 ->
        case kindStrengthenShift sig c g r1 ins kr1 of
            StrengthenKind (Is k1) eq1 kr10 -> case expectKRep c k1 eq1 of
                Refl -> case kindStrengthenShift sig c g r2 ins kr2 of
                    StrengthenKind (Is k2) eq2 kr20 -> case expectKRep c k2 eq2 of
                        Refl -> StrengthenCo (Is (TTypeHead s r1)) (Is (TTypeHead s r2)) Refl Refl (CTypeHead d0 kr10 kr20)
coStrengthenShift sig c g (CoTypeHeadRep co) ins (CTypeHeadRep d) = case coStrengthenShift sig c g co ins d of
    StrengthenCo (Is w1) (Is w2) Refl Refl d0 -> case unshiftTy c w1 Refl of
        Refl -> case w1 of
            TTypeHead _ r1 -> case unshiftTy c w2 Refl of
                Refl -> case w2 of
                    TTypeHead _ r2 -> StrengthenCo (Is r1) (Is r2) Refl Refl (CTypeHeadRep d0)
coStrengthenShift sig c g (CoRepBoxed cl) ins (CRepBoxed d kl1 kl2) = case coStrengthenShift sig c g cl ins d of
    StrengthenCo (Is l1) (Is l2) Refl Refl d0 ->
        case kindStrengthenShift sig c g l1 ins kl1 of
            StrengthenKind (Is k1) eq1 kl10 -> case expectKLevity c k1 eq1 of
                Refl -> case kindStrengthenShift sig c g l2 ins kl2 of
                    StrengthenKind (Is k2) eq2 kl20 -> case expectKLevity c k2 eq2 of
                        Refl -> StrengthenCo (Is (TRepBoxed l1)) (Is (TRepBoxed l2)) Refl Refl (CRepBoxed d0 kl10 kl20)
coStrengthenShift sig c g (CoRepBoxedLev co) ins (CRepBoxedLev d) = case coStrengthenShift sig c g co ins d of
    StrengthenCo (Is w1) (Is w2) Refl Refl d0 -> case unshiftTy c w1 Refl of
        Refl -> case w1 of
            TRepBoxed l1 -> case unshiftTy c w2 Refl of
                Refl -> case w2 of
                    TRepBoxed l2 -> StrengthenCo (Is l1) (Is l2) Refl Refl (CRepBoxedLev d0)
coStrengthenShift sig c g (CoRepTuple cs) ins (CRepTuple ds kr1 kr2) = case coArgsStrengthenShift sig c g cs ins ds of
    StrengthenCoArgs (Is rs1) (Is rs2) Refl Refl ds0 ->
        StrengthenCo
            (Is (TRepTuple rs1))
            (Is (TRepTuple rs2))
            Refl
            Refl
            (CRepTuple ds0 (krepTysStrengthenShift sig c g rs1 ins kr1) (krepTysStrengthenShift sig c g rs2 ins kr2))
coStrengthenShift sig c g (CoRepTupleNth _ co) ins (CRepTupleNth d l1 l2) = case coStrengthenShift sig c g co ins d of
    StrengthenCo (Is w1) (Is w2) Refl Refl d0 -> case unshiftTy c w1 Refl of
        Refl -> case w1 of
            TRepTuple rs1 -> case unshiftTy c w2 Refl of
                Refl -> case w2 of
                    TRepTuple rs2 -> case lookupShiftTyInv c rs1 l1 of
                        LookupShiftTyInv r1 Refl l10 -> case lookupShiftTyInv c rs2 l2 of
                            LookupShiftTyInv r2 Refl l20 -> StrengthenCo r1 r2 Refl Refl (CRepTupleNth d0 l10 l20)
coStrengthenShift sig c g (CoRepSum cs) ins (CRepSum ds kr1 kr2) = case coArgsStrengthenShift sig c g cs ins ds of
    StrengthenCoArgs (Is rs1) (Is rs2) Refl Refl ds0 ->
        StrengthenCo
            (Is (TRepSum rs1))
            (Is (TRepSum rs2))
            Refl
            Refl
            (CRepSum ds0 (krepTysStrengthenShift sig c g rs1 ins kr1) (krepTysStrengthenShift sig c g rs2 ins kr2))
coStrengthenShift sig c g (CoRepSumNth _ co) ins (CRepSumNth d l1 l2) = case coStrengthenShift sig c g co ins d of
    StrengthenCo (Is w1) (Is w2) Refl Refl d0 -> case unshiftTy c w1 Refl of
        Refl -> case w1 of
            TRepSum rs1 -> case unshiftTy c w2 Refl of
                Refl -> case w2 of
                    TRepSum rs2 -> case lookupShiftTyInv c rs1 l1 of
                        LookupShiftTyInv r1 Refl l10 -> case lookupShiftTyInv c rs2 l2 of
                            LookupShiftTyInv r2 Refl l20 -> StrengthenCo r1 r2 Refl Refl (CRepSumNth d0 l10 l20)
coStrengthenShift sig c g (CoStatePrim cs) ins (CStatePrim d ks1 ks2) = case coStrengthenShift sig c g cs ins d of
    StrengthenCo (Is s1) (Is s2) Refl Refl d0 ->
        case kindStrengthenShift sig c g s1 ins ks1 of
            StrengthenKind (Is k1) eq1 ks10 -> case expectKType c k1 eq1 of
                Refl -> case kindStrengthenShift sig c g s2 ins ks2 of
                    StrengthenKind (Is k2) eq2 ks20 -> case expectKType c k2 eq2 of
                        Refl -> StrengthenCo (Is (TStatePrim s1)) (Is (TStatePrim s2)) Refl Refl (CStatePrim d0 ks10 ks20)
coStrengthenShift sig c g (CoStatePrimDom co) ins (CStatePrimDom d) = case coStrengthenShift sig c g co ins d of
    StrengthenCo (Is w1) (Is w2) Refl Refl d0 -> case unshiftTy c w1 Refl of
        Refl -> case w1 of
            TStatePrim s1 -> case unshiftTy c w2 Refl of
                Refl -> case w2 of
                    TStatePrim s2 -> StrengthenCo (Is s1) (Is s2) Refl Refl (CStatePrimDom d0)
coStrengthenShift sig c g (CoUTuple crs cts) ins (CUTuple drs dts ku1 ku2) =
    case coArgsStrengthenShift sig c g crs ins drs of
        StrengthenCoArgs (Is rs1) (Is rs2) Refl Refl drs0 ->
            case coArgsStrengthenShift sig c g cts ins dts of
                StrengthenCoArgs (Is ts1) (Is ts2) Refl Refl dts0 ->
                    StrengthenCo
                        (Is (TUnboxedTuple rs1 ts1))
                        (Is (TUnboxedTuple rs2 ts2))
                        Refl
                        Refl
                        (CUTuple drs0 dts0 (kutupleTysStrengthenShift sig c g rs1 ts1 ins ku1) (kutupleTysStrengthenShift sig c g rs2 ts2 ins ku2))
coStrengthenShift sig c g (CoUTupleRepNth _ co) ins (CUTupleRepNth d l1 l2) = case coStrengthenShift sig c g co ins d of
    StrengthenCo (Is w1) (Is w2) Refl Refl d0 -> case unshiftTy c w1 Refl of
        Refl -> case w1 of
            TUnboxedTuple rs1 _ -> case unshiftTy c w2 Refl of
                Refl -> case w2 of
                    TUnboxedTuple rs2 _ -> case lookupShiftTyInv c rs1 l1 of
                        LookupShiftTyInv r1 Refl l10 -> case lookupShiftTyInv c rs2 l2 of
                            LookupShiftTyInv r2 Refl l20 -> StrengthenCo r1 r2 Refl Refl (CUTupleRepNth d0 l10 l20)
coStrengthenShift sig c g (CoUTupleElemNth _ co) ins (CUTupleElemNth d l1 l2) = case coStrengthenShift sig c g co ins d of
    StrengthenCo (Is w1) (Is w2) Refl Refl d0 -> case unshiftTy c w1 Refl of
        Refl -> case w1 of
            TUnboxedTuple _ ts1 -> case unshiftTy c w2 Refl of
                Refl -> case w2 of
                    TUnboxedTuple _ ts2 -> case lookupShiftTyInv c ts1 l1 of
                        LookupShiftTyInv t1 Refl l10 -> case lookupShiftTyInv c ts2 l2 of
                            LookupShiftTyInv t2 Refl l20 -> StrengthenCo t1 t2 Refl Refl (CUTupleElemNth d0 l10 l20)
coStrengthenShift sig c g (CoUSum crs cts) ins (CUSum drs dts ku1 ku2) =
    case coArgsStrengthenShift sig c g crs ins drs of
        StrengthenCoArgs (Is rs1) (Is rs2) Refl Refl drs0 ->
            case coArgsStrengthenShift sig c g cts ins dts of
                StrengthenCoArgs (Is ts1) (Is ts2) Refl Refl dts0 ->
                    StrengthenCo
                        (Is (TUnboxedSum rs1 ts1))
                        (Is (TUnboxedSum rs2 ts2))
                        Refl
                        Refl
                        (CUSum drs0 dts0 (kutupleTysStrengthenShift sig c g rs1 ts1 ins ku1) (kutupleTysStrengthenShift sig c g rs2 ts2 ins ku2))
coStrengthenShift sig c g (CoUSumRepNth _ co) ins (CUSumRepNth d l1 l2) = case coStrengthenShift sig c g co ins d of
    StrengthenCo (Is w1) (Is w2) Refl Refl d0 -> case unshiftTy c w1 Refl of
        Refl -> case w1 of
            TUnboxedSum rs1 _ -> case unshiftTy c w2 Refl of
                Refl -> case w2 of
                    TUnboxedSum rs2 _ -> case lookupShiftTyInv c rs1 l1 of
                        LookupShiftTyInv r1 Refl l10 -> case lookupShiftTyInv c rs2 l2 of
                            LookupShiftTyInv r2 Refl l20 -> StrengthenCo r1 r2 Refl Refl (CUSumRepNth d0 l10 l20)
coStrengthenShift sig c g (CoUSumElemNth _ co) ins (CUSumElemNth d l1 l2) = case coStrengthenShift sig c g co ins d of
    StrengthenCo (Is w1) (Is w2) Refl Refl d0 -> case unshiftTy c w1 Refl of
        Refl -> case w1 of
            TUnboxedSum _ ts1 -> case unshiftTy c w2 Refl of
                Refl -> case w2 of
                    TUnboxedSum _ ts2 -> case lookupShiftTyInv c ts1 l1 of
                        LookupShiftTyInv t1 Refl l10 -> case lookupShiftTyInv c ts2 l2 of
                            LookupShiftTyInv t2 Refl l20 -> StrengthenCo t1 t2 Refl Refl (CUSumElemNth d0 l10 l20)
coStrengthenShift sig c g (CoSizeUp co) ins (CSizeUp d ki1 ki2) = case coStrengthenShift sig c g co ins d of
    StrengthenCo (Is i1) (Is i2) Refl Refl d0 ->
        case kindStrengthenShift sig c g i1 ins ki1 of
            StrengthenKind (Is k1) eq1 ki10 -> case shiftKindInj c (kVal TSize) k1 eq1 of
                Refl -> case kindStrengthenShift sig c g i2 ins ki2 of
                    StrengthenKind (Is k2) eq2 ki20 -> case shiftKindInj c (kVal TSize) k2 eq2 of
                        Refl -> StrengthenCo (Is (TSizeUp i1)) (Is (TSizeUp i2)) Refl Refl (CSizeUp d0 ki10 ki20)
coStrengthenShift sig c g (CoSizeUpDom co) ins (CSizeUpDom d) = case coStrengthenShift sig c g co ins d of
    StrengthenCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
        TSizeUp i1 -> case w2 of
            TSizeUp i2 -> StrengthenCo (Is i1) (Is i2) Refl Refl (CSizeUpDom d0)
coStrengthenShift sig c g (CoSizeMax c1 c2) ins (CSizeMax d1 d2 ki1 ki2 kj1 kj2) = case coStrengthenShift sig c g c1 ins d1 of
    StrengthenCo (Is i1) (Is i2) Refl Refl d10 -> case coStrengthenShift sig c g c2 ins d2 of
        StrengthenCo (Is j1) (Is j2) Refl Refl d20 ->
            case kindStrengthenShift sig c g i1 ins ki1 of
                StrengthenKind (Is ki1k) eqi1 ki10 -> case shiftKindInj c (kVal TSize) ki1k eqi1 of
                    Refl -> case kindStrengthenShift sig c g i2 ins ki2 of
                        StrengthenKind (Is ki2k) eqi2 ki20 -> case shiftKindInj c (kVal TSize) ki2k eqi2 of
                            Refl -> case kindStrengthenShift sig c g j1 ins kj1 of
                                StrengthenKind (Is kj1k) eqj1 kj10 -> case shiftKindInj c (kVal TSize) kj1k eqj1 of
                                    Refl -> case kindStrengthenShift sig c g j2 ins kj2 of
                                        StrengthenKind (Is kj2k) eqj2 kj20 -> case shiftKindInj c (kVal TSize) kj2k eqj2 of
                                            Refl -> StrengthenCo (Is (TSizeMax i1 j1)) (Is (TSizeMax i2 j2)) Refl Refl (CSizeMax d10 d20 ki10 ki20 kj10 kj20)
coStrengthenShift sig c g (CoSizeFin co) ins (CSizeFin d ki1 ki2) = case coStrengthenShift sig c g co ins d of
    StrengthenCo (Is i1) (Is i2) Refl Refl d0 ->
        case kindStrengthenShift sig c g i1 ins ki1 of
            StrengthenKind (Is k1) eq1 ki10 -> case shiftKindInj c (kVal TSize) k1 eq1 of
                Refl -> case kindStrengthenShift sig c g i2 ins ki2 of
                    StrengthenKind (Is k2) eq2 ki20 -> case shiftKindInj c (kVal TSize) k2 eq2 of
                        Refl -> StrengthenCo (Is (TSizeFin i1)) (Is (TSizeFin i2)) Refl Refl (CSizeFin d0 ki10 ki20)
coStrengthenShift sig c g (CoSizeFinDom co) ins (CSizeFinDom d) = case coStrengthenShift sig c g co ins d of
    StrengthenCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
        TSizeFin i1 -> case w2 of
            TSizeFin i2 -> StrengthenCo (Is i1) (Is i2) Refl Refl (CSizeFinDom d0)
coStrengthenShift sig c g (CoSizeLt s c1 c2) ins (CSizeLt d1 d2 ki1 ki2 kj1 kj2) = case coStrengthenShift sig c g c1 ins d1 of
    StrengthenCo (Is i1) (Is i2) Refl Refl d10 -> case coStrengthenShift sig c g c2 ins d2 of
        StrengthenCo (Is j1) (Is j2) Refl Refl d20 ->
            case kindStrengthenShift sig c g i1 ins ki1 of
                StrengthenKind (Is ki1k) eqi1 ki10 -> case shiftKindInj c (kVal TSize) ki1k eqi1 of
                    Refl -> case kindStrengthenShift sig c g i2 ins ki2 of
                        StrengthenKind (Is ki2k) eqi2 ki20 -> case shiftKindInj c (kVal TSize) ki2k eqi2 of
                            Refl -> case kindStrengthenShift sig c g j1 ins kj1 of
                                StrengthenKind (Is kj1k) eqj1 kj10 -> case expectKSizeSort c s kj1k eqj1 of
                                    Refl -> case kindStrengthenShift sig c g j2 ins kj2 of
                                        StrengthenKind (Is kj2k) eqj2 kj20 -> case expectKSizeSort c s kj2k eqj2 of
                                            Refl -> StrengthenCo (Is (TSizeLt s i1 j1)) (Is (TSizeLt s i2 j2)) Refl Refl (CSizeLt d10 d20 ki10 ki20 kj10 kj20)
coStrengthenShift sig c g (CoSizeLe s c1 c2) ins (CSizeLe d1 d2 ki1 ki2 kj1 kj2) = case coStrengthenShift sig c g c1 ins d1 of
    StrengthenCo (Is i1) (Is i2) Refl Refl d10 -> case coStrengthenShift sig c g c2 ins d2 of
        StrengthenCo (Is j1) (Is j2) Refl Refl d20 ->
            case kindStrengthenShift sig c g i1 ins ki1 of
                StrengthenKind (Is ki1k) eqi1 ki10 -> case expectKSizeSort c s ki1k eqi1 of
                    Refl -> case kindStrengthenShift sig c g i2 ins ki2 of
                        StrengthenKind (Is ki2k) eqi2 ki20 -> case expectKSizeSort c s ki2k eqi2 of
                            Refl -> case kindStrengthenShift sig c g j1 ins kj1 of
                                StrengthenKind (Is kj1k) eqj1 kj10 -> case expectKSizeSort c s kj1k eqj1 of
                                    Refl -> case kindStrengthenShift sig c g j2 ins kj2 of
                                        StrengthenKind (Is kj2k) eqj2 kj20 -> case expectKSizeSort c s kj2k eqj2 of
                                            Refl -> StrengthenCo (Is (TSizeLe s i1 j1)) (Is (TSizeLe s i2 j2)) Refl Refl (CSizeLe d10 d20 ki10 ki20 kj10 kj20)
coStrengthenShift sig c g (CoSizeOrdL co) ins (CSizeOrdLtL d) = case coStrengthenShift sig c g co ins d of
    StrengthenCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
        TSizeLt _ i1 _ -> case w2 of
            TSizeLt _ i2 _ -> StrengthenCo (Is i1) (Is i2) Refl Refl (CSizeOrdLtL d0)
coStrengthenShift sig c g (CoSizeOrdL co) ins (CSizeOrdLeL d) = case coStrengthenShift sig c g co ins d of
    StrengthenCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
        TSizeLe _ i1 _ -> case w2 of
            TSizeLe _ i2 _ -> StrengthenCo (Is i1) (Is i2) Refl Refl (CSizeOrdLeL d0)
coStrengthenShift sig c g (CoSizeOrdR co) ins (CSizeOrdLtR d) = case coStrengthenShift sig c g co ins d of
    StrengthenCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
        TSizeLt _ _ j1 -> case w2 of
            TSizeLt _ _ j2 -> StrengthenCo (Is j1) (Is j2) Refl Refl (CSizeOrdLtR d0)
coStrengthenShift sig c g (CoSizeOrdR co) ins (CSizeOrdLeR d) = case coStrengthenShift sig c g co ins d of
    StrengthenCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
        TSizeLe _ _ j1 -> case w2 of
            TSizeLe _ _ j2 -> StrengthenCo (Is j1) (Is j2) Refl Refl (CSizeOrdLeR d0)
coStrengthenShift sig c g (CoSizeSub c1 c2) ins (CSizeSub d1 d2 ka1 ka2 kb1 kb2) = case coStrengthenShift sig c g c1 ins d1 of
    StrengthenCo (Is a1) (Is a2) Refl Refl d10 -> case coStrengthenShift sig c g c2 ins d2 of
        StrengthenCo (Is b1) (Is b2) Refl Refl d20 ->
            case kindStrengthenShift sig c g a1 ins ka1 of
                StrengthenKind (Is ka1k) eqa1 ka10 -> case expectKType c ka1k eqa1 of
                    Refl -> case kindStrengthenShift sig c g a2 ins ka2 of
                        StrengthenKind (Is ka2k) eqa2 ka20 -> case expectKType c ka2k eqa2 of
                            Refl -> case kindStrengthenShift sig c g b1 ins kb1 of
                                StrengthenKind (Is kb1k) eqb1 kb10 -> case expectKType c kb1k eqb1 of
                                    Refl -> case kindStrengthenShift sig c g b2 ins kb2 of
                                        StrengthenKind (Is kb2k) eqb2 kb20 -> case expectKType c kb2k eqb2 of
                                            Refl -> StrengthenCo (Is (TSizeSub a1 b1)) (Is (TSizeSub a2 b2)) Refl Refl (CSizeSub d10 d20 ka10 ka20 kb10 kb20)
coStrengthenShift sig c g (CoSizeSubL co) ins (CSizeSubL d) = case coStrengthenShift sig c g co ins d of
    StrengthenCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
        TSizeSub a1 _ -> case w2 of
            TSizeSub a2 _ -> StrengthenCo (Is a1) (Is a2) Refl Refl (CSizeSubL d0)
coStrengthenShift sig c g (CoSizeSubR co) ins (CSizeSubR d) = case coStrengthenShift sig c g co ins d of
    StrengthenCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
        TSizeSub _ b1 -> case w2 of
            TSizeSub _ b2 -> StrengthenCo (Is b1) (Is b2) Refl Refl (CSizeSubR d0)
coStrengthenShift sig c g (CoDelayed s c1 c2) ins (CDelayed d1 d2 kmf1 kmf2 ki1 ki2 kf1 kf2) = case coStrengthenShift sig c g c1 ins d1 of
    StrengthenCo (Is i1) (Is i2) Refl Refl d10 -> case coStrengthenShift sig c g c2 ins d2 of
        StrengthenCo (Is f1) (Is f2) Refl Refl d20 ->
            case kindStrengthenShift sig c g i1 ins ki1 of
                StrengthenKind (Is ki1k) eqi1 ki10 -> case expectKSizeSort c s ki1k eqi1 of
                    Refl -> case kindStrengthenShift sig c g i2 ins ki2 of
                        StrengthenKind (Is ki2k) eqi2 ki20 -> case expectKSizeSort c s ki2k eqi2 of
                            Refl -> case kindStrengthenShift sig c g f1 ins kf1 of
                                StrengthenKind (Is kf1k) Refl kf10 -> case kf1k of
                                    KFun mf1 kdom1 kres1 -> case shiftKindInj c (kVal TSize) kdom1 Refl of
                                        Refl -> case expectKType (Succ c) kres1 Refl of
                                            Refl -> case kindStrengthenShift sig c g mf1 ins kmf1 of
                                                StrengthenKind (Is kmf1k) eqmf1 kmf10 -> case expectKMatch c kmf1k eqmf1 of
                                                    Refl -> case kindStrengthenShift sig c g f2 ins kf2 of
                                                        StrengthenKind (Is kf2k) Refl kf20 -> case kf2k of
                                                            KFun mf2 kdom2 kres2 -> case shiftKindInj c (kVal TSize) kdom2 Refl of
                                                                Refl -> case expectKType (Succ c) kres2 Refl of
                                                                    Refl -> case kindStrengthenShift sig c g mf2 ins kmf2 of
                                                                        StrengthenKind (Is kmf2k) eqmf2 kmf20 -> case expectKMatch c kmf2k eqmf2 of
                                                                            Refl -> StrengthenCo (Is (TDelayed s mf1 i1 f1)) (Is (TDelayed s mf2 i2 f2)) Refl Refl (CDelayed d10 d20 kmf10 kmf20 ki10 ki20 kf10 kf20)
coStrengthenShift sig c g (CoDelayedSize rco) ins (CDelayedSize d) = case rcoStrengthenShift sig c g rco ins d of
    StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
        TDelayed _ _ i1 _ -> case w2 of
            TDelayed _ _ i2 _ -> StrengthenCo (Is i1) (Is i2) Refl Refl (CDelayedSize d0)
coStrengthenShift sig c g (CoDelayedFn rco) ins (CDelayedFn d) = case rcoStrengthenShift sig c g rco ins d of
    StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
        TDelayed _ _ _ f1 -> case w2 of
            TDelayed _ _ _ f2 -> StrengthenCo (Is f1) (Is f2) Refl Refl (CDelayedFn d0)
coStrengthenShift sig c g (CoSizeArr c1 c2) ins (CSizeArr d1 d2 kp1 kp2 kb1 kb2) = case coStrengthenShift sig c g c1 ins d1 of
    StrengthenCo (Is p1) (Is p2) Refl Refl d10 -> case coStrengthenShift sig c g c2 ins d2 of
        StrengthenCo (Is b1) (Is b2) Refl Refl d20 ->
            case kindStrengthenShift sig c g p1 ins kp1 of
                StrengthenKind (Is kp1k) eqp1 kp10 -> case expectKZeroBit c kp1k eqp1 of
                    Refl -> case kindStrengthenShift sig c g p2 ins kp2 of
                        StrengthenKind (Is kp2k) eqp2 kp20 -> case expectKZeroBit c kp2k eqp2 of
                            Refl -> case kindStrengthenShift sig c g b1 ins kb1 of
                                StrengthenKind (Is kb1k) eqb1 kb10 -> case expectKType c kb1k eqb1 of
                                    Refl -> case kindStrengthenShift sig c g b2 ins kb2 of
                                        StrengthenKind (Is kb2k) eqb2 kb20 -> case expectKType c kb2k eqb2 of
                                            Refl -> StrengthenCo (Is (TSizeArr p1 b1)) (Is (TSizeArr p2 b2)) Refl Refl (CSizeArr d10 d20 kp10 kp20 kb10 kb20)
coStrengthenShift sig c g (CoSizeArrDom rco) ins (CSizeArrDom d) = case rcoStrengthenShift sig c g rco ins d of
    StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
        TSizeArr p1 _ -> case w2 of
            TSizeArr p2 _ -> StrengthenCo (Is p1) (Is p2) Refl Refl (CSizeArrDom d0)
coStrengthenShift sig c g (CoSizeArrCod co) ins (CSizeArrCod d) = case coStrengthenShift sig c g co ins d of
    StrengthenCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
        TSizeArr _ b1 -> case w2 of
            TSizeArr _ b2 -> StrengthenCo (Is b1) (Is b2) Refl Refl (CSizeArrCod d0)

-- | Strengthen 'KCoHas' past 'Insert'.
kcoStrengthenShift ::
    forall en g' k1' k2'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (kco :: KCo) ->
    Insert c en g g' ->
    KCoHas sig g' (shiftKCo c kco) k1' k2' ->
    StrengthenKCo sig c g kco k1' k2'
kcoStrengthenShift sig c g (KCoRefl k) ins (KCRefl w) = StrengthenKCo (Is k) (Is k) Refl Refl (KCRefl (wfKindStrengthenShift sig c g k ins w))
kcoStrengthenShift sig c g (KCoSym kc) ins (KCSym d) =
    case kcoStrengthenShift sig c g kc ins d of
        StrengthenKCo (Is k1) (Is k2) Refl Refl d0 -> StrengthenKCo (Is k2) (Is k1) Refl Refl (KCSym d0)
kcoStrengthenShift sig c g (KCoTrans kc1 kc2) ins (KCTrans d1 d2) =
    case kcoStrengthenShift sig c g kc1 ins d1 of
        StrengthenKCo (Is k1) (Is k2) Refl Refl d10 ->
            case kcoStrengthenShift sig c g kc2 ins d2 of
                StrengthenKCo (Is k2') (Is k3) eq2 Refl d20 -> case shiftKindInj c k2 k2' eq2 of
                    Refl -> StrengthenKCo (Is k1) (Is k3) Refl Refl (KCTrans d10 d20)
kcoStrengthenShift sig c g (KCoTy co) ins (KCTy (WfKTy kr1 ka1) (WfKTy kr2 ka2) d) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is a1) (Is a2) Refl Refl d0 ->
            case kindStrengthenShift sig c g a1 ins ka1 of
                StrengthenKind (Is (KTy KClassSort h1)) Refl ka10 -> case unshiftTy c h1 Refl of
                    Refl -> case h1 of
                        TTypeHead s1 r1 -> case kindStrengthenShift sig c g r1 ins kr1 of
                            StrengthenKind (Is kr1k) eqr1 kr10 -> case expectKRep c kr1k eqr1 of
                                Refl -> case kindStrengthenShift sig c g a2 ins ka2 of
                                    StrengthenKind (Is (KTy KClassSort h2)) Refl ka20 -> case unshiftTy c h2 Refl of
                                        Refl -> case h2 of
                                            TTypeHead s2 r2 -> case kindStrengthenShift sig c g r2 ins kr2 of
                                                StrengthenKind (Is kr2k) eqr2 kr20 -> case expectKRep c kr2k eqr2 of
                                                    Refl ->
                                                        StrengthenKCo
                                                            (Is (KTy (KClassVal (TTypeHead s1 r1)) a1))
                                                            (Is (KTy (KClassVal (TTypeHead s2 r2)) a2))
                                                            Refl
                                                            Refl
                                                            (KCTy (WfKTy kr10 ka10) (WfKTy kr20 ka20) d0)
                                    StrengthenKind (Is (KTy (KClassVal _) _)) eq _ -> case eq of {}
                                    StrengthenKind (Is (KFun _ _ _)) eq _ -> case eq of {}
                                    StrengthenKind (Is (KCoFun _ _ _)) eq _ -> case eq of {}
                StrengthenKind (Is (KTy (KClassVal _) _)) eq _ -> case eq of {}
                StrengthenKind (Is (KFun _ _ _)) eq _ -> case eq of {}
                StrengthenKind (Is (KCoFun _ _ _)) eq _ -> case eq of {}
kcoStrengthenShift sig c g (KCoTy co) ins (KCTySort wk1 wk2 d) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is h1) (Is h2) Refl Refl d0 ->
            StrengthenKCo
                (Is (KTy KClassSort h1))
                (Is (KTy KClassSort h2))
                Refl
                Refl
                (KCTySort (wfKindStrengthenShift sig c g (KTy KClassSort h1) ins wk1) (wfKindStrengthenShift sig c g (KTy KClassSort h2) ins wk2) d0)
kcoStrengthenShift sig c g (KCoFunK cm kc1 kc2) ins (KCFun skt dm km1 km2 d1 wk1 wk2 wkb1 wkb2 trk1 trk2 d2) =
    case coStrengthenShift sig c g cm ins dm of
        StrengthenCo (Is m1) (Is m2) Refl Refl dm0 ->
            case kindStrengthenShift sig c g m1 ins km1 of
                StrengthenKind (Is km1k) eqm1 km10 -> case expectKMatch c km1k eqm1 of
                    Refl -> case kindStrengthenShift sig c g m2 ins km2 of
                        StrengthenKind (Is km2k) eqm2 km20 -> case expectKMatch c km2k eqm2 of
                            Refl -> case kcoStrengthenShift sig c g kc1 ins d1 of
                                StrengthenKCo (Is k1a) (Is k2a) Refl Refl d10 ->
                                    case kcoStrengthenShift sig (Succ c) (EType k1a : g) kc2 (InsS ins) d2 of
                                        StrengthenKCo (Is k1b) (Is k2b) Refl Refl d20 ->
                                            case shiftKFunRight c k1a kc1 k2b of
                                                Refl ->
                                                    StrengthenKCo
                                                        (Is (KFun m1 k1a k1b))
                                                        (Is (KFun m2 k2a (adjustFunBody k1a kc1 k2b)))
                                                        Refl
                                                        Refl
                                                        ( KCFun
                                                            (sameKindTagUnshift c k1a k2a skt)
                                                            dm0
                                                            km10
                                                            km20
                                                            d10
                                                            (wfKindStrengthenShift sig c g k1a ins wk1)
                                                            (wfKindStrengthenShift sig c g k2a ins wk2)
                                                            (wfKindStrengthenShift sig (Succ c) (EType k1a : g) k1b (InsS ins) wkb1)
                                                            (wfKindStrengthenShift sig (Succ c) (EType k1a : g) k2b (InsS ins) wkb2)
                                                            (typeRetKindUnshift (Succ c) k1b trk1)
                                                            (typeRetKindUnshift (Succ c) k2b trk2)
                                                            d20
                                                        )
kcoStrengthenShift sig c g (KCoCoFun e1 e2 kc) ins (KCCoFun kt1 ks1 kt2 ks2 wkb1 wkb2 trk1 trk2 d1 d2 dk ad) =
    case coStrengthenShift sig c g e1 ins d1 of
        StrengthenCo (Is t1) (Is t2) Refl Refl d10 ->
            case coStrengthenShift sig c g e2 ins d2 of
                StrengthenCo (Is s1) (Is s2) Refl Refl d20 ->
                    case kindStrengthenShift sig c g t1 ins kt1 of
                        StrengthenKind _ Refl kt10 ->
                            case kindStrengthenShift sig c g s1 ins ks1 of
                                StrengthenKind _ Refl ks10 ->
                                    case kindStrengthenShift sig c g t2 ins kt2 of
                                        StrengthenKind _ Refl kt20 ->
                                            case kindStrengthenShift sig c g s2 ins ks2 of
                                                StrengthenKind _ Refl ks20 ->
                                                    case kcoStrengthenShift sig (Succ c) (ECoer t1 s1 : g) kc (InsS ins) dk of
                                                        StrengthenKCo (Is kb1) (Is kb2) Refl Refl dk0 ->
                                                            case shiftKCoFunRight c e1 e2 kb2 of
                                                                Refl ->
                                                                    StrengthenKCo
                                                                        (Is (KCoFun t1 s1 kb1))
                                                                        (Is (KCoFun t2 s2 (instKindCo (shiftKind (Succ Zero) kb2) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))))))
                                                                        Refl
                                                                        Refl
                                                                        ( KCCoFun
                                                                            kt10
                                                                            ks10
                                                                            kt20
                                                                            ks20
                                                                            (wfKindStrengthenShift sig (Succ c) (ECoer t1 s1 : g) kb1 (InsS ins) wkb1)
                                                                            (wfKindStrengthenShift sig (Succ c) (ECoer t1 s1 : g) kb2 (InsS ins) wkb2)
                                                                            (typeRetKindUnshift (Succ c) kb1 trk1)
                                                                            (typeRetKindUnshift (Succ c) kb2 trk2)
                                                                            d10
                                                                            d20
                                                                            dk0
                                                                            (devoidKUnshift (Succ c) (True : []) kc ad)
                                                                        )
kcoStrengthenShift sig c g (KCoAllDom rco) ins (KCAllDom r) =
    case rcoStrengthenShift sig c g rco ins r of
        StrengthenRCo (Is w1) (Is w2) Refl Refl r0 -> case w1 of
            TAll _ _ k1 _ -> case w2 of
                TAll _ _ k2 _ -> StrengthenKCo (Is k1) (Is k2) Refl Refl (KCAllDom r0)
kcoStrengthenShift sig c g (KCoKind co) ins (KCKind ht1 ht2 wk1 wk2 d) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is t1) (Is t2) Refl Refl d0 ->
            case kindStrengthenShift sig c g t1 ins ht1 of
                StrengthenKind (Is k1) Refl ht10 ->
                    case kindStrengthenShift sig c g t2 ins ht2 of
                        StrengthenKind (Is k2) Refl ht20 ->
                            StrengthenKCo
                                (Is k1)
                                (Is k2)
                                Refl
                                Refl
                                (KCKind ht10 ht20 (wfKindStrengthenShift sig c g k1 ins wk1) (wfKindStrengthenShift sig c g k2 ins wk2) d0)

-- | Strengthen 'CoArgs' past 'Insert'.
coArgsStrengthenShift ::
    forall en g' ts1' ts2'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (kos :: List Co) ->
    Insert c en g g' ->
    CoArgs sig g' (shiftCos c kos) ts1' ts2' ->
    StrengthenCoArgs sig c g kos ts1' ts2'
coArgsStrengthenShift _ _ _ [] _ CoArgsNil = StrengthenCoArgs (Is []) (Is []) Refl Refl CoArgsNil
coArgsStrengthenShift sig c g (co : kos) ins (CoArgsCons k ks) =
    case coStrengthenShift sig c g co ins k of
        StrengthenCo (Is t1) (Is t2) Refl Refl k0 ->
            case coArgsStrengthenShift sig c g kos ins ks of
                StrengthenCoArgs (Is ts1) (Is ts2) Refl Refl ks0 ->
                    StrengthenCoArgs (Is (t1 : ts1)) (Is (t2 : ts2)) Refl Refl (CoArgsCons k0 ks0)

-- | Lemma C.11 part 2 (representational coercions, shifted form): strengthen 'RCoHas' past 'Insert'.
rcoStrengthenShift ::
    forall en g' t1' t2'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (rco :: RCo) ->
    Insert c en g g' ->
    RCoHas sig g' (shiftRCo c rco) t1' t2' ->
    StrengthenRCo sig c g rco t1' t2'
rcoStrengthenShift sig c g (RCoPackPush u1 u2 pkg@(EPack (TExists f k1 b1) w e) co) ins (RCPackKind v dp kt dc) =
    case rcoStrengthenShift sig c g co ins dc of
        StrengthenRCo (Is src0) (Is target) eqSrc Refl dc0 -> case target of
            TExists h k2 b2 ->
                case shiftTyInj c (TExists f k1 b1) src0 eqSrc of
                    Refl -> case tyStrengthenShift sig c g pkg ins dp of
                        StrengthenTy (Is pty) eqp dp0 -> case shiftTyInj c (TExists f k1 b1) pty eqp of
                            Refl -> case kindStrengthenShift sig c g (TExists h k2 b2) ins kt of
                                StrengthenKind (Is kkt) eqkt kt0 -> case expectKType c kkt eqkt of
                                    Refl ->
                                        case shiftTyInj c u1 (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) Refl of
                                            Refl -> case shiftTyInj c u2 (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) Refl of
                                                Refl ->
                                                    StrengthenRCo
                                                        (Is (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability))
                                                        (Is (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability))
                                                        Refl
                                                        Refl
                                                        (RCPackKind (valueStrengthenShift sig c g e ins v) dp0 kt0 dc0)
rcoStrengthenShift sig c g (RCoPackPush u1 u2 (EPack (TExists f k1 b1) w e) co) ins (RCPackField v skt dp kt dc) =
    case rcoStrengthenShift sig c g co ins dc of
        StrengthenRCo (Is src0) (Is target) eqSrc Refl dc0 -> case target of
            TExists h k2 b2 ->
                case shiftTyInj c (TExists f k1 b1) src0 eqSrc of
                    Refl -> case tyStrengthenShift sig c g (EPack (TExists f k1 b1) w e) ins dp of
                        StrengthenTy (Is pty) eqp dp0 -> case shiftTyInj c (TExists f k1 b1) pty eqp of
                            Refl -> case kindStrengthenShift sig c g (TExists h k2 b2) ins kt of
                                StrengthenKind (Is kkt) eqkt kt0 -> case expectKType c kkt eqkt of
                                    Refl -> case shiftWitnessInst c w b1 of
                                        Refl ->
                                            case shiftPackInst
                                                c
                                                k2
                                                w
                                                (RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) (EPack (TExists f k1 b1) w e) co)
                                                b2 of
                                                Refl -> case shiftTyInj c u1 (instTy b1 w) Refl of
                                                    Refl ->
                                                        case shiftTyInj
                                                            c
                                                            u2
                                                            (instTy b2 (adjustPackWitness k2 w (RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) (EPack (TExists f k1 b1) w e) co)))
                                                            Refl of
                                                            Refl ->
                                                                StrengthenRCo
                                                                    (Is (instTy b1 w))
                                                                    (Is (instTy b2 (adjustPackWitness k2 w (RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) (EPack (TExists f k1 b1) w e) co))))
                                                                    Refl
                                                                    Refl
                                                                    (RCPackField (valueStrengthenShift sig c g e ins v) (sameKindTagUnshift c k1 k2 skt) dp0 kt0 dc0)
rcoStrengthenShift sig c g (RCoReplay u1 u2 orig cur) ins (RCReplay trk obs dp dq kw tr) =
    case tyStrengthenShift sig c g orig ins dp of
        StrengthenTy (Is schema) Refl dp0 -> case schema of
            TExists f k b ->
                case tyStrengthenShift sig c g cur ins dq of
                    StrengthenTy (Is schema2) eqs dq0 -> case shiftTyInj c (TExists f k b) schema2 eqs of
                        Refl -> case witnessStrengthenShift sig c g cur (TExists f k b) ins obs of
                            WitnessStr (Is w) Refl obs0 ->
                                case kindStrengthenShift sig c g w ins kw of
                                    StrengthenKind (Is kwk) eqk kw0 -> case shiftKindInj c k kwk eqk of
                                        Refl -> case shiftWitnessInst c w b of
                                            Refl -> case shiftWitnessInst c (THidden orig) b of
                                                Refl -> case shiftTyInj c u1 (instTy b w) Refl of
                                                    Refl -> case shiftTyInj c u2 (instTy b (THidden orig)) Refl of
                                                        Refl ->
                                                            StrengthenRCo
                                                                (Is (instTy b w))
                                                                (Is (instTy b (THidden orig)))
                                                                Refl
                                                                Refl
                                                                (RCReplay (typeRetKindUnshift c k trk) obs0 dp0 dq0 kw0 (stepsToStrengthenShiftEq sig c g orig cur ins tr))
rcoStrengthenShift sig c g (RCoRefl t) ins (RCRefl h) = case kindStrengthenShift sig c g t ins h of
    StrengthenKind _ _ h0 -> StrengthenRCo (Is t) (Is t) Refl Refl (RCRefl h0)
rcoStrengthenShift sig c g (RCoSym r) ins (RCSym d) = case rcoStrengthenShift sig c g r ins d of
    StrengthenRCo t1 t2 Refl Refl d0 -> StrengthenRCo t2 t1 Refl Refl (RCSym d0)
rcoStrengthenShift sig c g (RCoTrans r1 r2) ins (RCTrans d1 d2) =
    case rcoStrengthenShift sig c g r1 ins d1 of
        StrengthenRCo t1 (Is t2) Refl Refl d10 -> case rcoStrengthenShift sig c g r2 ins d2 of
            StrengthenRCo (Is t2') t3 eq2 Refl d20 -> case shiftTyInj c t2 t2' eq2 of
                Refl -> StrengthenRCo t1 t3 Refl Refl (RCTrans d10 d20)
rcoStrengthenShift sig c g (RCoSub co) ins (RCSub d) = case coStrengthenShift sig c g co ins d of
    StrengthenCo t1 t2 Refl Refl d0 -> StrengthenRCo t1 t2 Refl Refl (RCSub d0)
rcoStrengthenShift sig c g (RCoRCoArrR rco) ins (RCCoArrRR r) =
    case rcoStrengthenShift sig c g rco ins r of
        StrengthenRCo (Is w1) (Is w2) Refl Refl r0 -> case w1 of
            TCoArrR _ t2 _ -> case w2 of
                TCoArrR _ u2 _ -> StrengthenRCo (Is t2) (Is u2) Refl Refl (RCCoArrRR r0)
rcoStrengthenShift sig c g (RCoRCoArrL rco) ins (RCCoArrLR r) =
    case rcoStrengthenShift sig c g rco ins r of
        StrengthenRCo (Is w1) (Is w2) Refl Refl r0 -> case w1 of
            TCoArrR t1 _ _ -> case w2 of
                TCoArrR u1 _ _ -> StrengthenRCo (Is t1) (Is u1) Refl Refl (RCCoArrLR r0)
rcoStrengthenShift _ c g (RCoVar x) ins (RCVar l) = case lookupStrengthen c g x ins l of
    LookupStr (Is (ECoerR t1 t2)) Refl l0 -> StrengthenRCo (Is t1) (Is t2) Refl Refl (RCVar l0)
    LookupStr (Is (EType _)) eq _ -> case eq of {}
    LookupStr (Is (ETerm _)) eq _ -> case eq of {}
    LookupStr (Is (ERet _)) eq _ -> case eq of {}
    LookupStr (Is (ECoer _ _)) eq _ -> case eq of {}
    LookupStr (Is (ETypeR _)) eq _ -> case eq of {}
    LookupStr (Is (ESizeOrd _)) eq _ -> case eq of {}
    LookupStr (Is (ESizeSub _ _)) eq _ -> case eq of {}
rcoStrengthenShift sig c g (RCoNew d ts) ins (RCNew ld ka) = case lookupVal sig ld of
    Is (MkNewDecl ks rep) -> case shiftRevTys c ts of
        Refl -> case shiftParamsU c (revTys ts) rep of
            Refl -> case shiftApplyTyArgs c (TCon d) ts of
                Refl -> StrengthenRCo (Is (tConApp d ts)) (Is (substParams (revTys ts) rep)) Refl Refl (RCNew ld (kargsStrengthenShift sig c g ts ks [] ins ka))
rcoStrengthenShift sig c g (RCoArr tm m cpi r1 r2) ins (RCArr km dpi kpi1 kpi2 d1 ra1 ra2 d2 rb1 rb2) =
    case kindStrengthenShift sig c g m ins km of
        StrengthenKind (Is kmk) eqm km0 -> case expectKMatch c kmk eqm of
            Refl -> case coStrengthenShift sig c g cpi ins dpi of
                StrengthenCo (Is mp1) (Is mp2) Refl Refl dpi0 ->
                    case kindStrengthenShift sig c g mp1 ins kpi1 of
                        StrengthenKind (Is kmp1k) eqmp1 kpi10 -> case expectKMult c kmp1k eqmp1 of
                            Refl -> case kindStrengthenShift sig c g mp2 ins kpi2 of
                                StrengthenKind (Is kmp2k) eqmp2 kpi20 -> case expectKMult c kmp2k eqmp2 of
                                    Refl -> case rcoStrengthenShift sig c g r1 ins d1 of
                                        StrengthenRCo (Is a1) (Is a2) Refl Refl d10 ->
                                            case runtimeStrengthenShift sig c g a1 ins ra1 of
                                                StrengthenRuntime (Is s1) (Is rep1) Refl ra10 ->
                                                    case runtimeStrengthenShift sig c g a2 ins ra2 of
                                                        StrengthenRuntime (Is s1') (Is rep1') eq1 ra20 ->
                                                            case shiftTyInj c (TTypeHead s1 rep1) (TTypeHead s1' rep1') eq1 of
                                                                Refl -> case rcoStrengthenShift sig c g r2 ins d2 of
                                                                    StrengthenRCo (Is b1) (Is b2) Refl Refl d20 ->
                                                                        case runtimeStrengthenShift sig c g b1 ins rb1 of
                                                                            StrengthenRuntime (Is s2) (Is rep2) Refl rb10 ->
                                                                                case runtimeStrengthenShift sig c g b2 ins rb2 of
                                                                                    StrengthenRuntime (Is s2') (Is rep2') eq2 rb20 ->
                                                                                        case shiftTyInj c (TTypeHead s2 rep2) (TTypeHead s2' rep2') eq2 of
                                                                                            Refl ->
                                                                                                StrengthenRCo
                                                                                                    (Is (TArr tm m mp1 (TTypeHead s1 rep1) (TTypeHead s2 rep2) a1 b1))
                                                                                                    (Is (TArr tm m mp2 (TTypeHead s1 rep1) (TTypeHead s2 rep2) a2 b2))
                                                                                                    Refl
                                                                                                    Refl
                                                                                                    (RCArr km0 dpi0 kpi10 kpi20 d10 ra10 ra20 d20 rb10 rb20)
rcoStrengthenShift sig c g (RCoAll tm m k r) ins (RCAll km wk kb1 kb2 d) =
    case kindStrengthenShift sig c g m ins km of
        StrengthenKind (Is kmk) eqm km0 -> case expectKMatch c kmk eqm of
            Refl -> case rcoStrengthenShift sig (Succ c) (EType k : g) r (InsS ins) d of
                StrengthenRCo (Is b1) (Is b2) Refl Refl d0 ->
                    case kindStrengthenShift sig (Succ c) (EType k : g) b1 (InsS ins) kb1 of
                        StrengthenKind (Is kb1k) eqb1 kb10 -> case expectKType (Succ c) kb1k eqb1 of
                            Refl -> case kindStrengthenShift sig (Succ c) (EType k : g) b2 (InsS ins) kb2 of
                                StrengthenKind (Is kb2k) eqb2 kb20 -> case expectKType (Succ c) kb2k eqb2 of
                                    Refl -> StrengthenRCo (Is (TAll tm m k b1)) (Is (TAll tm m k b2)) Refl Refl (RCAll km0 (wfKindStrengthenShift sig c g k ins wk) kb10 kb20 d0)
rcoStrengthenShift sig c g (RCoAllD tm cm kco rb) ins (RCAllD skt dm km1 km2 dk wk1 wk2 kb1 kb2 db) =
    case coStrengthenShift sig c g cm ins dm of
        StrengthenCo (Is mf1) (Is mf2) Refl Refl dm0 ->
            case kindStrengthenShift sig c g mf1 ins km1 of
                StrengthenKind (Is km1k) eqm1 km10 -> case expectKMatch c km1k eqm1 of
                    Refl -> case kindStrengthenShift sig c g mf2 ins km2 of
                        StrengthenKind (Is km2k) eqm2 km20 -> case expectKMatch c km2k eqm2 of
                            Refl -> case kcoStrengthenShift sig c g kco ins dk of
                                StrengthenKCo (Is k1) (Is k2) Refl Refl dk0 ->
                                    case rcoStrengthenShift sig (Succ c) (EType k1 : g) rb (InsS ins) db of
                                        StrengthenRCo (Is b1) (Is b2) Refl Refl db0 ->
                                            case kindStrengthenShift sig (Succ c) (EType k1 : g) b1 (InsS ins) kb1 of
                                                StrengthenKind (Is kb1k) eqb1 kb10 -> case expectKType (Succ c) kb1k eqb1 of
                                                    Refl -> case kindStrengthenShift sig (Succ c) (EType k1 : g) b2 (InsS ins) kb2 of
                                                        StrengthenKind (Is kb2k) eqb2 kb20 -> case expectKType (Succ c) kb2k eqb2 of
                                                            Refl -> case shiftAllDRight c k1 kco b2 of
                                                                Refl ->
                                                                    StrengthenRCo
                                                                        (Is (TAll tm mf1 k1 b1))
                                                                        (Is (TAll tm mf2 k2 (adjustAllBody k1 kco b2)))
                                                                        Refl
                                                                        Refl
                                                                        ( RCAllD
                                                                            (sameKindTagUnshift c k1 k2 skt)
                                                                            dm0
                                                                            km10
                                                                            km20
                                                                            dk0
                                                                            (wfKindStrengthenShift sig c g k1 ins wk1)
                                                                            (wfKindStrengthenShift sig c g k2 ins wk2)
                                                                            kb10
                                                                            kb20
                                                                            db0
                                                                        )
rcoStrengthenShift sig c g (RCoExists flag scoped) ins (RCExists d h1 h2) =
    case rcoStrengthenShift sig c g scoped ins d of
        StrengthenRCo (Is u1) (Is u2) Refl Refl d0 -> case u1 of
            TAll tm1 m1 k1 b1 -> case m1 of
                TTm e1 -> case e1 of
                    EMatch Unmatchable -> case u2 of
                        TAll tm2 m2 k2 b2 -> case m2 of
                            TTm e2 -> case e2 of
                                EMatch Unmatchable ->
                                    case kindStrengthenShift sig c g (TAll ModeP (TTm (EMatch Unmatchable)) k1 b1) ins h1 of
                                        StrengthenKind (Is kk1) eq1 h10 -> case expectKType c kk1 eq1 of
                                            Refl -> case kindStrengthenShift sig c g (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) ins h2 of
                                                StrengthenKind (Is kk2) eq2 h20 -> case expectKType c kk2 eq2 of
                                                    Refl -> StrengthenRCo (Is (TExists flag k1 b1)) (Is (TExists flag k2 b2)) Refl Refl (RCExists d0 h10 h20)
rcoStrengthenShift sig c g (RCoPi tm vl vr mp a r) ins (RCPi origin kmp ka k1 k2 d) =
    case kindStrengthenShift sig c g mp ins kmp of
        StrengthenKind (Is kmpk) eqmp kmp0 -> case expectKMult c kmpk eqmp of
            Refl -> case kindStrengthenShift sig c g a ins ka of
                StrengthenKind (Is kak) eqa ka0 -> case expectKType c kak eqa of
                    Refl -> case rcoStrengthenShift sig (Succ c) (ERet a : g) r (InsS ins) d of
                        StrengthenRCo (Is b1) (Is b2) Refl Refl d0 ->
                            case kindStrengthenShift sig (Succ c) (ERet a : g) b1 (InsS ins) k1 of
                                StrengthenKind (Is kk1) eq1 k10 -> case expectKType (Succ c) kk1 eq1 of
                                    Refl -> case kindStrengthenShift sig (Succ c) (ERet a : g) b2 (InsS ins) k2 of
                                        StrengthenKind (Is kk2) eq2 k20 -> case expectKType (Succ c) kk2 eq2 of
                                            Refl -> case shiftRetFun c tm vl mp a b1 of
                                                Refl -> case shiftRetFun c tm vr mp a b2 of
                                                    Refl -> StrengthenRCo (Is (mkRetFun tm vl mp a b1)) (Is (mkRetFun tm vr mp a b2)) Refl Refl (RCPi origin kmp0 ka0 k10 k20 d0)
rcoStrengthenShift sig c g (RCoPiD tm vl vr cpi c1 c2) ins (RCPiD origin dpi kmp1 kmp2 d1 ka1 ka2 k1 k2 d2) =
    case coStrengthenShift sig c g cpi ins dpi of
        StrengthenCo (Is mp1) (Is mp2) Refl Refl dpi0 ->
            case kindStrengthenShift sig c g mp1 ins kmp1 of
                StrengthenKind (Is kmp1k) eqmp1 kmp10 -> case expectKMult c kmp1k eqmp1 of
                    Refl -> case kindStrengthenShift sig c g mp2 ins kmp2 of
                        StrengthenKind (Is kmp2k) eqmp2 kmp20 -> case expectKMult c kmp2k eqmp2 of
                            Refl -> case coStrengthenShift sig c g c1 ins d1 of
                                StrengthenCo (Is a1) (Is a2) Refl Refl d10 ->
                                    case kindStrengthenShift sig c g a1 ins ka1 of
                                        StrengthenKind (Is kk1) eq1 ka10 -> case expectKType c kk1 eq1 of
                                            Refl -> case kindStrengthenShift sig c g a2 ins ka2 of
                                                StrengthenKind (Is kk2) eq2 ka20 -> case expectKType c kk2 eq2 of
                                                    Refl -> case rcoStrengthenShift sig (Succ c) (ERet a1 : g) c2 (InsS ins) d2 of
                                                        StrengthenRCo (Is b1) (Is b2) Refl Refl d20 ->
                                                            case kindStrengthenShift sig (Succ c) (ERet a1 : g) b1 (InsS ins) k1 of
                                                                StrengthenKind (Is kb1) eqb1 k10 -> case expectKType (Succ c) kb1 eqb1 of
                                                                    Refl -> case kindStrengthenShift sig (Succ c) (ERet a1 : g) b2 (InsS ins) k2 of
                                                                        StrengthenKind (Is kb2) eqb2 k20 -> case expectKType (Succ c) kb2 eqb2 of
                                                                            Refl -> case shiftRetFun c tm vl mp1 a1 b1 of
                                                                                Refl -> case shiftRetFun c tm vr mp2 a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1)))) of
                                                                                    Refl -> case shiftPiDRight c c1 b2 of
                                                                                        Refl ->
                                                                                            StrengthenRCo
                                                                                                (Is (mkRetFun tm vl mp1 a1 b1))
                                                                                                (Is (mkRetFun tm vr mp2 a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1))))))
                                                                                                Refl
                                                                                                Refl
                                                                                                (RCPiD origin dpi0 kmp10 kmp20 d10 ka10 ka20 k10 k20 d20)
rcoStrengthenShift sig c g (RCoCon d rargs) ins (RCCon rsig lr drs k1 k2) =
    case rcoArgsStrengthenShift sig c g rargs ins drs of
        StrengthenRCoArgs (Is ts1) (Is ts2) Refl Refl drs0 ->
            case shiftApplyTyArgs c (TCon d) ts1 of
                Refl -> case shiftApplyTyArgs c (TCon d) ts2 of
                    Refl -> case kindStrengthenShift sig c g (tConApp d ts1) ins k1 of
                        StrengthenKind _ _ k10 -> case kindStrengthenShift sig c g (tConApp d ts2) ins k2 of
                            StrengthenKind _ _ k20 -> StrengthenRCo (Is (tConApp d ts1)) (Is (tConApp d ts2)) Refl Refl (RCCon rsig lr drs0 k10 k20)
rcoStrengthenShift sig c g (RCoApp r co) ins (RCApp dr dc k1 k2) =
    case rcoStrengthenShift sig c g r ins dr of
        StrengthenRCo (Is f1) (Is f2) Refl Refl dr0 ->
            case coStrengthenShift sig c g co ins dc of
                StrengthenCo (Is a1) (Is a2) Refl Refl dc0 ->
                    case kindStrengthenShift sig c g (TApp f1 a1) ins k1 of
                        StrengthenKind (Is kk1) Refl k10 ->
                            case kindStrengthenShift sig c g (TApp f2 a2) ins k2 of
                                StrengthenKind (Is kk2) eqk k20 -> case shiftKindInj c kk1 kk2 eqk of
                                    Refl -> StrengthenRCo (Is (TApp f1 a1)) (Is (TApp f2 a2)) Refl Refl (RCApp dr0 dc0 k10 k20)
rcoStrengthenShift sig c g (RCoFunDom r) ins (RCFunDom v1 v2 d) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is t1) (Is t2) Refl Refl d0 ->
            case funViewUnshift c t1 v1 of
                FunViewUnshift _ (Is a1) _ Refl Refl Refl v10 ->
                    case funViewUnshift c t2 v2 of
                        FunViewUnshift _ (Is a2) _ Refl Refl Refl v20 ->
                            StrengthenRCo (Is a1) (Is a2) Refl Refl (RCFunDom v10 v20 d0)
rcoStrengthenShift sig c g (RCoFunInst r e) ins (RCFunInst v1 v2 d de) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is t1) (Is t2) Refl Refl d0 ->
            case funViewUnshift c t1 v1 of
                FunViewUnshift _ _ (Is b1) Refl Refl Refl v10 ->
                    case funViewUnshift c t2 v2 of
                        FunViewUnshift _ (Is a2) (Is b2) Refl Refl Refl v20 ->
                            case tyStrengthenShift sig c g e ins de of
                                StrengthenTy (Is a2') eqa de0 -> case shiftTyInj c a2 a2' eqa of
                                    Refl -> case shiftInstTy Zero c LEZero (termRepl (ECastR e (RCoSym (RCoFunDom r)))) b1 of
                                        Refl -> case shiftInstTy Zero c LEZero (termRepl e) b2 of
                                            Refl -> case shiftCohRepl c (CoRefl unitBody) (ECastR e (RCoSym (RCoFunDom r))) of
                                                Refl -> case shiftCohRepl c (CoRefl unitBody) e of
                                                    Refl ->
                                                        StrengthenRCo
                                                            (Is (instTm b1 (ECastR e (RCoSym (RCoFunDom r)))))
                                                            (Is (instTm b2 e))
                                                            Refl
                                                            Refl
                                                            (RCFunInst v10 v20 d0 de0)
rcoStrengthenShift sig c g (RCoDom r) ins (RCDom d) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
            TArr _ _ _ _ _ a1 _ -> case w2 of
                TArr _ _ _ _ _ a2 _ -> StrengthenRCo (Is a1) (Is a2) Refl Refl (RCDom d0)
rcoStrengthenShift sig c g (RCoSoloField r) ins (RCSoloField ka kb d) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is t1) (Is t2) Refl Refl d0 -> case t1 of
            TSolo a -> case t2 of
                TSolo b -> case kindStrengthenShift sig c g a ins ka of
                    StrengthenKind (Is ak) ea ka0 -> case expectKType c ak ea of
                        Refl -> case kindStrengthenShift sig c g b ins kb of
                            StrengthenKind (Is bk) eb kb0 -> case expectKType c bk eb of
                                Refl -> StrengthenRCo (Is a) (Is b) Refl Refl (RCSoloField ka0 kb0 d0)
rcoStrengthenShift sig c g (RCoCod r) ins (RCCod d) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
            TArr _ _ _ _ _ _ b1 -> case w2 of
                TArr _ _ _ _ _ _ b2 -> StrengthenRCo (Is b1) (Is b2) Refl Refl (RCCod d0)
rcoStrengthenShift sig c g (RCoInst r t) ins (RCInst d kt) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
            TAll _ _ k1 b1 -> case w2 of
                TAll _ _ k2 b2 -> case shiftKindInj c k1 k2 Refl of
                    Refl -> case kindStrengthenShift sig c g t ins kt of
                        StrengthenKind (Is kt0) eqkt kt' -> case shiftKindInj c k1 kt0 eqkt of
                            Refl -> case shiftInstTy Zero c LEZero (typeRepl t) b1 of
                                Refl -> case shiftInstTy Zero c LEZero (typeRepl t) b2 of
                                    Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t) of
                                        Refl -> case shiftUnreflect c t of
                                            Refl -> StrengthenRCo (Is (instTy b1 t)) (Is (instTy b2 t)) Refl Refl (RCInst d0 kt')
rcoStrengthenShift sig c g (RCoInstK r t) ins (RCInstK d kt) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
            TAll _ _ k1 b1 -> case k1 of
                KTy (KClassVal _) _ -> case w2 of
                    TAll _ _ k2 b2 -> case k2 of
                        KTy (KClassVal h2) a2 ->
                            case kindStrengthenShift sig c g t ins kt of
                                StrengthenKind (Is kt0) eqkt kt' -> case shiftKindInj c (KTy (KClassVal h2) a2) kt0 eqkt of
                                    Refl -> case shiftInstTy Zero c LEZero (typeRepl (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom r)))))) b1 of
                                        Refl -> case shiftInstTy Zero c LEZero (typeRepl t) b2 of
                                            Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t) of
                                                Refl -> case shiftUnreflect c t of
                                                    Refl ->
                                                        StrengthenRCo
                                                            (Is (instTy b1 (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom r)))))))
                                                            (Is (instTy b2 t))
                                                            Refl
                                                            Refl
                                                            (RCInstK d0 kt')
rcoStrengthenShift sig c g (RCoInstArr r t) ins (RCInstArr shk d kt) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
            TAll _ _ k1 b1 -> case w2 of
                TAll _ _ k2 b2 ->
                    case kindStrengthenShift sig c g t ins kt of
                        StrengthenKind (Is kt0) eqkt kt' -> case shiftKindInj c k2 kt0 eqkt of
                            Refl -> case shiftInstTy Zero c LEZero (typeRepl (TCast t (KCoSym (KCoAllDom r)))) b1 of
                                Refl -> case shiftInstTy Zero c LEZero (typeRepl t) b2 of
                                    Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t) of
                                        Refl -> case shiftUnreflect c t of
                                            Refl ->
                                                StrengthenRCo
                                                    (Is (instTy b1 (TCast t (KCoSym (KCoAllDom r)))))
                                                    (Is (instTy b2 t))
                                                    Refl
                                                    Refl
                                                    (RCInstArr (sameHigherKindUnshift c k1 k2 shk) d0 kt')
rcoStrengthenShift sig c g (RCoPiDom r) ins (RCPiDom d) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
            TPi _ _ _ a1 _ -> case w2 of
                TPi _ _ _ a2 _ -> StrengthenRCo (Is a1) (Is a2) Refl Refl (RCPiDom d0)
rcoStrengthenShift sig c g (RCoInstR r e) ins (RCInstR d de) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
            TPi _ _ _ _ b1 -> case w2 of
                TPi _ _ _ a2 b2 ->
                    case tyStrengthenShift sig c g e ins de of
                        StrengthenTy (Is a2') eqa de0 -> case shiftTyInj c a2 a2' eqa of
                            Refl -> case shiftInstTy Zero c LEZero (termRepl (ECastR e (RCoSym (RCoPiDom r)))) b1 of
                                Refl -> case shiftInstTy Zero c LEZero (termRepl e) b2 of
                                    Refl -> case shiftCohRepl c (CoRefl unitBody) (ECastR e (RCoSym (RCoPiDom r))) of
                                        Refl -> case shiftCohRepl c (CoRefl unitBody) e of
                                            Refl ->
                                                StrengthenRCo
                                                    (Is (instTm b1 (ECastR e (RCoSym (RCoPiDom r)))))
                                                    (Is (instTm b2 e))
                                                    Refl
                                                    Refl
                                                    (RCInstR d0 de0)
rcoStrengthenShift sig c g (RCoCoInst r co) ins (RCCoInst d dco) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
            TCoArr _ _ _ _ b1 -> case w2 of
                TCoArr _ _ u1 u2 b2 ->
                    case coStrengthenShift sig c g co ins dco of
                        StrengthenCo (Is u1') (Is u2') eq1 eq2 dco0 ->
                            case shiftTyInj c u1 u1' eq1 of
                                Refl -> case shiftTyInj c u2 u2' eq2 of
                                    Refl -> case shiftInstTy Zero c LEZero (coerRepl (CoTrans (CoCoArrL r) (CoTrans co (CoSym (CoCoArrR r))))) b1 of
                                        Refl -> case shiftInstTy Zero c LEZero (coerRepl co) b2 of
                                            Refl ->
                                                StrengthenRCo
                                                    (Is (instCo b1 (CoTrans (CoCoArrL r) (CoTrans co (CoSym (CoCoArrR r))))))
                                                    (Is (instCo b2 co))
                                                    Refl
                                                    Refl
                                                    (RCCoInst d0 dco0)
rcoStrengthenShift sig c g (RCoRCoInst r co) ins (RCCoInstR d dco) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
            TCoArrR _ _ b1 -> case w2 of
                TCoArrR u1 u2 b2 ->
                    case rcoStrengthenShift sig c g co ins dco of
                        StrengthenRCo (Is u1') (Is u2') eq1 eq2 dco0 ->
                            case shiftTyInj c u1 u1' eq1 of
                                Refl -> case shiftTyInj c u2 u2' eq2 of
                                    Refl -> case shiftInstTy Zero c LEZero (repRepl (RCoTrans (RCoRCoArrL r) (RCoTrans co (RCoSym (RCoRCoArrR r))))) b1 of
                                        Refl -> case shiftInstTy Zero c LEZero (repRepl co) b2 of
                                            Refl ->
                                                StrengthenRCo
                                                    (Is (instRCo b1 (RCoTrans (RCoRCoArrL r) (RCoTrans co (RCoSym (RCoRCoArrR r))))))
                                                    (Is (instRCo b2 co))
                                                    Refl
                                                    Refl
                                                    (RCCoInstR d0 dco0)
rcoStrengthenShift sig c g (RCoField j k xs kos es r) ins (RCField d eqSp1 eqSp2 ld lc sl1 sl2 sa ok eq1 eq2) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is u1) (Is u2) Refl Refl d0 ->
            case shiftTConSpineInv c u1 eqSp1 of
                ShiftConSpineInv (Is ts1) Refl eqSp10 ->
                    case shiftTConSpineInv c u2 eqSp2 of
                        ShiftConSpineInv (Is ts2) Refl eqSp20 ->
                            case algKinds sig ld of
                                Is ks -> case sameLenKindsShift c ks ts1 of
                                    Refl -> case sameLenKindsShift c ks ts2 of
                                        Refl -> case slotVal sig ld lc sa of
                                            Is2 slots _ -> case shiftRevTys c ts1 of
                                                Refl -> case shiftRevTys c ts2 of
                                                    Refl -> case shiftPushXsOrdR c (slotOrder slots) j r xs Zero xs kos es of
                                                        Refl -> case shiftPushKosOrdR c (slotOrder slots) j r xs Zero kos es kos es of
                                                            Refl -> case shiftPushEsOrdR c (slotOrder slots) j r xs Zero kos es kos es of
                                                                Refl ->
                                                                    case instSlotAtShiftInv c slots k (revTys ts1) xs kos es eq1 of
                                                                        InstSlotAtShiftInv t1 Refl eq10 ->
                                                                            case instSlotAtShiftInv
                                                                                c
                                                                                slots
                                                                                k
                                                                                (revTys ts2)
                                                                                (pushXsOrdR (slotOrder slots) j r xs Zero xs kos es)
                                                                                (pushKosOrdR (slotOrder slots) j r xs Zero kos es kos es)
                                                                                (pushEsOrdR (slotOrder slots) j r xs Zero kos es kos es)
                                                                                eq2 of
                                                                                InstSlotAtShiftInv t2 Refl eq20 ->
                                                                                    StrengthenRCo
                                                                                        t1
                                                                                        t2
                                                                                        Refl
                                                                                        Refl
                                                                                        (RCField d0 eqSp10 eqSp20 ld lc sl1 sl2 sa (slotsOkStrengthenShift sig c g slots xs kos es (revTys ts1) ins ok) eq10 eq20)
rcoStrengthenShift sig c g (RCoSizeArr c1 r2) ins (RCSizeArr d1 d2 kp1 kp2 kb1 kb2) = case coStrengthenShift sig c g c1 ins d1 of
    StrengthenCo (Is p1) (Is p2) Refl Refl d10 -> case rcoStrengthenShift sig c g r2 ins d2 of
        StrengthenRCo (Is b1) (Is b2) Refl Refl d20 ->
            case kindStrengthenShift sig c g p1 ins kp1 of
                StrengthenKind (Is kp1k) eqp1 kp10 -> case expectKZeroBit c kp1k eqp1 of
                    Refl -> case kindStrengthenShift sig c g p2 ins kp2 of
                        StrengthenKind (Is kp2k) eqp2 kp20 -> case expectKZeroBit c kp2k eqp2 of
                            Refl -> case kindStrengthenShift sig c g b1 ins kb1 of
                                StrengthenKind (Is kb1k) eqb1 kb10 -> case expectKType c kb1k eqb1 of
                                    Refl -> case kindStrengthenShift sig c g b2 ins kb2 of
                                        StrengthenKind (Is kb2k) eqb2 kb20 -> case expectKType c kb2k eqb2 of
                                            Refl -> StrengthenRCo (Is (TSizeArr p1 b1)) (Is (TSizeArr p2 b2)) Refl Refl (RCSizeArr d10 d20 kp10 kp20 kb10 kb20)
rcoStrengthenShift sig c g (RCoSizeArrCod rco) ins (RCSizeArrCod d) = case rcoStrengthenShift sig c g rco ins d of
    StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
        TSizeArr _ b1 -> case w2 of
            TSizeArr _ b2 -> StrengthenRCo (Is b1) (Is b2) Refl Refl (RCSizeArrCod d0)
rcoStrengthenShift sig c g (RCoUTuple rs rcos) ins (RCUTuple dlist ku1 ku2) =
    case rcoListStrengthenShift sig c g rcos ins dlist of
        StrengthenRCoList (Is ts1) (Is ts2) Refl Refl dlist0 ->
            StrengthenRCo
                (Is (TUnboxedTuple rs ts1))
                (Is (TUnboxedTuple rs ts2))
                Refl
                Refl
                (RCUTuple dlist0 (kutupleTysStrengthenShift sig c g rs ts1 ins ku1) (kutupleTysStrengthenShift sig c g rs ts2 ins ku2))
rcoStrengthenShift sig c g (RCoUTupleElem _ rco) ins (RCUTupleElem d l1 l2) =
    case rcoStrengthenShift sig c g rco ins d of
        StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case unshiftTy c w1 Refl of
            Refl -> case w1 of
                TUnboxedTuple _ ts1 -> case unshiftTy c w2 Refl of
                    Refl -> case w2 of
                        TUnboxedTuple _ ts2 -> case lookupShiftTyInv c ts1 l1 of
                            LookupShiftTyInv t1 Refl l10 -> case lookupShiftTyInv c ts2 l2 of
                                LookupShiftTyInv t2 Refl l20 -> StrengthenRCo t1 t2 Refl Refl (RCUTupleElem d0 l10 l20)
rcoStrengthenShift sig c g (RCoUSum rs rcos) ins (RCUSum dlist ku1 ku2) =
    case rcoListStrengthenShift sig c g rcos ins dlist of
        StrengthenRCoList (Is ts1) (Is ts2) Refl Refl dlist0 ->
            StrengthenRCo
                (Is (TUnboxedSum rs ts1))
                (Is (TUnboxedSum rs ts2))
                Refl
                Refl
                (RCUSum dlist0 (kutupleTysStrengthenShift sig c g rs ts1 ins ku1) (kutupleTysStrengthenShift sig c g rs ts2 ins ku2))
rcoStrengthenShift sig c g (RCoUSumElem _ rco) ins (RCUSumElem d l1 l2) =
    case rcoStrengthenShift sig c g rco ins d of
        StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case unshiftTy c w1 Refl of
            Refl -> case w1 of
                TUnboxedSum _ ts1 -> case unshiftTy c w2 Refl of
                    Refl -> case w2 of
                        TUnboxedSum _ ts2 -> case lookupShiftTyInv c ts1 l1 of
                            LookupShiftTyInv t1 Refl l10 -> case lookupShiftTyInv c ts2 l2 of
                                LookupShiftTyInv t2 Refl l20 -> StrengthenRCo t1 t2 Refl Refl (RCUSumElem d0 l10 l20)

-- | Strengthen 'RCoList' past 'Insert'.
rcoListStrengthenShift ::
    forall en g' ts1' ts2'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (rcos :: List RCo) ->
    Insert c en g g' ->
    RCoList sig g' (shiftRCos c rcos) ts1' ts2' ->
    StrengthenRCoList sig c g rcos ts1' ts2'
rcoListStrengthenShift _ _ _ [] _ RCoListNil = StrengthenRCoList (Is []) (Is []) Refl Refl RCoListNil
rcoListStrengthenShift sig c g (r : rs) ins (RCoListCons d rest) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is t1) (Is t2) Refl Refl d0 ->
            case rcoListStrengthenShift sig c g rs ins rest of
                StrengthenRCoList (Is ts1) (Is ts2) Refl Refl rest0 ->
                    StrengthenRCoList (Is (t1 : ts1)) (Is (t2 : ts2)) Refl Refl (RCoListCons d0 rest0)

-- | Strengthen 'RCoArgs' past 'Insert'.
rcoArgsStrengthenShift ::
    forall en g' rs ts1' ts2'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (rargs :: List RArg) ->
    Insert c en g g' ->
    RCoArgs sig g' (shiftRArgs c rargs) rs ts1' ts2' ->
    StrengthenRCoArgs sig c g rargs rs ts1' ts2'
rcoArgsStrengthenShift _ _ _ [] _ RCoArgsNil = StrengthenRCoArgs (Is []) (Is []) Refl Refl RCoArgsNil
rcoArgsStrengthenShift sig c g (RANom co : rargs) ins (RCoArgsNom d rest) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is t1) (Is t2) Refl Refl d0 ->
            case rcoArgsStrengthenShift sig c g rargs ins rest of
                StrengthenRCoArgs (Is ts1) (Is ts2) Refl Refl rest0 ->
                    StrengthenRCoArgs (Is (t1 : ts1)) (Is (t2 : ts2)) Refl Refl (RCoArgsNom d0 rest0)
rcoArgsStrengthenShift sig c g (RARep r : rargs) ins (RCoArgsRep d rest) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is t1) (Is t2) Refl Refl d0 ->
            case rcoArgsStrengthenShift sig c g rargs ins rest of
                StrengthenRCoArgs (Is ts1) (Is ts2) Refl Refl rest0 ->
                    StrengthenRCoArgs (Is (t1 : ts1)) (Is (t2 : ts2)) Refl Refl (RCoArgsRep d0 rest0)
rcoArgsStrengthenShift sig c g (RAPhant t1 t2 : rargs) ins (RCoArgsPhant rest) =
    case rcoArgsStrengthenShift sig c g rargs ins rest of
        StrengthenRCoArgs (Is ts1) (Is ts2) Refl Refl rest0 ->
            StrengthenRCoArgs (Is (t1 : ts1)) (Is (t2 : ts2)) Refl Refl (RCoArgsPhant rest0)

-- | Strengthen 'SubMultHas' past 'Insert'.
subMultStrengthenShift ::
    forall en g' t1' t2'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (sc :: SubMultCo) ->
    Insert c en g g' ->
    SubMultHas sig g' (shiftSubMultCo c sc) t1' t2' ->
    StrengthenSubMult sig c g sc t1' t2'
subMultStrengthenShift _ _ _ (SMCoRefl t) _ SMRefl = StrengthenSubMult (Is t) (Is t) Refl Refl SMRefl
subMultStrengthenShift sig c g (SMCoOne tm mf w ha hb a b) ins (SMOne kmf kw ra rb) =
    case kindStrengthenShift sig c g mf ins kmf of
        StrengthenKind (Is kmfk) eqmf kmf0 -> case expectKMatch c kmfk eqmf of
            Refl -> case kindStrengthenShift sig c g w ins kw of
                StrengthenKind (Is kwk) eqw kw0 -> case expectKMult c kwk eqw of
                    Refl -> case runtimeStrengthenShift sig c g a ins ra of
                        StrengthenRuntime (Is s1) (Is rep1) Refl ra0 ->
                            case runtimeStrengthenShift sig c g b ins rb of
                                StrengthenRuntime (Is s2) (Is rep2) Refl rb0 ->
                                    case shiftTyInj c ha (TTypeHead s1 rep1) Refl of
                                        Refl -> case shiftTyInj c hb (TTypeHead s2 rep2) Refl of
                                            Refl ->
                                                StrengthenSubMult
                                                    (Is (TArr tm mf TMultOne (TTypeHead s1 rep1) (TTypeHead s2 rep2) a b))
                                                    (Is (TArr tm mf w (TTypeHead s1 rep1) (TTypeHead s2 rep2) a b))
                                                    Refl
                                                    Refl
                                                    (SMOne kmf0 kw0 ra0 rb0)
subMultStrengthenShift sig c g (SMCoArr tm mf mp ha hb sc1 sc2) ins (SMArr kmf kmp ra1 ra2 rb1 rb2 d1 d2) =
    case kindStrengthenShift sig c g mf ins kmf of
        StrengthenKind (Is kmfk) eqmf kmf0 -> case expectKMatch c kmfk eqmf of
            Refl -> case kindStrengthenShift sig c g mp ins kmp of
                StrengthenKind (Is kmpk) eqmp kmp0 -> case expectKMult c kmpk eqmp of
                    Refl -> case subMultStrengthenShift sig c g sc1 ins d1 of
                        StrengthenSubMult (Is a2) (Is a1) Refl Refl d10 ->
                            case subMultStrengthenShift sig c g sc2 ins d2 of
                                StrengthenSubMult (Is b1) (Is b2) Refl Refl d20 ->
                                    case runtimeStrengthenShift sig c g a1 ins ra1 of
                                        StrengthenRuntime (Is s1) (Is rep1) Refl ra10 ->
                                            case runtimeStrengthenShift sig c g a2 ins ra2 of
                                                StrengthenRuntime (Is s1') (Is rep1') eq1 ra20 ->
                                                    case shiftTyInj c (TTypeHead s1 rep1) (TTypeHead s1' rep1') eq1 of
                                                        Refl -> case runtimeStrengthenShift sig c g b1 ins rb1 of
                                                            StrengthenRuntime (Is s2) (Is rep2) Refl rb10 ->
                                                                case runtimeStrengthenShift sig c g b2 ins rb2 of
                                                                    StrengthenRuntime (Is s2') (Is rep2') eq2 rb20 ->
                                                                        case shiftTyInj c (TTypeHead s2 rep2) (TTypeHead s2' rep2') eq2 of
                                                                            Refl ->
                                                                                case shiftTyInj c ha (TTypeHead s1 rep1) Refl of
                                                                                    Refl -> case shiftTyInj c hb (TTypeHead s2 rep2) Refl of
                                                                                        Refl ->
                                                                                            StrengthenSubMult
                                                                                                (Is (TArr tm mf mp (TTypeHead s1 rep1) (TTypeHead s2 rep2) a1 b1))
                                                                                                (Is (TArr tm mf mp (TTypeHead s1 rep1) (TTypeHead s2 rep2) a2 b2))
                                                                                                Refl
                                                                                                Refl
                                                                                                (SMArr kmf0 kmp0 ra10 ra20 rb10 rb20 d10 d20)
subMultStrengthenShift sig c g (SMCoAll tm mf k sc) ins (SMAll kmf wk kb1 kb2 d) =
    case kindStrengthenShift sig c g mf ins kmf of
        StrengthenKind (Is kmfk) eqmf kmf0 -> case expectKMatch c kmfk eqmf of
            Refl -> case subMultStrengthenShift sig (Succ c) (EType k : g) sc (InsS ins) d of
                StrengthenSubMult (Is b1) (Is b2) Refl Refl d0 ->
                    case kindStrengthenShift sig (Succ c) (EType k : g) b1 (InsS ins) kb1 of
                        StrengthenKind (Is kb1k) eqb1 kb10 -> case expectKType (Succ c) kb1k eqb1 of
                            Refl -> case kindStrengthenShift sig (Succ c) (EType k : g) b2 (InsS ins) kb2 of
                                StrengthenKind (Is kb2k) eqb2 kb20 -> case expectKType (Succ c) kb2k eqb2 of
                                    Refl ->
                                        StrengthenSubMult
                                            (Is (TAll tm mf k b1))
                                            (Is (TAll tm mf k b2))
                                            Refl
                                            Refl
                                            (SMAll kmf0 (wfKindStrengthenShift sig c g k ins wk) kb10 kb20 d0)
subMultStrengthenShift sig c g (SMCoPi tm vis mp a sc) ins (SMPi eq1 eq2 kmp ka kb1 kb2 d) =
    case kindStrengthenShift sig c g mp ins kmp of
        StrengthenKind (Is kmpk) eqmp kmp0 -> case expectKMult c kmpk eqmp of
            Refl -> case kindStrengthenShift sig c g a ins ka of
                StrengthenKind (Is kak) eqa ka0 -> case expectKType c kak eqa of
                    Refl -> case subMultStrengthenShift sig (Succ c) (ERet a : g) sc (InsS ins) d of
                        StrengthenSubMult (Is b1) (Is b2) Refl Refl d0 ->
                            case kindStrengthenShift sig (Succ c) (ERet a : g) b1 (InsS ins) kb1 of
                                StrengthenKind (Is kb1k) eqb1 kb10 -> case expectKType (Succ c) kb1k eqb1 of
                                    Refl -> case kindStrengthenShift sig (Succ c) (ERet a : g) b2 (InsS ins) kb2 of
                                        StrengthenKind (Is kb2k) eqb2 kb20 -> case expectKType (Succ c) kb2k eqb2 of
                                            Refl -> case shiftRetFun c tm vis mp a b1 of
                                                Refl -> case shiftRetFun c tm vis mp a b2 of
                                                    Refl ->
                                                        StrengthenSubMult
                                                            (Is (TPi tm vis mp a b1))
                                                            (Is (TPi tm vis mp a b2))
                                                            Refl
                                                            Refl
                                                            (SMPi (shiftTyInj c (mkRetFun tm vis mp a b1) (TPi tm vis mp a b1) eq1) (shiftTyInj c (mkRetFun tm vis mp a b2) (TPi tm vis mp a b2) eq2) kmp0 ka0 kb10 kb20 d0)
subMultStrengthenShift sig c g (SMCoTrans c1 c2) ins (SMTrans d1 d2) =
    case subMultStrengthenShift sig c g c1 ins d1 of
        StrengthenSubMult t1 (Is t2) Refl Refl d10 ->
            case subMultStrengthenShift sig c g c2 ins d2 of
                StrengthenSubMult (Is t2') t3 eq2 Refl d20 -> case shiftTyInj c t2 t2' eq2 of
                    Refl -> StrengthenSubMult t1 t3 Refl Refl (SMTrans d10 d20)

-- | Exact shifted-endpoints corollary of 'subMultStrengthenShift'.
subMultStrengthenShiftEq ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (sc :: SubMultCo) (t1 :: Ty) (t2 :: Ty) ->
    Insert c en g g' ->
    SubMultHas sig g' (shiftSubMultCo c sc) (shiftTy c t1) (shiftTy c t2) ->
    SubMultHas sig g sc t1 t2
subMultStrengthenShiftEq sig c g sc t1 t2 ins d = case subMultStrengthenShift sig c g sc ins d of
    StrengthenSubMult (Is t10) (Is t20) eq1 eq2 d0 -> case shiftTyInj c t1 t10 eq1 of
        Refl -> case shiftTyInj c t2 t20 eq2 of
            Refl -> d0

-- | Strengthen 'SizeOrdHas' past 'Insert'.
sizeOrdStrengthenShift ::
    forall en g' p'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (ev :: SizeOrdEv) ->
    Insert c en g g' ->
    SizeOrdHas sig g' (shiftSizeOrd c ev) p' ->
    StrengthenSizeOrd sig c g ev p'
sizeOrdStrengthenShift _ c g (SOrdVar x) ins (SO_Var l) = case lookupStrengthen c g x ins l of
    LookupStr (Is (ESizeOrd p0)) Refl l0 -> StrengthenSizeOrd (Is p0) Refl (SO_Var l0)
    LookupStr (Is (EType _)) eq _ -> case eq of {}
    LookupStr (Is (ETerm _)) eq _ -> case eq of {}
    LookupStr (Is (ERet _)) eq _ -> case eq of {}
    LookupStr (Is (ECoer _ _)) eq _ -> case eq of {}
    LookupStr (Is (ECoerR _ _)) eq _ -> case eq of {}
    LookupStr (Is (ETypeR _)) eq _ -> case eq of {}
    LookupStr (Is (ESizeSub _ _)) eq _ -> case eq of {}
sizeOrdStrengthenShift sig c g (SOrdCast ev c1 c2) ins (SO_CastLt dev dc1 dc2 ki2 kj2) =
    case sizeOrdStrengthenShift sig c g ev ins dev of
        StrengthenSizeOrd (Is p0) Refl dev0 -> case p0 of
            TSizeLt s i1 j1 -> case coStrengthenShift sig c g c1 ins dc1 of
                StrengthenCo (Is i1') (Is i2) eqi1 Refl dc10 -> case shiftTyInj c i1 i1' eqi1 of
                    Refl -> case coStrengthenShift sig c g c2 ins dc2 of
                        StrengthenCo (Is j1') (Is j2) eqj1 Refl dc20 -> case shiftTyInj c j1 j1' eqj1 of
                            Refl -> case kindStrengthenShift sig c g i2 ins ki2 of
                                StrengthenKind (Is ki2k) eqi2 ki20 -> case shiftKindInj c (kVal TSize) ki2k eqi2 of
                                    Refl -> case kindStrengthenShift sig c g j2 ins kj2 of
                                        StrengthenKind (Is kj2k) eqj2 kj20 -> case expectKSizeSort c s kj2k eqj2 of
                                            Refl -> StrengthenSizeOrd (Is (TSizeLt s i2 j2)) Refl (SO_CastLt dev0 dc10 dc20 ki20 kj20)
sizeOrdStrengthenShift sig c g (SOrdCast ev c1 c2) ins (SO_CastLe dev dc1 dc2 ki2 kj2) =
    case sizeOrdStrengthenShift sig c g ev ins dev of
        StrengthenSizeOrd (Is p0) Refl dev0 -> case p0 of
            TSizeLe s i1 j1 -> case coStrengthenShift sig c g c1 ins dc1 of
                StrengthenCo (Is i1') (Is i2) eqi1 Refl dc10 -> case shiftTyInj c i1 i1' eqi1 of
                    Refl -> case coStrengthenShift sig c g c2 ins dc2 of
                        StrengthenCo (Is j1') (Is j2) eqj1 Refl dc20 -> case shiftTyInj c j1 j1' eqj1 of
                            Refl -> case kindStrengthenShift sig c g i2 ins ki2 of
                                StrengthenKind (Is ki2k) eqi2 ki20 -> case expectKSizeSort c s ki2k eqi2 of
                                    Refl -> case kindStrengthenShift sig c g j2 ins kj2 of
                                        StrengthenKind (Is kj2k) eqj2 kj20 -> case expectKSizeSort c s kj2k eqj2 of
                                            Refl -> StrengthenSizeOrd (Is (TSizeLe s i2 j2)) Refl (SO_CastLe dev0 dc10 dc20 ki20 kj20)
sizeOrdStrengthenShift sig c g (SOrdReflLe s i) ins (SO_ReflLe ki) =
    case kindStrengthenShift sig c g i ins ki of
        StrengthenKind (Is kik) eqi ki0 -> case expectKSizeSort c s kik eqi of
            Refl -> StrengthenSizeOrd (Is (TSizeLe s i i)) Refl (SO_ReflLe ki0)
sizeOrdStrengthenShift sig c g (SOrdZeroLe i) ins (SO_ZeroLe ki) =
    case kindStrengthenShift sig c g i ins ki of
        StrengthenKind (Is kik) eqi ki0 -> case shiftKindInj c (kVal TSize) kik eqi of
            Refl -> StrengthenSizeOrd (Is (TSizeLe SortSize TSize0 i)) Refl (SO_ZeroLe ki0)
sizeOrdStrengthenShift sig c g (SOrdUpLt i) ins (SO_UpLt ki) =
    case kindStrengthenShift sig c g i ins ki of
        StrengthenKind (Is kik) eqi ki0 -> case shiftKindInj c (kVal TSize) kik eqi of
            Refl -> StrengthenSizeOrd (Is (TSizeLt SortSize i (TSizeUp i))) Refl (SO_UpLt ki0)
sizeOrdStrengthenShift sig c g (SOrdTransLe s e1 e2) ins (SO_TransLe d1 d2) =
    case sizeOrdStrengthenShift sig c g e1 ins d1 of
        StrengthenSizeOrd (Is w1) Refl d10 -> case w1 of
            TSizeLe _ i j -> case sizeOrdStrengthenShift sig c g e2 ins d2 of
                StrengthenSizeOrd (Is w2) Refl d20 -> case w2 of
                    TSizeLe _ j' m -> case shiftTyInj c j j' Refl of
                        Refl -> StrengthenSizeOrd (Is (TSizeLe s i m)) Refl (SO_TransLe d10 d20)
sizeOrdStrengthenShift sig c g (SOrdTransLt s e1 e2) ins (SO_TransLt d1 d2) =
    case sizeOrdStrengthenShift sig c g e1 ins d1 of
        StrengthenSizeOrd (Is w1) Refl d10 -> case w1 of
            TSizeLt SortSize i j -> case sizeOrdStrengthenShift sig c g e2 ins d2 of
                StrengthenSizeOrd (Is w2) Refl d20 -> case w2 of
                    TSizeLt _ j' m -> case shiftTyInj c j j' Refl of
                        Refl -> StrengthenSizeOrd (Is (TSizeLt s i m)) Refl (SO_TransLt d10 d20)
sizeOrdStrengthenShift sig c g (SOrdTransLtLe s e1 e2) ins (SO_TransLtLe d1 d2) =
    case sizeOrdStrengthenShift sig c g e1 ins d1 of
        StrengthenSizeOrd (Is w1) Refl d10 -> case w1 of
            TSizeLt _ i j -> case sizeOrdStrengthenShift sig c g e2 ins d2 of
                StrengthenSizeOrd (Is w2) Refl d20 -> case w2 of
                    TSizeLe _ j' m -> case shiftTyInj c j j' Refl of
                        Refl -> StrengthenSizeOrd (Is (TSizeLt s i m)) Refl (SO_TransLtLe d10 d20)
sizeOrdStrengthenShift sig c g (SOrdTransLeLt s e1 e2) ins (SO_TransLeLt d1 d2) =
    case sizeOrdStrengthenShift sig c g e1 ins d1 of
        StrengthenSizeOrd (Is w1) Refl d10 -> case w1 of
            TSizeLe SortSize i j -> case sizeOrdStrengthenShift sig c g e2 ins d2 of
                StrengthenSizeOrd (Is w2) Refl d20 -> case w2 of
                    TSizeLt _ j' m -> case shiftTyInj c j j' Refl of
                        Refl -> StrengthenSizeOrd (Is (TSizeLt s i m)) Refl (SO_TransLeLt d10 d20)
sizeOrdStrengthenShift sig c g (SOrdLtToLe e) ins (SO_LtToLe d) =
    case sizeOrdStrengthenShift sig c g e ins d of
        StrengthenSizeOrd (Is w) Refl d0 -> case w of
            TSizeLt SortSize i j -> StrengthenSizeOrd (Is (TSizeLe SortSize i j)) Refl (SO_LtToLe d0)
sizeOrdStrengthenShift sig c g (SOrdUpMonoLe e) ins (SO_UpMonoLe d) =
    case sizeOrdStrengthenShift sig c g e ins d of
        StrengthenSizeOrd (Is w) Refl d0 -> case w of
            TSizeLe SortSize i j -> StrengthenSizeOrd (Is (TSizeLe SortSize (TSizeUp i) (TSizeUp j))) Refl (SO_UpMonoLe d0)
sizeOrdStrengthenShift sig c g (SOrdUpMonoLt e) ins (SO_UpMonoLt d) =
    case sizeOrdStrengthenShift sig c g e ins d of
        StrengthenSizeOrd (Is w) Refl d0 -> case w of
            TSizeLt SortSize i j -> StrengthenSizeOrd (Is (TSizeLt SortSize (TSizeUp i) (TSizeUp j))) Refl (SO_UpMonoLt d0)
sizeOrdStrengthenShift sig c g (SOrdLtUp e) ins (SO_LtUp d) =
    case sizeOrdStrengthenShift sig c g e ins d of
        StrengthenSizeOrd (Is w) Refl d0 -> case w of
            TSizeLt SortSize i (TSizeUp j) -> StrengthenSizeOrd (Is (TSizeLe SortSize i j)) Refl (SO_LtUp d0)
sizeOrdStrengthenShift sig c g (SOrdUpLe e) ins (SO_UpLe d) =
    case sizeOrdStrengthenShift sig c g e ins d of
        StrengthenSizeOrd (Is w) Refl d0 -> case w of
            TSizeLe SortSize (TSizeUp i) j -> StrengthenSizeOrd (Is (TSizeLt SortSize i j)) Refl (SO_UpLe d0)
sizeOrdStrengthenShift sig c g (SOrdMaxL i j) ins (SO_MaxL ki kj) =
    case kindStrengthenShift sig c g i ins ki of
        StrengthenKind (Is kik) eqi ki0 -> case shiftKindInj c (kVal TSize) kik eqi of
            Refl -> case kindStrengthenShift sig c g j ins kj of
                StrengthenKind (Is kjk) eqj kj0 -> case shiftKindInj c (kVal TSize) kjk eqj of
                    Refl -> StrengthenSizeOrd (Is (TSizeLe SortSize i (TSizeMax i j))) Refl (SO_MaxL ki0 kj0)
sizeOrdStrengthenShift sig c g (SOrdMaxR i j) ins (SO_MaxR ki kj) =
    case kindStrengthenShift sig c g i ins ki of
        StrengthenKind (Is kik) eqi ki0 -> case shiftKindInj c (kVal TSize) kik eqi of
            Refl -> case kindStrengthenShift sig c g j ins kj of
                StrengthenKind (Is kjk) eqj kj0 -> case shiftKindInj c (kVal TSize) kjk eqj of
                    Refl -> StrengthenSizeOrd (Is (TSizeLe SortSize j (TSizeMax i j))) Refl (SO_MaxR ki0 kj0)
sizeOrdStrengthenShift sig c g (SOrdMaxLubLe e1 e2) ins (SO_MaxLubLe d1 d2) =
    case sizeOrdStrengthenShift sig c g e1 ins d1 of
        StrengthenSizeOrd (Is w1) Refl d10 -> case w1 of
            TSizeLe SortSize i m -> case sizeOrdStrengthenShift sig c g e2 ins d2 of
                StrengthenSizeOrd (Is w2) Refl d20 -> case w2 of
                    TSizeLe SortSize j m' -> case shiftTyInj c m m' Refl of
                        Refl -> StrengthenSizeOrd (Is (TSizeLe SortSize (TSizeMax i j) m)) Refl (SO_MaxLubLe d10 d20)
sizeOrdStrengthenShift sig c g (SOrdMaxLubLt s e1 e2) ins (SO_MaxLubLt d1 d2) =
    case sizeOrdStrengthenShift sig c g e1 ins d1 of
        StrengthenSizeOrd (Is w1) Refl d10 -> case w1 of
            TSizeLt _ i m -> case sizeOrdStrengthenShift sig c g e2 ins d2 of
                StrengthenSizeOrd (Is w2) Refl d20 -> case w2 of
                    TSizeLt _ j m' -> case shiftTyInj c m m' Refl of
                        Refl -> StrengthenSizeOrd (Is (TSizeLt s (TSizeMax i j) m)) Refl (SO_MaxLubLt d10 d20)
sizeOrdStrengthenShift sig c g (SOrdFinInf i) ins (SO_FinInf ki) =
    case kindStrengthenShift sig c g i ins ki of
        StrengthenKind (Is kik) eqi ki0 -> case shiftKindInj c (kVal TSize) kik eqi of
            Refl -> StrengthenSizeOrd (Is (TSizeLt SortExtSize i TSizeInfty)) Refl (SO_FinInf ki0)
sizeOrdStrengthenShift sig c g (SOrdLeInf x) ins (SO_LeInf kx) =
    case kindStrengthenShift sig c g x ins kx of
        StrengthenKind (Is kxk) eqx kx0 -> case shiftKindInj c (kVal TExtSize) kxk eqx of
            Refl -> StrengthenSizeOrd (Is (TSizeLe SortExtSize x TSizeInfty)) Refl (SO_LeInf kx0)
sizeOrdStrengthenShift sig c g (SOrdExtZeroLe x) ins (SO_ExtZeroLe kx) =
    case kindStrengthenShift sig c g x ins kx of
        StrengthenKind (Is kxk) eqx kx0 -> case shiftKindInj c (kVal TExtSize) kxk eqx of
            Refl -> StrengthenSizeOrd (Is (TSizeLe SortExtSize (TSizeFin TSize0) x)) Refl (SO_ExtZeroLe kx0)
sizeOrdStrengthenShift sig c g (SOrdFinMonoLe e) ins (SO_FinMonoLe d) =
    case sizeOrdStrengthenShift sig c g e ins d of
        StrengthenSizeOrd (Is w) Refl d0 -> case w of
            TSizeLe SortSize i j -> StrengthenSizeOrd (Is (TSizeLe SortExtSize (TSizeFin i) (TSizeFin j))) Refl (SO_FinMonoLe d0)
sizeOrdStrengthenShift sig c g (SOrdFinUnpackLe e) ins (SO_FinUnpackLe d) =
    case sizeOrdStrengthenShift sig c g e ins d of
        StrengthenSizeOrd (Is w) Refl d0 -> case w of
            TSizeLe SortExtSize (TSizeFin i) (TSizeFin j) -> StrengthenSizeOrd (Is (TSizeLe SortSize i j)) Refl (SO_FinUnpackLe d0)
sizeOrdStrengthenShift sig c g (SOrdFinLt e) ins (SO_FinLt d) =
    case sizeOrdStrengthenShift sig c g e ins d of
        StrengthenSizeOrd (Is w) Refl d0 -> case w of
            TSizeLt SortSize i j -> StrengthenSizeOrd (Is (TSizeLt SortExtSize i (TSizeFin j))) Refl (SO_FinLt d0)
sizeOrdStrengthenShift sig c g (SOrdFinUnpackLt e) ins (SO_FinUnpackLt d) =
    case sizeOrdStrengthenShift sig c g e ins d of
        StrengthenSizeOrd (Is w) Refl d0 -> case w of
            TSizeLt SortExtSize i (TSizeFin j) -> StrengthenSizeOrd (Is (TSizeLt SortSize i j)) Refl (SO_FinUnpackLt d0)
sizeOrdStrengthenShift sig c g (SOrdExtLtToLe e) ins (SO_ExtLtToLe d) =
    case sizeOrdStrengthenShift sig c g e ins d of
        StrengthenSizeOrd (Is w) Refl d0 -> case w of
            TSizeLt SortExtSize i x -> StrengthenSizeOrd (Is (TSizeLe SortExtSize (TSizeFin i) x)) Refl (SO_ExtLtToLe d0)
sizeOrdStrengthenShift sig c g (SOrdExtUpLe e) ins (SO_ExtUpLe d) =
    case sizeOrdStrengthenShift sig c g e ins d of
        StrengthenSizeOrd (Is w) Refl d0 -> case w of
            TSizeLe SortExtSize (TSizeFin (TSizeUp i)) x -> StrengthenSizeOrd (Is (TSizeLt SortExtSize i x)) Refl (SO_ExtUpLe d0)
sizeOrdStrengthenShift sig c g (SOrdExtLtToUpLe e) ins (SO_ExtLtToUpLe d) =
    case sizeOrdStrengthenShift sig c g e ins d of
        StrengthenSizeOrd (Is w) Refl d0 -> case w of
            TSizeLt SortExtSize i x -> StrengthenSizeOrd (Is (TSizeLe SortExtSize (TSizeFin (TSizeUp i)) x)) Refl (SO_ExtLtToUpLe d0)
sizeOrdStrengthenShift sig c g (SOrdExtMaxLubLe e1 e2) ins (SO_ExtMaxLubLe d1 d2) =
    case sizeOrdStrengthenShift sig c g e1 ins d1 of
        StrengthenSizeOrd (Is w1) Refl d10 -> case w1 of
            TSizeLe SortExtSize (TSizeFin i) x -> case sizeOrdStrengthenShift sig c g e2 ins d2 of
                StrengthenSizeOrd (Is w2) Refl d20 -> case w2 of
                    TSizeLe SortExtSize (TSizeFin j) x' -> case shiftTyInj c x x' Refl of
                        Refl -> StrengthenSizeOrd (Is (TSizeLe SortExtSize (TSizeFin (TSizeMax i j)) x)) Refl (SO_ExtMaxLubLe d10 d20)

-- | Exact shifted-predicate corollary of 'sizeOrdStrengthenShift'.
sizeOrdStrengthenShiftEq ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (ev :: SizeOrdEv) (p :: Ty) ->
    Insert c en g g' ->
    SizeOrdHas sig g' (shiftSizeOrd c ev) (shiftTy c p) ->
    SizeOrdHas sig g ev p
sizeOrdStrengthenShiftEq sig c g ev p ins d = case sizeOrdStrengthenShift sig c g ev ins d of
    StrengthenSizeOrd (Is p0) eq d0 -> case shiftTyInj c p p0 eq of
        Refl -> d0

-- | Strengthen 'SizeSubHas' past 'Insert'.
sizeSubStrengthenShift ::
    forall en g' a' b'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (sc :: SizeSubEv) ->
    Insert c en g g' ->
    SizeSubHas sig g' (shiftSizeSub c sc) a' b' ->
    StrengthenSizeSub sig c g sc a' b'
sizeSubStrengthenShift _ c g (SSubVar x) ins (SSubVarEv l) = case lookupStrengthen c g x ins l of
    LookupStr (Is (ESizeSub a0 b0)) Refl l0 -> StrengthenSizeSub (Is a0) (Is b0) Refl Refl (SSubVarEv l0)
    LookupStr (Is (EType _)) eq _ -> case eq of {}
    LookupStr (Is (ETerm _)) eq _ -> case eq of {}
    LookupStr (Is (ERet _)) eq _ -> case eq of {}
    LookupStr (Is (ECoer _ _)) eq _ -> case eq of {}
    LookupStr (Is (ECoerR _ _)) eq _ -> case eq of {}
    LookupStr (Is (ETypeR _)) eq _ -> case eq of {}
    LookupStr (Is (ESizeOrd _)) eq _ -> case eq of {}
sizeSubStrengthenShift sig c g (SubCast sc co) ins (SSubCast dsc dco ka1 ka2 kb2) =
    case sizeSubStrengthenShift sig c g sc ins dsc of
        StrengthenSizeSub (Is a1) (Is b1) Refl Refl dsc0 ->
            case coStrengthenShift sig c g co ins dco of
                StrengthenCo (Is w1) (Is w2) Refl Refl dco0 -> case w1 of
                    TSizeSub a1' b1' -> case shiftTyInj c a1 a1' Refl of
                        Refl -> case shiftTyInj c b1 b1' Refl of
                            Refl -> case w2 of
                                TSizeSub a2 b2 ->
                                    case kindStrengthenShift sig c g a1 ins ka1 of
                                        StrengthenKind (Is ka1k) eqa1 ka10 -> case expectKType c ka1k eqa1 of
                                            Refl -> case kindStrengthenShift sig c g a2 ins ka2 of
                                                StrengthenKind (Is ka2k) eqa2 ka20 -> case expectKType c ka2k eqa2 of
                                                    Refl -> case kindStrengthenShift sig c g b2 ins kb2 of
                                                        StrengthenKind (Is kb2k) eqb2 kb20 -> case expectKType c kb2k eqb2 of
                                                            Refl -> StrengthenSizeSub (Is a2) (Is b2) Refl Refl (SSubCast dsc0 dco0 ka10 ka20 kb20)
sizeSubStrengthenShift sig c g (SubRefl a) ins (SSubRefl ka) =
    case kindStrengthenShift sig c g a ins ka of
        StrengthenKind (Is kak) eqa ka0 -> case expectKType c kak eqa of
            Refl -> StrengthenSizeSub (Is a) (Is a) Refl Refl (SSubRefl ka0)
sizeSubStrengthenShift sig c g (SubTrans s1 s2) ins (SSubTrans d1 d2) =
    case sizeSubStrengthenShift sig c g s1 ins d1 of
        StrengthenSizeSub (Is a) (Is b) Refl Refl d10 ->
            case sizeSubStrengthenShift sig c g s2 ins d2 of
                StrengthenSizeSub (Is b') (Is t3) eqb Refl d20 -> case shiftTyInj c b b' eqb of
                    Refl -> StrengthenSizeSub (Is a) (Is t3) Refl Refl (SSubTrans d10 d20)
sizeSubStrengthenShift sig c g (SubFun tm mf mp s1 s2) ins (SSubFun kmf kmp ka1 ka2 kb1 kb2 d1 d2) =
    case kindStrengthenShift sig c g mf ins kmf of
        StrengthenKind (Is kmfk) eqmf kmf0 -> case expectKMatch c kmfk eqmf of
            Refl -> case kindStrengthenShift sig c g mp ins kmp of
                StrengthenKind (Is kmpk) eqmp kmp0 -> case expectKMult c kmpk eqmp of
                    Refl -> case sizeSubStrengthenShift sig c g s1 ins d1 of
                        StrengthenSizeSub (Is a2) (Is a1) Refl Refl d10 ->
                            case sizeSubStrengthenShift sig c g s2 ins d2 of
                                StrengthenSizeSub (Is b1) (Is b2) Refl Refl d20 ->
                                    case kindStrengthenShift sig c g a1 ins ka1 of
                                        StrengthenKind (Is ka1k) eqa1 ka10 -> case expectKType c ka1k eqa1 of
                                            Refl -> case kindStrengthenShift sig c g a2 ins ka2 of
                                                StrengthenKind (Is ka2k) eqa2 ka20 -> case expectKType c ka2k eqa2 of
                                                    Refl -> case kindStrengthenShift sig c g b1 ins kb1 of
                                                        StrengthenKind (Is kb1k) eqb1 kb10 -> case expectKType c kb1k eqb1 of
                                                            Refl -> case kindStrengthenShift sig c g b2 ins kb2 of
                                                                StrengthenKind (Is kb2k) eqb2 kb20 -> case expectKType c kb2k eqb2 of
                                                                    Refl -> StrengthenSizeSub (Is (TArr tm mf mp typeHeadLifted typeHeadLifted a1 b1)) (Is (TArr tm mf mp typeHeadLifted typeHeadLifted a2 b2)) Refl Refl (SSubFun kmf0 kmp0 ka10 ka20 kb10 kb20 d10 d20)
sizeSubStrengthenShift sig c g (SubDelay s i k f h le pw) ins (SSubDelay kmf1 kmf2 ki kk kf kh dle dpw) =
    case kindStrengthenShift sig c g i ins ki of
        StrengthenKind (Is kik) eqi ki0 -> case expectKSizeSort c s kik eqi of
            Refl -> case kindStrengthenShift sig c g k ins kk of
                StrengthenKind (Is kkk) eqk kk0 -> case expectKSizeSort c s kkk eqk of
                    Refl -> case kindStrengthenShift sig c g f ins kf of
                        StrengthenKind (Is kfk) Refl kf0 -> case kfk of
                            KFun mf1 kfdom kfres -> case shiftKindInj c (kVal TSize) kfdom Refl of
                                Refl -> case expectKType (Succ c) kfres Refl of
                                    Refl -> case kindStrengthenShift sig c g mf1 ins kmf1 of
                                        StrengthenKind (Is kmf1k) eqmf1 kmf10 -> case expectKMatch c kmf1k eqmf1 of
                                            Refl -> case kindStrengthenShift sig c g h ins kh of
                                                StrengthenKind (Is khk) Refl kh0 -> case khk of
                                                    KFun mf2 khdom khres -> case shiftKindInj c (kVal TSize) khdom Refl of
                                                        Refl -> case expectKType (Succ c) khres Refl of
                                                            Refl -> case kindStrengthenShift sig c g mf2 ins kmf2 of
                                                                StrengthenKind (Is kmf2k) eqmf2 kmf20 -> case expectKMatch c kmf2k eqmf2 of
                                                                    Refl -> case sizeOrdStrengthenShift sig c g le ins dle of
                                                                        StrengthenSizeOrd (Is wle) Refl dle0 -> case wle of
                                                                            TSizeLe _ k0 i0 -> case shiftTyInj c k k0 Refl of
                                                                                Refl -> case shiftTyInj c i i0 Refl of
                                                                                    Refl -> case shiftShiftTy (LEZero :: LE Zero c) k of
                                                                                        Refl -> case sizeSubStrengthenShift sig (Succ (Succ c)) (ESizeOrd (TSizeLt s (TVar Zero) (shiftTy Zero k)) : EType (kVal TSize) : g) pw (InsS (InsS ins)) dpw of
                                                                                            StrengthenSizeSub (Is p1) (Is p2) Refl Refl dpw0 ->
                                                                                                case shiftShiftTy (LEZero :: LE Zero c) f of
                                                                                                    Refl -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero f) of
                                                                                                        Refl -> case shiftTyInj (Succ (Succ c)) (TApp (shiftTy Zero (shiftTy Zero f)) (TVar (Succ Zero))) p1 Refl of
                                                                                                            Refl -> case shiftShiftTy (LEZero :: LE Zero c) h of
                                                                                                                Refl -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero h) of
                                                                                                                    Refl -> case shiftTyInj (Succ (Succ c)) (TApp (shiftTy Zero (shiftTy Zero h)) (TVar (Succ Zero))) p2 Refl of
                                                                                                                        Refl -> StrengthenSizeSub (Is (TDelayed s mf1 i f)) (Is (TDelayed s mf2 k h)) Refl Refl (SSubDelay kmf10 kmf20 ki0 kk0 kf0 kh0 dle0 dpw0)
sizeSubStrengthenShift sig c g (SubCov s d pre post i j ev) ins (SSubCov ld lk sl ka1 ka2 ki kj pc dev) =
    case lookupVal sig ld of
        Is (MkDecl ks _) -> case shiftSizeSortKind c s of
            Refl -> case lenTysShift c pre of
                Refl -> case lenTysShift c post of
                    Refl -> case shiftAppendTys c pre (i : post) of
                        Refl -> case shiftAppendTys c pre (j : post) of
                            Refl -> case sameLenKindsShift c ks (appendTys pre (i : post)) of
                                Refl -> case shiftTConApp c d (appendTys pre (i : post)) of
                                    Refl -> case shiftTConApp c d (appendTys pre (j : post)) of
                                        Refl -> case kindStrengthenShift sig c g (tConApp d (appendTys pre (i : post))) ins ka1 of
                                            StrengthenKind (Is k1) eq1 ka10 -> case expectKType c k1 eq1 of
                                                Refl -> case kindStrengthenShift sig c g (tConApp d (appendTys pre (j : post))) ins ka2 of
                                                    StrengthenKind (Is k2) eq2 ka20 -> case expectKType c k2 eq2 of
                                                        Refl -> case kindStrengthenShift sig c g i ins ki of
                                                            StrengthenKind (Is kik) eqi ki0 -> case expectKSizeSort c s kik eqi of
                                                                Refl -> case kindStrengthenShift sig c g j ins kj of
                                                                    StrengthenKind (Is kjk) eqj kj0 -> case expectKSizeSort c s kjk eqj of
                                                                        Refl -> case sizeOrdStrengthenShift sig c g ev ins dev of
                                                                            StrengthenSizeOrd (Is w) Refl dev0 -> case w of
                                                                                TSizeLe _ i' j' -> case shiftTyInj c i i' Refl of
                                                                                    Refl -> case shiftTyInj c j j' Refl of
                                                                                        Refl ->
                                                                                            StrengthenSizeSub
                                                                                                (Is (tConApp d (appendTys pre (i : post))))
                                                                                                (Is (tConApp d (appendTys pre (j : post))))
                                                                                                Refl
                                                                                                Refl
                                                                                                (SSubCov ld lk sl ka10 ka20 ki0 kj0 pc dev0)
sizeSubStrengthenShift sig c g (SubContra s d pre post i j ev) ins (SSubContra ld lk sl ka1 ka2 ki kj pc dev) =
    case lookupVal sig ld of
        Is (MkCoDecl ks _) -> case shiftSizeSortKind c s of
            Refl -> case lenTysShift c pre of
                Refl -> case lenTysShift c post of
                    Refl -> case shiftAppendTys c pre (i : post) of
                        Refl -> case shiftAppendTys c pre (j : post) of
                            Refl -> case sameLenKindsShift c ks (appendTys pre (i : post)) of
                                Refl -> case shiftTConApp c d (appendTys pre (i : post)) of
                                    Refl -> case shiftTConApp c d (appendTys pre (j : post)) of
                                        Refl -> case kindStrengthenShift sig c g (tConApp d (appendTys pre (i : post))) ins ka1 of
                                            StrengthenKind (Is k1) eq1 ka10 -> case expectKType c k1 eq1 of
                                                Refl -> case kindStrengthenShift sig c g (tConApp d (appendTys pre (j : post))) ins ka2 of
                                                    StrengthenKind (Is k2) eq2 ka20 -> case expectKType c k2 eq2 of
                                                        Refl -> case kindStrengthenShift sig c g i ins ki of
                                                            StrengthenKind (Is kik) eqi ki0 -> case expectKSizeSort c s kik eqi of
                                                                Refl -> case kindStrengthenShift sig c g j ins kj of
                                                                    StrengthenKind (Is kjk) eqj kj0 -> case expectKSizeSort c s kjk eqj of
                                                                        Refl -> case sizeOrdStrengthenShift sig c g ev ins dev of
                                                                            StrengthenSizeOrd (Is w) Refl dev0 -> case w of
                                                                                TSizeLe _ j' i' -> case shiftTyInj c j j' Refl of
                                                                                    Refl -> case shiftTyInj c i i' Refl of
                                                                                        Refl ->
                                                                                            StrengthenSizeSub
                                                                                                (Is (tConApp d (appendTys pre (i : post))))
                                                                                                (Is (tConApp d (appendTys pre (j : post))))
                                                                                                Refl
                                                                                                Refl
                                                                                                (SSubContra ld lk sl ka10 ka20 ki0 kj0 pc dev0)

-- | Invert @shiftCloseCoSlots c plan :~: allFreshPlan slots@.
shiftCloseCoSlotsAllFreshInv ::
    foreach (c :: Nat) (slots :: List Slot) (plan :: List CloseCoSlot) ->
    shiftCloseCoSlots c plan :~: allFreshPlan slots ->
    plan :~: allFreshPlan slots
shiftCloseCoSlotsAllFreshInv _ [] [] Refl = Refl
shiftCloseCoSlotsAllFreshInv c (_ : ss) (CCSlotFresh : ps) Refl =
    case shiftCloseCoSlotsAllFreshInv c ss ps Refl of Refl -> Refl
shiftCloseCoSlotsAllFreshInv _ (_ : _) (CCSlotClose _ : _) eq = case eq of {}
shiftCloseCoSlotsAllFreshInv _ [] (_ : _) eq = case eq of {}
shiftCloseCoSlotsAllFreshInv _ (_ : _) [] eq = case eq of {}

-- | Unshift the finite-size field equality inside 'CCSFieldClose'.
closeCoSlotsUnshiftEqB ::
    foreach (c :: Nat) (k :: Nat) (pre :: List Ty) (post :: List Ty) (f :: Ty) (tgt :: CloseCoTarget) ->
    substParamsD Zero (dummyArgs k (tyArgs (revTys (appendTys (shiftTys Zero (shiftTys c pre)) (TSizeFin (TVar Zero) : shiftTys Zero (shiftTys c post)))))) f :~: closeCoBodyTy (shiftCloseCoTarget c tgt) ->
    substParamsD Zero (dummyArgs k (tyArgs (revTys (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post))))) f :~: closeCoBodyTy tgt
closeCoSlotsUnshiftEqB c k pre post f tgt eq =
    let env = dummyArgs k (tyArgs (revTys (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post))))
     in case shiftParamsDTy Zero (Succ c) env f of
            Refl -> case shiftDummyArgs (Succ c) k (tyArgs (revTys (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))) of
                Refl -> case shiftTyArgs (Succ c) (revTys (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post))) of
                    Refl -> case shiftRevTys (Succ c) (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)) of
                        Refl -> case shiftAppendTys (Succ c) (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post) of
                            Refl -> case shiftShiftTys (LEZero :: LE Zero c) pre of
                                Refl -> case shiftShiftTys (LEZero :: LE Zero c) post of
                                    Refl -> case shiftCloseCoBodyTy c tgt of
                                        Refl -> shiftTyInj (Succ c) (substParamsD Zero env f) (closeCoBodyTy tgt) eq

-- | Unshift the infinity-size field equality inside 'CCSFieldClose'.
closeCoSlotsUnshiftEqI ::
    foreach (c :: Nat) (k :: Nat) (pre :: List Ty) (post :: List Ty) (f :: Ty) (tgt :: CloseCoTarget) ->
    substParamsD Zero (dummyArgs k (tyArgs (revTys (appendTys (shiftTys c pre) (TSizeInfty : shiftTys c post))))) f :~: closeCoInftyTy (shiftCloseCoTarget c tgt) ->
    substParamsD Zero (dummyArgs k (tyArgs (revTys (appendTys pre (TSizeInfty : post))))) f :~: closeCoInftyTy tgt
closeCoSlotsUnshiftEqI c k pre post f tgt eq =
    let env = dummyArgs k (tyArgs (revTys (appendTys pre (TSizeInfty : post))))
     in case shiftParamsDTy Zero c env f of
            Refl -> case shiftDummyArgs c k (tyArgs (revTys (appendTys pre (TSizeInfty : post)))) of
                Refl -> case shiftTyArgs c (revTys (appendTys pre (TSizeInfty : post))) of
                    Refl -> case shiftRevTys c (appendTys pre (TSizeInfty : post)) of
                        Refl -> case shiftAppendTys c pre (TSizeInfty : post) of
                            Refl -> case shiftCloseCoInftyTy c tgt of
                                Refl -> shiftTyInj c (substParamsD Zero env f) (closeCoInftyTy tgt) eq

-- | Strengthen 'CloseCoSlotsOk' past 'Insert'.
closeCoSlotsOkStrengthenShift ::
    forall en g' x.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (k :: Nat) (pre :: List Ty) (post :: List Ty) (slots :: List Slot) (plan :: List CloseCoSlot) ->
    Insert c en g g' ->
    CloseCoSlotsOk sig g' k x (shiftTys c pre) (shiftTys c post) slots (shiftCloseCoSlots c plan) ->
    CloseCoSlotsOk sig g k x pre post slots plan
closeCoSlotsOkStrengthenShift _ _ _ _ _ _ [] [] _ CCSNil = CCSNil
closeCoSlotsOkStrengthenShift sig c g k pre post (SPrimField _ : slots) (CCSlotFresh : plan) ins (CCSPrim rest) =
    CCSPrim (closeCoSlotsOkStrengthenShift sig c g k pre post slots plan ins rest)
closeCoSlotsOkStrengthenShift sig c g k pre post (SField _ _ : slots) (CCSlotFresh : plan) ins (CCSFieldFresh fbmp fbf frmp frf rest) =
    CCSFieldFresh fbmp fbf frmp frf (closeCoSlotsOkStrengthenShift sig c g (Succ k) pre post slots plan ins rest)
closeCoSlotsOkStrengthenShift sig c g k pre post (SField _ f : slots) (CCSlotClose tgt : plan) ins (CCSFieldClose fbmp fbf frmp okTgt eqB eqI rest) =
    CCSFieldClose
        fbmp
        fbf
        frmp
        (closeCoTargetOkStrengthenShift sig c g tgt ins okTgt)
        (closeCoSlotsUnshiftEqB c k pre post f tgt eqB)
        (closeCoSlotsUnshiftEqI c k pre post f tgt eqI)
        (closeCoSlotsOkStrengthenShift sig c g (Succ k) pre post slots plan ins rest)
closeCoSlotsOkStrengthenShift _ _ _ _ _ _ [] (_ : _) _ ok = case ok of {}
closeCoSlotsOkStrengthenShift _ _ _ _ _ _ (_ : _) [] _ ok = case ok of {}
closeCoSlotsOkStrengthenShift _ _ _ _ _ _ (SEx _ : _) (_ : _) _ ok = case ok of {}
closeCoSlotsOkStrengthenShift _ _ _ _ _ _ (SEq _ _ _ : _) (_ : _) _ ok = case ok of {}
closeCoSlotsOkStrengthenShift _ _ _ _ _ _ (SEqR _ : _) (_ : _) _ ok = case ok of {}
closeCoSlotsOkStrengthenShift _ _ _ _ _ _ (SSizeOrd _ _ _ _ : _) (_ : _) _ ok = case ok of {}
closeCoSlotsOkStrengthenShift _ _ _ _ _ _ (SPrimField _ : _) (CCSlotClose _ : _) _ ok = case ok of {}

-- | Strengthen 'CloseCoConsOk' past 'Insert'.
closeCoConsOkStrengthenShift ::
    forall en g' x.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (pre :: List Ty) (post :: List Ty) (cs :: List Con) (plans :: List (List CloseCoSlot)) ->
    Insert c en g g' ->
    CloseCoConsOk sig g' x (shiftTys c pre) (shiftTys c post) cs (shiftCloseCoPlans c plans) ->
    CloseCoConsOk sig g x pre post cs plans
closeCoConsOkStrengthenShift _ _ _ _ _ [] [] _ CCCNil = CCCNil
closeCoConsOkStrengthenShift sig c g pre post (MkCon slots : cs) (plan : plans) ins ok = case ok of
    CCCConsFresh fs rest -> case shiftCloseCoSlotsAllFreshInv c slots plan Refl of
        Refl -> CCCConsFresh fs (closeCoConsOkStrengthenShift sig c g pre post cs plans ins rest)
    CCCConsFields slotsOk rest ->
        CCCConsFields
            (closeCoSlotsOkStrengthenShift sig c g Zero pre post slots plan ins slotsOk)
            (closeCoConsOkStrengthenShift sig c g pre post cs plans ins rest)
closeCoConsOkStrengthenShift _ _ _ _ _ [] (_ : _) _ ok = case ok of {}
closeCoConsOkStrengthenShift _ _ _ _ _ (_ : _) [] _ ok = case ok of {}

-- | Strengthen 'CloseCoTargetOk' past 'Insert'.
closeCoTargetOkStrengthenShift ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (tgt :: CloseCoTarget) ->
    Insert c en g g' ->
    CloseCoTargetOk sig g' (shiftCloseCoTarget c tgt) ->
    CloseCoTargetOk sig g tgt
closeCoTargetOkStrengthenShift sig c g (CCTCon d pre post plans) ins (CCTOkCon ld lk sl kInf kFin csOk) =
    case lookupVal sig ld of
        Is (MkCoDecl ks cs) -> case lenTysShift c pre of
            Refl -> case lenTysShift c post of
                Refl -> case shiftAppendTys c pre (TSizeInfty : post) of
                    Refl -> case sameLenKindsShift c ks (appendTys pre (TSizeInfty : post)) of
                        Refl -> case shiftTConApp c d (appendTys pre (TSizeInfty : post)) of
                            Refl -> case shiftAppendTys (Succ c) (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post) of
                                Refl -> case shiftShiftTys (LEZero :: LE Zero c) pre of
                                    Refl -> case shiftShiftTys (LEZero :: LE Zero c) post of
                                        Refl -> case shiftTConApp (Succ c) d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)) of
                                            Refl -> case kindStrengthenShift sig c g (tConApp d (appendTys pre (TSizeInfty : post))) ins kInf of
                                                StrengthenKind (Is ki1) eq1 kInf0 -> case expectKType c ki1 eq1 of
                                                    Refl -> case kindStrengthenShift sig (Succ c) (EType (kVal TSize) : g) (tConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post))) (InsS ins) kFin of
                                                        StrengthenKind (Is ki2) eq2 kFin0 -> case expectKType (Succ c) ki2 eq2 of
                                                            Refl -> CCTOkCon ld lk sl kInf0 kFin0 (closeCoConsOkStrengthenShift sig c g pre post cs plans ins csOk)
closeCoTargetOkStrengthenShift sig c g (CCTDelay mf fn) ins (CCTOkDelay kmf kfn) =
    case kindStrengthenShift sig c g mf ins kmf of
        StrengthenKind (Is kmfk) eqmf kmf0 -> case expectKMatch c kmfk eqmf of
            Refl -> case kindStrengthenShift sig c g fn ins kfn of
                StrengthenKind (Is kfk) Refl kfn0 -> case kfk of
                    KFun mf' dom res -> case shiftTyInj c mf mf' Refl of
                        Refl -> case shiftKindInj c (kVal TSize) dom Refl of
                            Refl -> case expectKType (Succ c) res Refl of
                                Refl -> CCTOkDelay kmf0 kfn0
closeCoTargetOkStrengthenShift sig c g (CCTArr _ mf mp a tgt) ins (CCTOkArr kmf kmp ka okTgt) =
    case kindStrengthenShift sig c g mf ins kmf of
        StrengthenKind (Is kmfk) eqmf kmf0 -> case expectKMatch c kmfk eqmf of
            Refl -> case kindStrengthenShift sig c g mp ins kmp of
                StrengthenKind (Is kmpk) eqmp kmp0 -> case expectKMult c kmpk eqmp of
                    Refl -> case kindStrengthenShift sig c g a ins ka of
                        StrengthenKind (Is kak) eqa ka0 -> case expectKType c kak eqa of
                            Refl -> CCTOkArr kmf0 kmp0 ka0 (closeCoTargetOkStrengthenShift sig c g tgt ins okTgt)

-- | Exact shifted-endpoints corollary of 'sizeSubStrengthenShift'.
sizeSubStrengthenShiftEq ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (sc :: SizeSubEv) (a :: Ty) (b :: Ty) ->
    Insert c en g g' ->
    SizeSubHas sig g' (shiftSizeSub c sc) (shiftTy c a) (shiftTy c b) ->
    SizeSubHas sig g sc a b
sizeSubStrengthenShiftEq sig c g sc a b ins d = case sizeSubStrengthenShift sig c g sc ins d of
    StrengthenSizeSub (Is a0) (Is b0) eq1 eq2 d0 -> case shiftTyInj c a a0 eq1 of
        Refl -> case shiftTyInj c b b0 eq2 of
            Refl -> d0

-- | Lemma C.11 part 1 (typing, shifted form): strengthen 'HasType' past 'Insert'.
tyStrengthenShift ::
    forall m en g' a'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (e :: Expr) ->
    Insert c en g g' ->
    HasTypeM m sig g' (shiftE c e) a' ->
    StrengthenTy m sig c g e a'
tyStrengthenShift _ _ _ (EMatch _) _ TyMatch = StrengthenTy (Is TMatchability) Refl TyMatch
tyStrengthenShift _ _ _ EMultOne _ TyMultOne = StrengthenTy (Is TMultiplicity) Refl TyMultOne
tyStrengthenShift _ _ _ EMultMany _ TyMultMany = StrengthenTy (Is TMultiplicity) Refl TyMultMany
tyStrengthenShift sig c g (EMultMul p q) ins (TyMultMul dp dq) =
    case tyStrengthenShift sig c g p ins dp of
        StrengthenTy (Is tp) Refl dp0 -> case tp of
            TMultiplicity ->
                case tyStrengthenShift sig c g q ins dq of
                    StrengthenTy (Is tq) Refl dq0 -> case tq of
                        TMultiplicity -> StrengthenTy (Is TMultiplicity) Refl (TyMultMul dp0 dq0)
tyStrengthenShift _ _ _ ESize0 _ TySize0 = StrengthenTy (Is TSize) Refl TySize0
tyStrengthenShift sig c g (ESizeUp i) ins (TySizeUp di) =
    case tyStrengthenShift sig c g i ins di of
        StrengthenTy (Is ti) Refl di0 -> case ti of
            TSize -> StrengthenTy (Is TSize) Refl (TySizeUp di0)
tyStrengthenShift sig c g (ESizeMax i j) ins (TySizeMax di dj) =
    case tyStrengthenShift sig c g i ins di of
        StrengthenTy (Is ti) Refl di0 -> case ti of
            TSize -> case tyStrengthenShift sig c g j ins dj of
                StrengthenTy (Is tj) Refl dj0 -> case tj of
                    TSize -> StrengthenTy (Is TSize) Refl (TySizeMax di0 dj0)
tyStrengthenShift sig c g (ESizeFin i) ins (TySizeFin di) =
    case tyStrengthenShift sig c g i ins di of
        StrengthenTy (Is ti) Refl di0 -> case ti of
            TSize -> StrengthenTy (Is TExtSize) Refl (TySizeFin di0)
tyStrengthenShift _ _ _ ESizeInfty _ TySizeInfty = StrengthenTy (Is TExtSize) Refl TySizeInfty
tyStrengthenShift _ _ _ (ELit l) _ TyLit = StrengthenTy (Is (TPrim (litType l))) Refl TyLit
tyStrengthenShift _ c g (EVar x) ins (TyVar l) = case lookupStrengthen c g x ins l of
    LookupStr (Is (ETerm a0)) Refl l0 -> StrengthenTy (Is a0) Refl (TyVar l0)
    LookupStr (Is (EType _)) eq _ -> case eq of {}
    LookupStr (Is (ERet _)) eq _ -> case eq of {}
    LookupStr (Is (ECoer _ _)) eq _ -> case eq of {}
    LookupStr (Is (ECoerR _ _)) eq _ -> case eq of {}
    LookupStr (Is (ETypeR _)) eq _ -> case eq of {}
    LookupStr (Is (ESizeOrd _)) eq _ -> case eq of {}
    LookupStr (Is (ESizeSub _ _)) eq _ -> case eq of {}
tyStrengthenShift _ c g (EVar x) ins (TyVarR l) = case lookupStrengthen c g x ins l of
    LookupStr (Is (ERet a0)) Refl l0 -> StrengthenTy (Is a0) Refl (TyVarR l0)
    LookupStr (Is (EType _)) eq _ -> case eq of {}
    LookupStr (Is (ETerm _)) eq _ -> case eq of {}
    LookupStr (Is (ECoer _ _)) eq _ -> case eq of {}
    LookupStr (Is (ECoerR _ _)) eq _ -> case eq of {}
    LookupStr (Is (ETypeR _)) eq _ -> case eq of {}
    LookupStr (Is (ESizeOrd _)) eq _ -> case eq of {}
    LookupStr (Is (ESizeSub _ _)) eq _ -> case eq of {}
tyStrengthenShift _ c g (EVar x) ins (TyVarTR l) = case lookupStrengthen c g x ins l of
    LookupStr (Is (ETypeR a0)) Refl l0 -> StrengthenTy (Is a0) Refl (TyVarTR l0)
    LookupStr (Is (EType _)) eq _ -> case eq of {}
    LookupStr (Is (ETerm _)) eq _ -> case eq of {}
    LookupStr (Is (ERet _)) eq _ -> case eq of {}
    LookupStr (Is (ECoer _ _)) eq _ -> case eq of {}
    LookupStr (Is (ECoerR _ _)) eq _ -> case eq of {}
    LookupStr (Is (ESizeOrd _)) eq _ -> case eq of {}
    LookupStr (Is (ESizeSub _ _)) eq _ -> case eq of {}
tyStrengthenShift sig c g (ELam tm mp a body) ins (TyLam kmp icr ka db fr rt) =
    case kindStrengthenShift sig c g mp ins kmp of
        StrengthenKind (Is kmpk) eqmp kmp0 -> case expectKMult c kmpk eqmp of
            Refl -> case kindStrengthenShift sig c g a ins ka of
                StrengthenKind (Is (KTy KClassSort h1)) Refl ka0 -> case unshiftTy c h1 Refl of
                    Refl -> case h1 of
                        TTypeHead s1 r1 ->
                            case tyStrengthenShift sig (Succ c) (ETerm a : g) body (InsS ins) db of
                                StrengthenTy (Is b) Refl db0 ->
                                    case shiftInstTy Zero c LEZero (coerRepl (CoRefl unitBody)) b of
                                        Refl -> case runtimeStrengthenShift sig c g (lowerTy b) ins rt of
                                            StrengthenRuntime (Is s2) (Is r2) Refl rt0 ->
                                                StrengthenTy
                                                    (Is (TArr tm (TTm (EMatch Unmatchable)) mp (TTypeHead s1 r1) (TTypeHead s2 r2) a (lowerTy b)))
                                                    Refl
                                                    (TyLam kmp0 (isConcreteRepUnshift c r1 icr) ka0 db0 (freshZeroUnshift c b fr) rt0)
                StrengthenKind (Is (KTy (KClassVal _) _)) eqk _ -> case eqk of {}
                StrengthenKind (Is (KFun _ _ _)) eqk _ -> case eqk of {}
                StrengthenKind (Is (KCoFun _ _ _)) eqk _ -> case eqk of {}
tyStrengthenShift sig c g (ELamR tm vis mp a body) ins (TyLamR kmp ka kb db) =
    case kindStrengthenShift sig c g mp ins kmp of
        StrengthenKind (Is kmpk) eqmp kmp0 -> case expectKMult c kmpk eqmp of
            Refl -> case kindStrengthenShift sig c g a ins ka of
                StrengthenKind (Is kak) eqa ka0 -> case expectKType c kak eqa of
                    Refl -> case tyStrengthenShift sig (Succ c) (ERet a : g) body (InsS ins) db of
                        StrengthenTy (Is b) Refl db0 ->
                            case kindStrengthenShift sig (Succ c) (ERet a : g) b (InsS ins) kb of
                                StrengthenKind (Is kbk) eqb kb0 -> case expectKType (Succ c) kbk eqb of
                                    Refl -> case shiftRetFun c tm vis mp a b of
                                        Refl -> StrengthenTy (Is (mkRetFun tm vis mp a b)) Refl (TyLamR kmp0 ka0 kb0 db0)
tyStrengthenShift sig c g (EApp f e) ins (TyApp df de) =
    case tyStrengthenShift sig c g f ins df of
        StrengthenTy (Is tf) Refl df0 -> case tf of
            TArr _ _ _ _ _ a b ->
                case tyStrengthenShift sig c g e ins de of
                    StrengthenTy (Is a') eqa de0 -> case shiftTyInj c a a' eqa of
                        Refl -> StrengthenTy (Is b) Refl (TyApp df0 de0)
tyStrengthenShift sig c g (EApp f e) ins (TyAppR df de) =
    case tyStrengthenShift sig c g f ins df of
        StrengthenTy (Is tf) Refl df0 -> case tf of
            TPi _ _ _ a b ->
                case tyStrengthenShift sig c g e ins de of
                    StrengthenTy (Is a') eqa de0 -> case shiftTyInj c a a' eqa of
                        Refl -> case shiftInstTy Zero c LEZero (termRepl e) b of
                            Refl -> case shiftCohRepl c (CoRefl unitBody) e of
                                Refl -> StrengthenTy (Is (instTm b e)) Refl (TyAppR df0 de0)
tyStrengthenShift sig c g (ETLam tm k body) ins (TyTLam wk kb db) =
    case tyStrengthenShift sig (Succ c) (EType k : g) body (InsS ins) db of
        StrengthenTy (Is b) Refl db0 ->
            case kindStrengthenShift sig (Succ c) (EType k : g) b (InsS ins) kb of
                StrengthenKind (Is kbk) eqb kb0 -> case expectKType (Succ c) kbk eqb of
                    Refl -> StrengthenTy (Is (TAll tm (TTm (EMatch Unmatchable)) k b)) Refl (TyTLam (wfKindStrengthenShift sig c g k ins wk) kb0 db0)
tyStrengthenShift sig c g (ETApp e t) ins (TyTApp de kt) =
    case tyStrengthenShift sig c g e ins de of
        StrengthenTy (Is te) Refl de0 -> case te of
            TAll _ _ k b ->
                case kindStrengthenShift sig c g t ins kt of
                    StrengthenKind (Is k') eqk kt0 -> case shiftKindInj c k k' eqk of
                        Refl -> case shiftInstTy Zero c LEZero (typeRepl t) b of
                            Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t) of
                                Refl -> case shiftUnreflect c t of
                                    Refl -> StrengthenTy (Is (instTy b t)) Refl (TyTApp de0 kt0)
tyStrengthenShift sig c g (ECoLam t1 t2 body) ins (TyCoLam wrk1 wrk2 kt1 kt2 kb db) =
    case kindStrengthenShift sig c g t1 ins kt1 of
        StrengthenKind (Is k1) Refl kt10 ->
            case kindStrengthenShift sig c g t2 ins kt2 of
                StrengthenKind (Is k2) Refl kt20 ->
                    case tyStrengthenShift sig (Succ c) (ECoer t1 t2 : g) body (InsS ins) db of
                        StrengthenTy (Is b) Refl db0 ->
                            case kindStrengthenShift sig (Succ c) (ECoer t1 t2 : g) b (InsS ins) kb of
                                StrengthenKind (Is kbk) eqb kb0 -> case expectKType (Succ c) kbk eqb of
                                    Refl ->
                                        StrengthenTy
                                            (Is (TCoArr k1 k2 t1 t2 b))
                                            Refl
                                            (TyCoLam (wfResultKindStrengthenShift sig c g k1 ins wrk1) (wfResultKindStrengthenShift sig c g k2 ins wrk2) kt10 kt20 kb0 db0)
tyStrengthenShift sig c g (ECoLamR t1 t2 body) ins (TyCoLamR k1 k2 kb db) =
    case kindStrengthenShift sig c g t1 ins k1 of
        StrengthenKind (Is kk1) eq1 k10 -> case expectKType c kk1 eq1 of
            Refl -> case kindStrengthenShift sig c g t2 ins k2 of
                StrengthenKind (Is kk2) eq2 k20 -> case expectKType c kk2 eq2 of
                    Refl -> case tyStrengthenShift sig (Succ c) (ECoerR t1 t2 : g) body (InsS ins) db of
                        StrengthenTy (Is b) Refl db0 ->
                            case kindStrengthenShift sig (Succ c) (ECoerR t1 t2 : g) b (InsS ins) kb of
                                StrengthenKind (Is kbk) eqb kb0 -> case expectKType (Succ c) kbk eqb of
                                    Refl -> StrengthenTy (Is (TCoArrR t1 t2 b)) Refl (TyCoLamR k10 k20 kb0 db0)
tyStrengthenShift sig c g (EPack schema@(TExists _ k b) w e) ins (TyPack ks kw de) =
    case kindStrengthenShift sig c g schema ins ks of
        StrengthenKind (Is kks) eqs ks0 -> case expectKType c kks eqs of
            Refl -> case kindStrengthenShift sig c g w ins kw of
                StrengthenKind (Is kwk) eqw kw0 -> case shiftKindInj c k kwk eqw of
                    Refl -> case shiftInstTy Zero c LEZero (typeRepl w) b of
                        Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect w) of
                            Refl -> case shiftUnreflect c w of
                                Refl -> case tyStrengthenShift sig c g e ins de of
                                    StrengthenTy (Is te) eqe de0 -> case shiftTyInj c (instTy b w) te eqe of
                                        Refl -> StrengthenTy (Is schema) Refl (TyPack ks0 kw0 de0)
tyStrengthenShift sig c g (EUnpack mp schema@(TExists _ k b) p r body) ins (TyUnpack kmp trk ks dp db) =
    case kindStrengthenShift sig c g mp ins kmp of
        StrengthenKind (Is kmpk) eqmp kmp0 -> case expectKMult c kmpk eqmp of
            Refl -> case kindStrengthenShift sig c g schema ins ks of
                StrengthenKind (Is kks) eqs ks0 -> case expectKType c kks eqs of
                    Refl -> case tyStrengthenShift sig c g p ins dp of
                        StrengthenTy (Is tp) eqp dp0 -> case shiftTyInj c schema tp eqp of
                            Refl -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero r) of
                                Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                                    Refl -> case tyStrengthenShift sig (Succ (Succ c)) (ETerm b : EType k : g) body (InsS (InsS ins)) db of
                                        StrengthenTy (Is tb) eqb db0 -> case shiftTyInj (Succ (Succ c)) (shiftTy Zero (shiftTy Zero r)) tb eqb of
                                            Refl -> StrengthenTy (Is r) Refl (TyUnpack kmp0 (typeRetKindUnshift c k trk) ks0 dp0 db0)
tyStrengthenShift sig c g (EPrivateField schema@(TExists _ k b) orig cur) ins (TyPrivateField trk ks dp dq tr) =
    case kindStrengthenShift sig c g schema ins ks of
        StrengthenKind (Is kks) eqs ks0 -> case expectKType c kks eqs of
            Refl -> case tyStrengthenShift sig c g orig ins dp of
                StrengthenTy (Is tp) eqp dp0 -> case shiftTyInj c schema tp eqp of
                    Refl -> case tyStrengthenShift sig c g cur ins dq of
                        StrengthenTy (Is tq) eqq dq0 -> case shiftTyInj c schema tq eqq of
                            Refl -> case shiftWitnessInst c (THidden orig) b of
                                Refl ->
                                    StrengthenTy
                                        (Is (instTy b (THidden orig)))
                                        Refl
                                        (TyPrivateField (typeRetKindUnshift c k trk) ks0 dp0 dq0 (stepsToStrengthenShiftEq sig c g orig cur ins tr))
tyStrengthenShift sig c g (EObservedField schema@(TExists _ _ b) q z) ins (TyObservedField obs dq dz tr) =
    case witnessStrengthenShift sig c g z schema ins obs of
        WitnessStr (Is w) Refl obs0 ->
            case tyStrengthenShift sig c g q ins dq of
                StrengthenTy (Is tq) eqq dq0 -> case shiftTyInj c schema tq eqq of
                    Refl -> case tyStrengthenShift sig c g z ins dz of
                        StrengthenTy (Is tz) eqz dz0 -> case shiftTyInj c schema tz eqz of
                            Refl -> case shiftWitnessInst c w b of
                                Refl -> StrengthenTy (Is (instTy b w)) Refl (TyObservedField obs0 dq0 dz0 (stepsToStrengthenShiftEq sig c g q z ins tr))
tyStrengthenShift sig c g (EObservedCase schema@(TExists f k b) orig cur r arms) ins (TyObservedCase (Is d) (Is ts') ks dp dq tr l ka kr da) =
    case shiftTConSpineInv (Succ c) b (tConSpineConApp d ts') of
        ShiftConSpineInv (Is ts) Refl spB -> case tConSpineSound b spB of
            Refl -> case kindStrengthenShift sig c g (TExists f k (tConApp d ts)) ins ks of
                StrengthenKind (Is kks) eqs ks0 -> case expectKType c kks eqs of
                    Refl -> case tyStrengthenShift sig c g orig ins dp of
                        StrengthenTy (Is tp) eqp dp0 -> case shiftTyInj c (TExists f k (tConApp d ts)) tp eqp of
                            Refl -> case tyStrengthenShift sig c g cur ins dq of
                                StrengthenTy (Is tq) eqq dq0 -> case shiftTyInj c (TExists f k (tConApp d ts)) tq eqq of
                                    Refl -> case algKinds sig l of
                                        Is kinds -> case algConsVal sig l of
                                            Is cs -> case runtimeStrengthenShift sig c g r ins kr of
                                                StrengthenRuntime (Is sr) (Is rr) Refl kr0 ->
                                                    let hr = TTypeHead sr rr
                                                     in case shiftShiftTys (LEZero :: LE Zero (Succ c)) ts of
                                                            Refl -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero hr) of
                                                                Refl -> case shiftShiftTy (LEZero :: LE Zero c) hr of
                                                                    Refl -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero r) of
                                                                        Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                                                                            Refl ->
                                                                                StrengthenTy
                                                                                    (Is r)
                                                                                    Refl
                                                                                    ( TyObservedCase
                                                                                        (Is d)
                                                                                        (Is ts)
                                                                                        ks0
                                                                                        dp0
                                                                                        dq0
                                                                                        (stepsToStrengthenShiftEq sig c g orig cur ins tr)
                                                                                        l
                                                                                        (kargsStrengthenShift sig (Succ c) (EType k : g) ts kinds [] (InsS ins) ka)
                                                                                        kr0
                                                                                        (altsStrengthenShift sig (Succ (Succ c)) (ETerm (tConApp d ts) : EType k : g) TMultMany arms cs (shiftTys Zero ts) (shiftTy Zero (shiftTy Zero hr)) (shiftTy Zero (shiftTy Zero r)) (InsS (InsS ins)) da)
                                                                                    )
tyStrengthenShift sig c g (EUnpackNested schema@(TExists f k1 (TExists h k2 b)) p r arms) ins (TyUnpackNested (Is d) (Is ts') ks dp l ka kr da) =
    case shiftTConSpineInv (Succ (Succ c)) b (tConSpineConApp d ts') of
        ShiftConSpineInv (Is ts) Refl spB -> case tConSpineSound b spB of
            Refl -> case kindStrengthenShift sig c g (TExists f k1 (TExists h k2 (tConApp d ts))) ins ks of
                StrengthenKind (Is kks) eqs ks0 -> case expectKType c kks eqs of
                    Refl -> case tyStrengthenShift sig c g p ins dp of
                        StrengthenTy (Is tp) eqp dp0 -> case shiftTyInj c (TExists f k1 (TExists h k2 (tConApp d ts))) tp eqp of
                            Refl -> case algKinds sig l of
                                Is kinds -> case algConsVal sig l of
                                    Is cs -> case runtimeStrengthenShift sig c g r ins kr of
                                        StrengthenRuntime (Is sr) (Is rr) Refl kr0 ->
                                            let hr = TTypeHead sr rr
                                             in case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero hr) of
                                                    Refl -> case shiftShiftTy (LEZero :: LE Zero c) hr of
                                                        Refl -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero r) of
                                                            Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                                                                Refl ->
                                                                    StrengthenTy
                                                                        (Is r)
                                                                        Refl
                                                                        ( TyUnpackNested
                                                                            (Is d)
                                                                            (Is ts)
                                                                            ks0
                                                                            dp0
                                                                            l
                                                                            (kargsStrengthenShift sig (Succ (Succ c)) (EType k2 : EType k1 : g) ts kinds [] (InsS (InsS ins)) ka)
                                                                            kr0
                                                                            (altsStrengthenShift sig (Succ (Succ c)) (EType k2 : EType k1 : g) TMultMany arms cs ts (shiftTy Zero (shiftTy Zero hr)) (shiftTy Zero (shiftTy Zero r)) (InsS (InsS ins)) da)
                                                                        )
tyStrengthenShift sig c g (EUnpackCase schema@(TExists f k b) p r arms) ins (TyUnpackCase (Is d) (Is ts') ks dp l ka kr da) =
    case shiftTConSpineInv (Succ c) b (tConSpineConApp d ts') of
        ShiftConSpineInv (Is ts) Refl spB -> case tConSpineSound b spB of
            Refl -> case kindStrengthenShift sig c g (TExists f k (tConApp d ts)) ins ks of
                StrengthenKind (Is kks) eqs ks0 -> case expectKType c kks eqs of
                    Refl -> case tyStrengthenShift sig c g p ins dp of
                        StrengthenTy (Is tp) eqp dp0 -> case shiftTyInj c (TExists f k (tConApp d ts)) tp eqp of
                            Refl -> case algKinds sig l of
                                Is kinds -> case algConsVal sig l of
                                    Is cs -> case runtimeStrengthenShift sig c g r ins kr of
                                        StrengthenRuntime (Is sr) (Is rr) Refl kr0 ->
                                            let hr = TTypeHead sr rr
                                             in case shiftShiftTy (LEZero :: LE Zero c) hr of
                                                    Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                                                        Refl ->
                                                            StrengthenTy
                                                                (Is r)
                                                                Refl
                                                                ( TyUnpackCase
                                                                    (Is d)
                                                                    (Is ts)
                                                                    ks0
                                                                    dp0
                                                                    l
                                                                    (kargsStrengthenShift sig (Succ c) (EType k : g) ts kinds [] (InsS ins) ka)
                                                                    kr0
                                                                    (altsStrengthenShift sig (Succ c) (EType k : g) TMultMany arms cs ts (shiftTy Zero hr) (shiftTy Zero r) (InsS ins) da)
                                                                )
tyStrengthenShift sig c g (EUnpackPack mp schema@(TExists flag k b) w payload body) ins (TyUnpackPack kmp (Is r') dp db) =
    case kindStrengthenShift sig c g mp ins kmp of
        StrengthenKind (Is kmpk) eqmp kmp0 -> case expectKMult c kmpk eqmp of
            Refl -> case tyStrengthenShift sig c g (EPack (TExists flag k b) w payload) ins dp of
                StrengthenTy (Is tp) eqp dp0 -> case shiftTyInj c schema tp eqp of
                    Refl -> case tyStrengthenShift sig (Succ (Succ c)) (ETerm b : EType k : g) body (InsS (InsS ins)) db of
                        StrengthenTy (Is b0) eqb db0 -> case shiftTwoSwap c r' b0 eqb of
                            ShiftTwoSwap (Is r0) eqR Refl -> StrengthenTy (Is r0) eqR (TyUnpackPack kmp0 (Is r0) dp0 db0)
tyStrengthenShift sig c g (ECoApp f co) ins (TyCoApp df dco) =
    case tyStrengthenShift sig c g f ins df of
        StrengthenTy (Is tf) Refl df0 -> case tf of
            TCoArr _ _ t1 t2 b ->
                case coStrengthenShift sig c g co ins dco of
                    StrengthenCo (Is t1') (Is t2') eq1 eq2 dco0 ->
                        case shiftTyInj c t1 t1' eq1 of
                            Refl -> case shiftTyInj c t2 t2' eq2 of
                                Refl -> case shiftInstTy Zero c LEZero (coerRepl co) b of
                                    Refl -> StrengthenTy (Is (instCo b co)) Refl (TyCoApp df0 dco0)
tyStrengthenShift sig c g (ECoAppR f co) ins (TyCoAppR df dco) =
    case tyStrengthenShift sig c g f ins df of
        StrengthenTy (Is tf) Refl df0 -> case tf of
            TCoArrR t1 t2 b ->
                case rcoStrengthenShift sig c g co ins dco of
                    StrengthenRCo (Is t1') (Is t2') eq1 eq2 dco0 ->
                        case shiftTyInj c t1 t1' eq1 of
                            Refl -> case shiftTyInj c t2 t2' eq2 of
                                Refl -> case shiftInstTy Zero c LEZero (repRepl co) b of
                                    Refl -> StrengthenTy (Is (instRCo b co)) Refl (TyCoAppR df0 dco0)
tyStrengthenShift sig c g (ECast e co) ins (TyCast de dco rt) =
    case tyStrengthenShift sig c g e ins de of
        StrengthenTy (Is t1) Refl de0 ->
            case coStrengthenShift sig c g co ins dco of
                StrengthenCo (Is t1') (Is t2) eq1 Refl dco0 -> case shiftTyInj c t1 t1' eq1 of
                    Refl -> case runtimeStrengthenShift sig c g t2 ins rt of
                        StrengthenRuntime _ _ _ rt0 -> StrengthenTy (Is t2) Refl (TyCast de0 dco0 rt0)
tyStrengthenShift sig c g (ECastR e rco) ins (TyCastR de drco rt) =
    case tyStrengthenShift sig c g e ins de of
        StrengthenTy (Is t1) Refl de0 ->
            case rcoStrengthenShift sig c g rco ins drco of
                StrengthenRCo (Is t1') (Is t2) eq1 Refl drco0 -> case shiftTyInj c t1 t1' eq1 of
                    Refl -> case runtimeStrengthenShift sig c g t2 ins rt of
                        StrengthenRuntime _ _ _ rt0 -> StrengthenTy (Is t2) Refl (TyCastR de0 drco0 rt0)
tyStrengthenShift sig c g (ESubMult e sc) ins (TySubMult de dsc) =
    case tyStrengthenShift sig c g e ins de of
        StrengthenTy (Is t1) Refl de0 ->
            case subMultStrengthenShift sig c g sc ins dsc of
                StrengthenSubMult (Is t1') (Is t2) eq1 Refl dsc0 -> case shiftTyInj c t1 t1' eq1 of
                    Refl -> StrengthenTy (Is t2) Refl (TySubMult de0 dsc0)
tyStrengthenShift sig c g (ECon d _ ts _ xs kos es) ins (TyCon l lc ka slotsOk) =
    case algKinds sig l of
        Is ks -> case algConsVal sig l of
            Is cs -> case lookupVal cs lc of
                Is (MkCon slots) -> case shiftRevTys c ts of
                    Refl -> case shiftApplyTyArgs c (TCon d) ts of
                        Refl ->
                            StrengthenTy
                                (Is (tConApp d ts))
                                Refl
                                ( TyCon
                                    l
                                    lc
                                    (kargsStrengthenShift sig c g ts ks [] ins ka)
                                    (slotsOkStrengthenShift sig c g slots xs kos es (revTys ts) ins slotsOk)
                                )
tyStrengthenShift sig c g (ECaseMatch e r m u) ins (TyCaseMatch de kr dm du) =
    case tyStrengthenShift sig c g e ins de of
        StrengthenTy (Is te) Refl de0 -> case te of
            TMatchability ->
                case runtimeStrengthenShift sig c g r ins kr of
                    StrengthenRuntime _ _ _ kr0 ->
                        case tyStrengthenShift sig c g m ins dm of
                            StrengthenTy (Is rm) eqm dm0 -> case shiftTyInj c r rm eqm of
                                Refl -> case tyStrengthenShift sig c g u ins du of
                                    StrengthenTy (Is ru) equ du0 -> case shiftTyInj c r ru equ of
                                        Refl -> StrengthenTy (Is r) Refl (TyCaseMatch de0 kr0 dm0 du0)
tyStrengthenShift sig c g (ESolo e) ins (TySolo ka de) = case tyStrengthenShift sig c g e ins de of
    StrengthenTy (Is a) Refl de0 -> case kindStrengthenShift sig c g a ins ka of
        StrengthenKind (Is ak) eq ka0 -> case expectKType c ak eq of
            Refl -> StrengthenTy (Is (TSolo a)) Refl (TySolo ka0 de0)
tyStrengthenShift sig c g (ECaseSolo e arm) ins (TyCaseSolo mult de da kr) = case tyStrengthenShift sig c g e ins de of
    StrengthenTy (Is scrutinee) Refl de0 -> case scrutinee of
        TSolo a -> case tyStrengthenShift sig c g arm ins da of
            StrengthenTy (Is branch) Refl da0 -> case branch of
                TArr ModeP (TTm (EMatch Unmatchable)) q h1 h2 arg r ->
                    case shiftTyInj c typeHeadLifted h1 Refl of
                        Refl -> case shiftTyInj c a arg Refl of
                            Refl -> case runtimeStrengthenShift sig c g r ins kr of
                                StrengthenRuntime (Is sr) (Is rr) eqh kr0 ->
                                    case shiftTyInj c h2 (TTypeHead sr rr) eqh of
                                        Refl -> StrengthenTy (Is r) Refl (TyCaseSolo (soloArmMultUnshift c q mult) de0 da0 kr0)
tyStrengthenShift sig c g (EIntAdd _ a b) ins (TyIntAdd da db) =
    case tyStrengthenShift sig c g a ins da of
        StrengthenTy (Is ta) ea da0 -> case expectTPrim c ta ea of
            Refl -> case tyStrengthenShift sig c g b ins db of
                StrengthenTy (Is tb) eb db0 -> case expectTPrim c tb eb of
                    Refl -> StrengthenTy (Is (TPrim PInt)) Refl (TyIntAdd da0 db0)
tyStrengthenShift sig c g (EPrimOp1 _ op a) ins (TyPrimOp1 da) =
    case tyStrengthenShift sig c g a ins da of
        StrengthenTy (Is ta) ea da0 -> case expectTPrim @(primOp1ArgTy op) c ta ea of
            Refl -> StrengthenTy (Is (TPrim (primOp1ResTy op))) Refl (TyPrimOp1 da0)
tyStrengthenShift sig c g (EPrimOp2 _ op a b) ins (TyPrimOp2 da db) =
    case tyStrengthenShift sig c g a ins da of
        StrengthenTy (Is ta) ea da0 -> case expectTPrim @(primOp2Arg1Ty op) c ta ea of
            Refl -> case tyStrengthenShift sig c g b ins db of
                StrengthenTy (Is tb) eb db0 -> case expectTPrim @(primOp2Arg2Ty op) c tb eb of
                    Refl -> StrengthenTy (Is (TPrim (primOp2ResTy op))) Refl (TyPrimOp2 da0 db0)
tyStrengthenShift sig c g (EUTuple rs ts es) ins (TyUTuple ok) =
    StrengthenTy (Is (TUnboxedTuple rs ts)) Refl (TyUTuple (utupleExprsStrengthenShift sig c g rs ts es ins ok))
tyStrengthenShift sig c g (ECaseUTuple e r arm) ins (TyCaseUTuple de ku kr da) =
    case tyStrengthenShift sig c g e ins de of
        StrengthenTy (Is te) Refl de0 -> case unshiftTy c te Refl of
            Refl -> case te of
                TUnboxedTuple rs ts -> case runtimeStrengthenShift sig c g r ins kr of
                    StrengthenRuntime (Is sr) (Is rr) Refl kr0 ->
                        let hr = TTypeHead sr rr
                         in case shiftUTupleAltTy c rs ts hr r of
                                Refl -> case tyStrengthenShift sig c g arm ins da of
                                    StrengthenTy (Is tarm) eq da0 ->
                                        case shiftTyInj c (utupleAltTy rs ts hr r) tarm eq of
                                            Refl ->
                                                StrengthenTy
                                                    (Is r)
                                                    Refl
                                                    (TyCaseUTuple de0 (kutupleTysStrengthenShift sig c g rs ts ins ku) kr0 da0)
tyStrengthenShift sig c g (EUSum rs ts _ e) ins (TyUSum ku l de) =
    case lookupShiftTyInv c ts l of
        LookupShiftTyInv (Is t) Refl l0 -> case tyStrengthenShift sig c g e ins de of
            StrengthenTy (Is te) eqe de0 -> case shiftTyInj c t te eqe of
                Refl -> StrengthenTy (Is (TUnboxedSum rs ts)) Refl (TyUSum (kutupleTysStrengthenShift sig c g rs ts ins ku) l0 de0)
tyStrengthenShift sig c g (ECaseUSum e r arms) ins (TyCaseUSum de ku kr armsOk) =
    case tyStrengthenShift sig c g e ins de of
        StrengthenTy (Is te) Refl de0 -> case unshiftTy c te Refl of
            Refl -> case te of
                TUnboxedSum rs ts -> case runtimeStrengthenShift sig c g r ins kr of
                    StrengthenRuntime (Is sr) (Is rr) Refl kr0 ->
                        StrengthenTy
                            (Is r)
                            Refl
                            ( TyCaseUSum
                                de0
                                (kutupleTysStrengthenShift sig c g rs ts ins ku)
                                kr0
                                (usumAltsStrengthenShift sig c g rs ts (TTypeHead sr rr) r arms ins armsOk)
                            )
tyStrengthenShift sig c g (ECaseLit e r _ arms def) ins (TyCaseLit de result valid ds df) =
    case tyStrengthenShift sig c g e ins de of
        StrengthenTy (Is te) Refl de0 -> case te of
            TPrim p -> case runtimeStrengthenShift sig c g r ins result of
                StrengthenRuntime _ _ _ result0 ->
                    case shiftShiftTy (LEZero :: LE Zero c) r of
                        Refl -> case tyStrengthenShift sig (Succ c) (ETerm (TPrim p) : g) def (InsS ins) df of
                            StrengthenTy (Is rdef) eqdef df0 -> case shiftTyInj (Succ c) (shiftTy Zero r) rdef eqdef of
                                Refl ->
                                    StrengthenTy
                                        (Is r)
                                        Refl
                                        ( TyCaseLit
                                            de0
                                            result0
                                            valid
                                            (litBranchesStrengthenShift sig (Succ c) (ETerm (TPrim p) : g) arms (shiftTy Zero r) (InsS ins) ds)
                                            df0
                                        )
tyStrengthenShift sig c g (ECase q e r alts) ins (TyCase kq de l@(LookupAlg l' _) ka kr ok) =
    case kindStrengthenShift sig c g q ins kq of
        StrengthenKind (Is kqk) eqq kq0 -> case expectKMult c kqk eqq of
            Refl -> case tyStrengthenShift sig c g e ins de of
                StrengthenTy (Is te) eqe de0 -> case eqe of
                    Refl -> case conPartsKArgs l' (Is (shiftTy c te)) ka of
                        Is2 d ts' -> case shiftTConSpineInv c te (tConSpineConApp d ts') of
                            ShiftConSpineInv (Is ts) Refl spTe -> case tConSpineSound te spTe of
                                Refl -> case algKinds sig l of
                                    Is ks -> case algConsVal sig l of
                                        Is cs -> case runtimeStrengthenShift sig c g r ins kr of
                                            StrengthenRuntime (Is sr) (Is rr) Refl kr0 ->
                                                StrengthenTy
                                                    (Is r)
                                                    Refl
                                                    ( TyCase
                                                        kq0
                                                        de0
                                                        l
                                                        (kargsStrengthenShift sig c g ts ks [] ins ka)
                                                        kr0
                                                        (altsStrengthenShift sig c g q alts cs ts (TTypeHead sr rr) r ins ok)
                                                    )
tyStrengthenShift sig c g (ECaseR q i e co r alts) ins (TyCaseR kq de ki dco l@(LookupAlg l' _) ka kr ok) =
    case kindStrengthenShift sig c g q ins kq of
        StrengthenKind (Is kqk) eqq kq0 -> case expectKMult c kqk eqq of
            Refl -> case tyStrengthenShift sig c g e ins de of
                StrengthenTy (Is te) eqe de0 -> case eqe of
                    Refl -> case conPartsKArgs l' (Is (shiftTy c te)) ka of
                        Is2 d ts' -> case shiftTConSpineInv c te (tConSpineConApp d ts') of
                            ShiftConSpineInv (Is ts) Refl spTe -> case tConSpineSound te spTe of
                                Refl -> case kindStrengthenShift sig c g i ins ki of
                                    StrengthenKind (Is ki0) eqki ki' -> case shiftKindInj c (kVal (tConApp d ts)) ki0 eqki of
                                        Refl -> case shiftReflect c e of
                                            Refl -> case coStrengthenShift sig c g co ins dco of
                                                StrengthenCo (Is ci1) (Is ci2) eqc1 eqc2 dco0 ->
                                                    case shiftTyInj c i ci1 eqc1 of
                                                        Refl -> case shiftTyInj c (reflect e) ci2 eqc2 of
                                                            Refl -> case kindStrengthenShift sig c g r ins kr of
                                                                StrengthenKind (Is kkr) eqr kr0 -> case expectKType c kkr eqr of
                                                                    Refl -> case algKinds sig l of
                                                                        Is ks -> case algConsVal sig l of
                                                                            Is cs ->
                                                                                StrengthenTy
                                                                                    (Is r)
                                                                                    Refl
                                                                                    ( TyCaseR
                                                                                        kq0
                                                                                        de0
                                                                                        ki'
                                                                                        dco0
                                                                                        l
                                                                                        (kargsStrengthenShift sig c g ts ks [] ins ka)
                                                                                        kr0
                                                                                        (altsRStrengthenShift sig c g q alts cs ts i d Zero r ins ok)
                                                                                    )
tyStrengthenShift sig c g (ELet mp a e b) ins (TyLet kmp ka de db fr li) =
    case kindStrengthenShift sig c g mp ins kmp of
        StrengthenKind (Is kmpk) eqmp kmp0 -> case expectKMult c kmpk eqmp of
            Refl -> case kindStrengthenShift sig c g a ins ka of
                StrengthenKind (Is kak) eqa ka0 -> case expectKType c kak eqa of
                    Refl -> case tyStrengthenShift sig c g e ins de of
                        StrengthenTy (Is a') eqa' de0 -> case shiftTyInj c a a' eqa' of
                            Refl -> case tyStrengthenShift sig (Succ c) (ETerm a : g) b (InsS ins) db of
                                StrengthenTy (Is r) Refl db0 ->
                                    case shiftInstTy Zero c LEZero (coerRepl (CoRefl unitBody)) r of
                                        Refl -> StrengthenTy (Is (lowerTy r)) Refl (TyLet kmp0 ka0 de0 db0 (freshZeroUnshift c r fr) (letIndexUnshift c mp b li))
tyStrengthenShift sig c g (EFix a e) ins (TyFix ka de) =
    case kindStrengthenShift sig c g a ins ka of
        StrengthenKind (Is kak) eqa ka0 -> case expectKType c kak eqa of
            Refl -> case shiftShiftTy (LEZero :: LE Zero c) a of
                Refl -> case tyStrengthenShift sig (Succ c) (ETerm a : g) e (InsS ins) de of
                    StrengthenTy (Is a') eqa' de0 -> case shiftTyInj (Succ c) (shiftTy Zero a) a' eqa' of
                        Refl -> StrengthenTy (Is a) Refl (TyFix ka0 de0)
tyStrengthenShift sig c g (EAbsurd r co) ins (TyAbsurd dco ap kr) =
    case coStrengthenShift sig c g co ins dco of
        StrengthenCo (Is t1) (Is t2) Refl Refl dco0 ->
            case runtimeStrengthenShift sig c g r ins kr of
                StrengthenRuntime _ _ _ kr0 -> StrengthenTy (Is r) Refl (TyAbsurd dco0 (apartStrengthen c t1 t2 ap) kr0)
tyStrengthenShift sig c g (ETy t) ins (TyIdxFamily l ka kr) = case t of
    TFam _ args -> case lookupVal sig l of
        Is (MkIdxFamilyDecl ks res _ _) -> case shiftRevTys c args of
            Refl -> case shiftParamsU c (revTys args) res of
                Refl -> case kindStrengthenShift sig c g (substParams (revTys args) res) ins kr of
                    StrengthenKind (Is kkr) eqr kr0 -> case expectKType c kkr eqr of
                        Refl -> StrengthenTy (Is (substParams (revTys args) res)) Refl (TyIdxFamily l (kargsStrengthenShift sig c g args ks [] ins ka) kr0)
tyStrengthenShift sig c g (ETy t) ins (TyRepIndex iri hk) =
    case kindStrengthenShift sig c g t ins hk of
        StrengthenKind (Is (KTy (KClassVal h) a)) Refl hk0 ->
            case shiftTyInj c typeHeadLifted h Refl of
                Refl -> StrengthenTy (Is a) Refl (TyRepIndex (isRepIndexTyUnshift c t iri) hk0)
        StrengthenKind (Is (KTy KClassSort _)) eq _ -> case eq of {}
        StrengthenKind (Is (KFun _ _ _)) eq _ -> case eq of {}
        StrengthenKind (Is (KCoFun _ _ _)) eq _ -> case eq of {}
tyStrengthenShift sig c g (ESizeOrdLam p body) ins (TySizeOrdLam sp kp (Is r) kr db) =
    case kindStrengthenShift sig c g p ins kp of
        StrengthenKind (Is kpk) eqp kp0 -> case expectKZeroBit c kpk eqp of
            Refl -> case tyStrengthenShift sig (Succ c) (ESizeOrd p : g) body (InsS ins) db of
                StrengthenTy (Is r1) eqr db0 -> case shiftOneSwap c r r1 eqr of
                    ShiftOneSwap (Is r0) Refl Refl -> case kindStrengthenShift sig c g r0 ins kr of
                        StrengthenKind (Is krk) eqrk kr0 -> case expectKType c krk eqrk of
                            Refl -> StrengthenTy (Is (TSizeArr p r0)) Refl (TySizeOrdLam (isSizeOrdPredUnshift c p sp) kp0 (Is r0) kr0 db0)
tyStrengthenShift sig c g (ESizeSubLam a b body) ins (TySizeSubLam ka kb (Is r) kr db) =
    case kindStrengthenShift sig c g a ins ka of
        StrengthenKind (Is kak) eqa ka0 -> case expectKType c kak eqa of
            Refl -> case kindStrengthenShift sig c g b ins kb of
                StrengthenKind (Is kbk) eqb kb0 -> case expectKType c kbk eqb of
                    Refl -> case tyStrengthenShift sig (Succ c) (ESizeSub a b : g) body (InsS ins) db of
                        StrengthenTy (Is r1) eqr db0 -> case shiftOneSwap c r r1 eqr of
                            ShiftOneSwap (Is r0) Refl Refl -> case kindStrengthenShift sig c g r0 ins kr of
                                StrengthenKind (Is krk) eqrk kr0 -> case expectKType c krk eqrk of
                                    Refl -> StrengthenTy (Is (TSizeArr (TSizeSub a b) r0)) Refl (TySizeSubLam ka0 kb0 (Is r0) kr0 db0)
tyStrengthenShift sig c g (ESizeOrdApp f ev) ins (TySizeOrdApp df dev) =
    case tyStrengthenShift sig c g f ins df of
        StrengthenTy (Is tf) Refl df0 -> case tf of
            TSizeArr p r -> case sizeOrdStrengthenShift sig c g ev ins dev of
                StrengthenSizeOrd (Is p') eqp dev0 -> case shiftTyInj c p p' eqp of
                    Refl -> StrengthenTy (Is r) Refl (TySizeOrdApp df0 dev0)
tyStrengthenShift sig c g (ESizeSubApp f sc) ins (TySizeSubApp df dsc) =
    case tyStrengthenShift sig c g f ins df of
        StrengthenTy (Is tf) Refl df0 -> case tf of
            TSizeArr (TSizeSub a b) r -> case sizeSubStrengthenShift sig c g sc ins dsc of
                StrengthenSizeSub (Is a') (Is b') eqa eqb dsc0 -> case shiftTyInj c a a' eqa of
                    Refl -> case shiftTyInj c b b' eqb of
                        Refl -> StrengthenTy (Is r) Refl (TySizeSubApp df0 dsc0)
tyStrengthenShift sig c g (EDelay s i f body) ins (TyDelay kmf ki kf db) =
    case kindStrengthenShift sig c g i ins ki of
        StrengthenKind (Is kik) eqi ki0 -> case expectKSizeSort c s kik eqi of
            Refl -> case kindStrengthenShift sig c g f ins kf of
                StrengthenKind (Is kfk) Refl kf0 -> case kfk of
                    KFun mf kdom kres -> case shiftKindInj c (kVal TSize) kdom Refl of
                        Refl -> case expectKType (Succ c) kres Refl of
                            Refl -> case kindStrengthenShift sig c g mf ins kmf of
                                StrengthenKind (Is kmfk) eqmf kmf0 -> case expectKMatch c kmfk eqmf of
                                    Refl -> case tyStrengthenShift sig c g body ins db of
                                        StrengthenTy (Is tbody) Refl db0 -> case tbody of
                                            TAll _ _ k0 b0 -> case shiftKindInj c (kVal TSize) k0 Refl of
                                                Refl -> case shiftShiftTy (LEZero :: LE Zero c) i of
                                                    Refl -> case shiftShiftTy (LEZero :: LE Zero c) f of
                                                        Refl -> case shiftTyInj (Succ c) (TSizeArr (TSizeLt s (TVar Zero) (shiftTy Zero i)) (TApp (shiftTy Zero f) (TVar Zero))) b0 Refl of
                                                            Refl -> StrengthenTy (Is (TDelayed s mf i f)) Refl (TyDelay kmf0 ki0 kf0 db0)
tyStrengthenShift sig c g (EForce j ev d0) ins (TyForce dd kj dev) =
    case tyStrengthenShift sig c g d0 ins dd of
        StrengthenTy (Is td) Refl dd0 -> case td of
            TDelayed s _ i f -> case kindStrengthenShift sig c g j ins kj of
                StrengthenKind (Is kjk) eqj kj0 -> case shiftKindInj c (kVal TSize) kjk eqj of
                    Refl -> case sizeOrdStrengthenShift sig c g ev ins dev of
                        StrengthenSizeOrd (Is p0) Refl dev0 -> case p0 of
                            TSizeLt _ j' i' -> case shiftTyInj c j j' Refl of
                                Refl -> case shiftTyInj c i i' Refl of
                                    Refl -> StrengthenTy (Is (TApp f j)) Refl (TyForce dd0 kj0 dev0)
tyStrengthenShift sig c g (ECoerceSize e sc) ins (TyCoerceSize de dsc) =
    case tyStrengthenShift sig c g e ins de of
        StrengthenTy (Is a) Refl de0 -> case sizeSubStrengthenShift sig c g sc ins dsc of
            StrengthenSizeSub (Is a') (Is b) eqa Refl dsc0 -> case shiftTyInj c a a' eqa of
                Refl -> StrengthenTy (Is b) Refl (TyCoerceSize de0 dsc0)
tyStrengthenShift sig c g (ECloseCo tgt body) ins (TyCloseCo okTgt db) =
    case shiftCloseCoInftyTy c tgt of
        Refl -> case shiftCloseCoBodyTy c tgt of
            Refl -> case tyStrengthenShift sig (Succ c) (EType (kVal TSize) : g) body (InsS ins) db of
                StrengthenTy (Is tb) eqb db0 -> case shiftTyInj (Succ c) (closeCoBodyTy tgt) tb eqb of
                    Refl -> StrengthenTy (Is (closeCoInftyTy tgt)) Refl (TyCloseCo (closeCoTargetOkStrengthenShift sig c g tgt ins okTgt) db0)

-- | Strengthen 'UTupleExprsOkM' past 'Insert'.
utupleExprsStrengthenShift ::
    forall m en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (rs :: List Ty) (ts :: List Ty) (es :: List Expr) ->
    Insert c en g g' ->
    UTupleExprsOkM m sig g' (shiftTys c rs) (shiftTys c ts) (shiftEs c es) ->
    UTupleExprsOkM m sig g rs ts es
utupleExprsStrengthenShift _ _ _ [] [] [] _ UTupleNil = UTupleNil
utupleExprsStrengthenShift sig c g (r : rs) (t : ts) (e : es) ins (UTupleCons kr kt de rest) =
    case kindStrengthenShift sig c g r ins kr of
        StrengthenKind (Is krk) eqr kr0 -> case expectKRep c krk eqr of
            Refl -> case kindStrengthenShift sig c g t ins kt of
                StrengthenKind (Is ktk) eqt kt0 -> case shiftKindInj c (kTypeRep r) ktk eqt of
                    Refl -> case tyStrengthenShift sig c g e ins de of
                        StrengthenTy (Is te) eqe de0 -> case shiftTyInj c t te eqe of
                            Refl -> UTupleCons kr0 kt0 de0 (utupleExprsStrengthenShift sig c g rs ts es ins rest)
utupleExprsStrengthenShift _ _ _ [] [] (_ : _) _ ok = case ok of {}
utupleExprsStrengthenShift _ _ _ [] (_ : _) _ _ ok = case ok of {}
utupleExprsStrengthenShift _ _ _ (_ : _) [] _ _ ok = case ok of {}
utupleExprsStrengthenShift _ _ _ (_ : _) (_ : _) [] _ ok = case ok of {}

-- | Strengthen 'USumAltsOkM' past 'Insert'.
usumAltsStrengthenShift ::
    forall m en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (rs :: List Ty) (ts :: List Ty) (hr :: Ty) (r :: Ty) (arms :: List Expr) ->
    Insert c en g g' ->
    USumAltsOkM m sig g' (shiftTys c rs) (shiftTys c ts) (shiftTy c hr) (shiftTy c r) (shiftEs c arms) ->
    USumAltsOkM m sig g rs ts hr r arms
usumAltsStrengthenShift _ _ _ [] [] _ _ [] _ USumAltsNil = USumAltsNil
usumAltsStrengthenShift sig c g (rep : rs) (t : ts) hr r (arm : arms) ins (USumAltsCons da rest) =
    case tyStrengthenShift sig c g arm ins da of
        StrengthenTy (Is tarm) eq da0 ->
            case shiftTyInj c (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType rep) hr t r) tarm eq of
                Refl -> USumAltsCons da0 (usumAltsStrengthenShift sig c g rs ts hr r arms ins rest)
usumAltsStrengthenShift _ _ _ [] [] _ _ (_ : _) _ ok = case ok of {}
usumAltsStrengthenShift _ _ _ [] (_ : _) _ _ _ _ ok = case ok of {}
usumAltsStrengthenShift _ _ _ (_ : _) [] _ _ _ _ ok = case ok of {}
usumAltsStrengthenShift _ _ _ (_ : _) (_ : _) _ _ [] _ ok = case ok of {}

-- | Strengthen 'AltsOk' past 'Insert'.
altsStrengthenShift ::
    forall m en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (hr :: Ty) (r :: Ty) ->
    Insert c en g g' ->
    AltsOkM m sig g' (shiftTy c q) (shiftEs c alts) cs (shiftTys c ts) (shiftTy c hr) (shiftTy c r) ->
    AltsOkM m sig g q alts cs ts hr r
altsStrengthenShift _ _ _ _ [] [] _ _ _ _ AltsNil = AltsNil
altsStrengthenShift sig c g q (alt : alts) (MkCon slots : cs) ts hr r ins (AltsCons smOk d ds) =
    case shiftRevTys c ts of
        Refl -> case shiftTyArgs c (revTys ts) of
            Refl -> case slotMultsUnshift c q slots (tyArgs (revTys ts)) smOk of
                SlotMultsStr (Is pis) Refl smOk0 -> case shiftGAltTyH c slots pis (revTys ts) hr r of
                    Refl -> case tyStrengthenShift sig c g alt ins d of
                        StrengthenTy (Is talt) eq d0 -> case shiftTyInj c (galtTyH slots pis (tyArgs (revTys ts)) hr r) talt eq of
                            Refl -> AltsCons smOk0 d0 (altsStrengthenShift sig c g q alts cs ts hr r ins ds)
altsStrengthenShift _ _ _ _ (_ : _) [] _ _ _ _ ok = case ok of {}
altsStrengthenShift _ _ _ _ [] (_ : _) _ _ _ _ ok = case ok of {}

-- | Strengthen 'AltsROk' past 'Insert'.
altsRStrengthenShift ::
    forall m en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (i :: Ty) (d :: Nat) (j :: Nat) (r :: Ty) ->
    Insert c en g g' ->
    AltsROkM m sig g' (shiftTy c q) (shiftEs c alts) cs (shiftTys c ts) (shiftTy c i) d j (shiftTy c r) ->
    AltsROkM m sig g q alts cs ts i d j r
altsRStrengthenShift _ _ _ _ [] [] _ _ _ _ _ _ AltsRNil = AltsRNil
altsRStrengthenShift sig c g q (alt : alts) (MkCon slots : cs) ts i d j r ins ok = case ok of
    AltsRCons fo fmOk dAlt ds -> case fieldsMultsVal slots fo of
        Is2 mpis fs -> case shiftRevTys c ts of
            Refl -> case shiftTyArgs c (revTys ts) of
                Refl -> case fieldMultsUnshift c q mpis (tyArgs (revTys ts)) fmOk of
                    FieldMultsStr (Is pis) Refl fmOk0 -> case shiftAltTy @d @j c pis fs (tyArgs (revTys ts)) i ts r [] of
                        Refl -> case tyStrengthenShift sig c g alt ins dAlt of
                            StrengthenTy (Is talt) eq d0 -> case shiftTyInj c (altTy pis fs (tyArgs (revTys ts)) i d j ts r []) talt eq of
                                Refl -> AltsRCons fo fmOk0 d0 (altsRStrengthenShift sig c g q alts cs ts i d (Succ j) r ins ds)
    AltsRConsGadt grs smOk dAlt ds -> case shiftRevTys c ts of
        Refl -> case shiftTyArgs c (revTys ts) of
            Refl -> case slotMultsUnshift c q slots (tyArgs (revTys ts)) smOk of
                SlotMultsStr (Is pis) Refl smOk0 -> case shiftGAltRTy @d @j c slots pis (revTys ts) i ts (slotOrder slots) r [] [] [] of
                    Refl -> case tyStrengthenShift sig c g alt ins dAlt of
                        StrengthenTy (Is talt) eq d0 -> case shiftTyInj c (galtRTy slots pis (tyArgs (revTys ts)) i d j ts (slotOrder slots) r [] [] []) talt eq of
                            Refl -> AltsRConsGadt grs smOk0 d0 (altsRStrengthenShift sig c g q alts cs ts i d (Succ j) r ins ds)
altsRStrengthenShift _ _ _ _ (_ : _) [] _ _ _ _ _ _ ok = case ok of {}
altsRStrengthenShift _ _ _ _ [] (_ : _) _ _ _ _ _ _ ok = case ok of {}

-- | Strengthen 'SlotsOk' past 'Insert' in an arbitrary argument environment.
slotsOkStrengthenShiftEnv ::
    forall m en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) ->
    Insert c en g g' ->
    SlotsOkM m sig g' slots (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) (shiftArgs c env) ->
    SlotsOkM m sig g slots xs kos es env
slotsOkStrengthenShiftEnv _ _ _ [] [] [] [] _ _ SlotsNil = SlotsNil
slotsOkStrengthenShiftEnv sig c g (SEx k : slots) (x : xs) kos es env ins (SlotsEx kx rest) =
    case shiftParamsDK Zero c env k of
        Refl -> case kindStrengthenShift sig c g x ins kx of
            StrengthenKind (Is kx0) eq kx' -> case shiftKindInj c (substParamsKindD Zero env k) kx0 eq of
                Refl -> SlotsEx kx' (slotsOkStrengthenShiftEnv sig c g slots xs kos es (ArgTy x : env) ins rest)
slotsOkStrengthenShiftEnv sig c g (SEq _ _ (MkEqn l rt) : slots) xs (RANom k : kos) es env ins (SlotsEq dk rest) =
    case shiftParamsDTy Zero c env l of
        Refl -> case shiftParamsDTy Zero c env rt of
            Refl -> case coStrengthenShift sig c g k ins dk of
                StrengthenCo (Is l0) (Is rt0) eql eqrt dk0 ->
                    case shiftTyInj c (substParamsD Zero env l) l0 eql of
                        Refl -> case shiftTyInj c (substParamsD Zero env rt) rt0 eqrt of
                            Refl -> SlotsEq dk0 (slotsOkStrengthenShiftEnv sig c g slots xs kos es (ArgCo k : env) ins rest)
slotsOkStrengthenShiftEnv sig c g (SEqR (MkEqn l rt) : slots) xs (RARep k : kos) es env ins (SlotsEqR dk rest) =
    case shiftParamsDTy Zero c env l of
        Refl -> case shiftParamsDTy Zero c env rt of
            Refl -> case rcoStrengthenShift sig c g k ins dk of
                StrengthenRCo (Is l0) (Is rt0) eql eqrt dk0 ->
                    case shiftTyInj c (substParamsD Zero env l) l0 eql of
                        Refl -> case shiftTyInj c (substParamsD Zero env rt) rt0 eqrt of
                            Refl -> SlotsEqR dk0 (slotsOkStrengthenShiftEnv sig c g slots xs kos es env ins rest)
slotsOkStrengthenShiftEnv sig c g (SField _ f : slots) xs kos (e : es) env ins (SlotsField kf de rest) =
    case shiftParamsDTy Zero c env f of
        Refl -> case kindStrengthenShift sig c (relCtx g) (substParamsD Zero env f) (insertRel g ins) kf of
            StrengthenKind (Is kfk) eqkf kf0 -> case expectKType c kfk eqkf of
                Refl -> case shiftReflect c e of
                    Refl -> case tyStrengthenShift sig c g e ins de of
                        StrengthenTy (Is te) eqe de0 -> case shiftTyInj c (substParamsD Zero env f) te eqe of
                            Refl -> SlotsField kf0 de0 (slotsOkStrengthenShiftEnv sig c g slots xs kos es (ArgTy (reflect e) : env) ins rest)
slotsOkStrengthenShiftEnv sig c g (SPrimField p : slots) xs kos (e : es) env ins (SlotsPrim de rest) =
    case tyStrengthenShift sig c g e ins de of
        StrengthenTy (Is te) eqe de0 -> case shiftTyInj c (TPrim p) te eqe of
            Refl -> SlotsPrim de0 (slotsOkStrengthenShiftEnv sig c g slots xs kos es env ins rest)
slotsOkStrengthenShiftEnv sig c g (SSizeOrd rel s l rt : slots) xs (RASizeOrd ev : kos) es env ins (SlotsSizeOrd dev rest) =
    case shiftParamsDTy Zero c env l of
        Refl -> case shiftParamsDTy Zero c env rt of
            Refl -> case shiftSizeOrdPred c rel s (substParamsD Zero env l) (substParamsD Zero env rt) of
                Refl -> case sizeOrdStrengthenShift sig c g ev ins dev of
                    StrengthenSizeOrd (Is p0) eqp dev0 ->
                        case shiftTyInj c (sizeOrdPred rel s (substParamsD Zero env l) (substParamsD Zero env rt)) p0 eqp of
                            Refl -> SlotsSizeOrd dev0 (slotsOkStrengthenShiftEnv sig c g slots xs kos es env ins rest)
slotsOkStrengthenShiftEnv _ _ _ [] (_ : _) _ _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ [] [] (_ : _) _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ [] [] [] (_ : _) _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SEx _ : _) [] _ _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SEq _ _ _ : _) _ [] _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SEq _ _ _ : _) _ (RARep _ : _) _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SEq _ _ _ : _) _ (RAPhant _ _ : _) _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SEq _ _ _ : _) _ (RASizeOrd _ : _) _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SEqR _ : _) _ [] _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SEqR _ : _) _ (RANom _ : _) _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SEqR _ : _) _ (RAPhant _ _ : _) _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SEqR _ : _) _ (RASizeOrd _ : _) _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SSizeOrd _ _ _ _ : _) _ [] _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SSizeOrd _ _ _ _ : _) _ (RANom _ : _) _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SSizeOrd _ _ _ _ : _) _ (RARep _ : _) _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SSizeOrd _ _ _ _ : _) _ (RAPhant _ _ : _) _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SField _ _ : _) _ _ [] _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SPrimField _ : _) _ _ [] _ _ ok = case ok of {}

-- | Strengthen 'SlotsOk' past 'Insert' at a parameter type list.
slotsOkStrengthenShift ::
    forall m en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Ty) ->
    Insert c en g g' ->
    SlotsOkM m sig g' slots (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) (tyArgs (shiftTys c env)) ->
    SlotsOkM m sig g slots xs kos es (tyArgs env)
slotsOkStrengthenShift sig c g slots xs kos es env ins ok = case shiftTyArgs c env of
    Refl -> slotsOkStrengthenShiftEnv sig c g slots xs kos es (tyArgs env) ins ok

-- | Strengthen 'RuntimeType' past 'Insert'.
runtimeStrengthenShift ::
    forall en g' h'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (t :: Ty) ->
    Insert c en g g' ->
    RuntimeType sig g' h' (shiftTy c t) ->
    StrengthenRuntime sig c g t h'
runtimeStrengthenShift sig c g t ins (RuntimeType kr ka) =
    case kindStrengthenShift sig c g t ins ka of
        StrengthenKind (Is (KTy KClassSort h0)) Refl ka0 -> case unshiftTy c h0 Refl of
            Refl -> case h0 of
                TTypeHead s rep -> case kindStrengthenShift sig c g rep ins kr of
                    StrengthenKind (Is krk) eqr kr0 -> case expectKRep c krk eqr of
                        Refl -> StrengthenRuntime (Is s) (Is rep) Refl (RuntimeType kr0 ka0)
        StrengthenKind (Is (KTy (KClassVal _) _)) eq _ -> case eq of {}
        StrengthenKind (Is (KFun _ _ _)) eq _ -> case eq of {}
        StrengthenKind (Is (KCoFun _ _ _)) eq _ -> case eq of {}

-- | Strengthen 'LitBranches' past 'Insert'.
litBranchesStrengthenShift ::
    forall m en g' ks.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (es :: List Expr) (t :: Ty) ->
    Insert c en g g' ->
    LitBranchesM m sig g' ks (shiftEs c es) (shiftTy c t) ->
    LitBranchesM m sig g ks es t
litBranchesStrengthenShift _ _ _ [] _ _ LBNil = LBNil
litBranchesStrengthenShift sig c g (e : es) t ins (LBCons de ds) =
    case tyStrengthenShift sig c g e ins de of
        StrengthenTy (Is te) eq de0 -> case shiftTyInj c t te eq of
            Refl -> LBCons de0 (litBranchesStrengthenShift sig c g es t ins ds)

-- | Exact shifted-kind corollary of 'kindStrengthenShift'.
kindStrengthenShiftEq ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (t :: Ty) (k :: Kind) ->
    Insert c en g g' ->
    HasKind sig g' (shiftTy c t) (shiftKind c k) ->
    HasKind sig g t k
kindStrengthenShiftEq sig c g t k ins hk = case kindStrengthenShift sig c g t ins hk of
    StrengthenKind (Is k0) eq hk0 -> case shiftKindInj c k k0 eq of
        Refl -> hk0

-- | Exact shifted-endpoints corollary of 'coStrengthenShift'.
coStrengthenShiftEq ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (co :: Co) (t1 :: Ty) (t2 :: Ty) ->
    Insert c en g g' ->
    CoHas sig g' (shiftCo c co) (shiftTy c t1) (shiftTy c t2) ->
    CoHas sig g co t1 t2
coStrengthenShiftEq sig c g co t1 t2 ins d = case coStrengthenShift sig c g co ins d of
    StrengthenCo (Is t10) (Is t20) eq1 eq2 d0 -> case shiftTyInj c t1 t10 eq1 of
        Refl -> case shiftTyInj c t2 t20 eq2 of
            Refl -> d0

-- | Exact shifted-endpoints corollary of 'rcoStrengthenShift'.
rcoStrengthenShiftEq ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) ->
    Insert c en g g' ->
    RCoHas sig g' (shiftRCo c rco) (shiftTy c t1) (shiftTy c t2) ->
    RCoHas sig g rco t1 t2
rcoStrengthenShiftEq sig c g rco t1 t2 ins d = case rcoStrengthenShift sig c g rco ins d of
    StrengthenRCo (Is t10) (Is t20) eq1 eq2 d0 -> case shiftTyInj c t1 t10 eq1 of
        Refl -> case shiftTyInj c t2 t20 eq2 of
            Refl -> d0

-- | Exact shifted-type corollary of 'tyStrengthenShift'.
tyStrengthenShiftEq ::
    forall m en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (e :: Expr) (a :: Ty) ->
    Insert c en g g' ->
    HasTypeM m sig g' (shiftE c e) (shiftTy c a) ->
    HasTypeM m sig g e a
tyStrengthenShiftEq sig c g e a ins d = case tyStrengthenShift sig c g e ins d of
    StrengthenTy (Is a0) eq d0 -> case shiftTyInj c a a0 eq of
        Refl -> d0

-- | Strengthen a single 'WfEntry' past 'Insert'.
wfEntryStrengthenShift ::
    forall h g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (en :: Entry) ->
    Insert c h g g' ->
    WfEntry sig g' (shiftEntry c en) ->
    WfEntry sig g en
wfEntryStrengthenShift sig c g (EType k) ins (TypeEntry wk) = TypeEntry (wfKindStrengthenShift sig c g k ins wk)
wfEntryStrengthenShift sig c g (ETerm a) ins (TermEntry (SomeRuntimeType ka)) = case runtimeStrengthenShift sig c g a ins ka of
    StrengthenRuntime _ _ _ ka0 -> TermEntry (SomeRuntimeType ka0)
wfEntryStrengthenShift sig c g (ERet a) ins (RetEntry (SomeRuntimeType ka)) = case runtimeStrengthenShift sig c g a ins ka of
    StrengthenRuntime _ _ _ ka0 -> RetEntry (SomeRuntimeType ka0)
wfEntryStrengthenShift sig c g (ETypeR a) ins (RelevantEntry (SomeRuntimeType ka)) = case runtimeStrengthenShift sig c g a ins ka of
    StrengthenRuntime _ _ _ ka0 -> RelevantEntry (SomeRuntimeType ka0)
wfEntryStrengthenShift sig c g (ECoer a b) ins (NomEntry ka kb) =
    case kindStrengthenShift sig c g a ins ka of
        StrengthenKind _ Refl ka0 -> case kindStrengthenShift sig c g b ins kb of
            StrengthenKind _ Refl kb0 -> NomEntry ka0 kb0
wfEntryStrengthenShift sig c g (ECoerR a b) ins (RepEntry ra rb) =
    case runtimeStrengthenShift sig c g a ins ra of
        StrengthenRuntime (Is s1) (Is r1) Refl ra0 -> case runtimeStrengthenShift sig c g b ins rb of
            StrengthenRuntime (Is s2) (Is r2) eq rb0 -> case shiftTyInj c (TTypeHead s1 r1) (TTypeHead s2 r2) eq of
                Refl -> RepEntry ra0 rb0
wfEntryStrengthenShift sig c g (ESizeOrd p) ins (SizeOrdEntry sp kp) =
    SizeOrdEntry (isSizeOrdPredUnshift c p sp) (kindStrengthenShiftEq sig c g p (kConstraintRep (TRepTuple [])) ins kp)
wfEntryStrengthenShift sig c g (ESizeSub a b) ins (SizeSubEntry ka kb) =
    SizeSubEntry (kindStrengthenShiftEq sig c g a kType ins ka) (kindStrengthenShiftEq sig c g b kType ins kb)

-- | Lemma C.11 part 6: 'WfCtx' strengthens past any 'Insert' (dropping an unused entry).
wfCtxStrengthen ::
    forall h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) ->
    Insert c h g g' ->
    WfCtx sig g' ->
    WfCtx sig g
wfCtxStrengthen _ Zero _ (_ : _) InsZ (ExtendCtx _ wg) = wg
wfCtxStrengthen sig (Succ c) (b : g) (_ : g') (InsS ins) (ExtendCtx wb wg) =
    ExtendCtx (wfEntryStrengthenShift sig c g b ins wb) (wfCtxStrengthen sig c g g' ins wg)

-- | Outcome of freshness-based strengthening of 'WfKind'.
type StrengthenedWfKind :: Sig -> Nat -> List Entry -> Kind -> Type
data StrengthenedWfKind sig c g k where
    StrengthenedWfKind ::
        Is k0 ->
        k :~: shiftKind c k0 ->
        WfKind sig g k0 ->
        StrengthenedWfKind sig c g k

-- | Outcome of freshness-based strengthening of 'HasKind'.
type StrengthenedKind :: Sig -> Nat -> List Entry -> Ty -> Kind -> Type
data StrengthenedKind sig c g t k where
    StrengthenedKind ::
        Is t0 ->
        Is k0 ->
        t :~: shiftTy c t0 ->
        k :~: shiftKind c k0 ->
        HasKind sig g t0 k0 ->
        StrengthenedKind sig c g t k

-- | Outcome of freshness-based strengthening of 'CoHas'.
type StrengthenedCo :: Sig -> Nat -> List Entry -> Co -> Ty -> Ty -> Type
data StrengthenedCo sig c g co t1 t2 where
    StrengthenedCo ::
        Is co0 ->
        Is t10 ->
        Is t20 ->
        co :~: shiftCo c co0 ->
        t1 :~: shiftTy c t10 ->
        t2 :~: shiftTy c t20 ->
        CoHas sig g co0 t10 t20 ->
        StrengthenedCo sig c g co t1 t2

-- | Outcome of freshness-based strengthening of 'RCoHas'.
type StrengthenedRCo :: Sig -> Nat -> List Entry -> RCo -> Ty -> Ty -> Type
data StrengthenedRCo sig c g rco t1 t2 where
    StrengthenedRCo ::
        Is rco0 ->
        Is t10 ->
        Is t20 ->
        rco :~: shiftRCo c rco0 ->
        t1 :~: shiftTy c t10 ->
        t2 :~: shiftTy c t20 ->
        RCoHas sig g rco0 t10 t20 ->
        StrengthenedRCo sig c g rco t1 t2

-- | Outcome of freshness-based strengthening of 'HasType'.
type StrengthenedTy :: EvalMode -> Sig -> Nat -> List Entry -> Expr -> Ty -> Type
data StrengthenedTy m sig c g e a where
    StrengthenedTy ::
        Is e0 ->
        Is a0 ->
        e :~: shiftE c e0 ->
        a :~: shiftTy c a0 ->
        HasTypeM m sig g e0 a0 ->
        StrengthenedTy m sig c g e a

-- | Outcome of freshness-based strengthening of 'Step'.
type StrengthenedStep :: Sig -> Nat -> List Entry -> Expr -> Expr -> Type
data StrengthenedStep sig c g e e' where
    StrengthenedStep ::
        Is e0 ->
        Is e0' ->
        e :~: shiftE c e0 ->
        e' :~: shiftE c e0' ->
        Step sig g e0 e0' ->
        StrengthenedStep sig c g e e'

-- | Outcome of strengthening a 'PackedWitness' past a shift.
type WitnessStr :: Sig -> Nat -> List Entry -> Expr -> Ty -> Ty -> Type
data WitnessStr sig c g terminal schema w' where
    WitnessStr ::
        Is w ->
        w' :~: shiftTy c w ->
        PackedWitness sig g terminal schema w ->
        WitnessStr sig c g terminal schema w'

-- | Outcome of strengthening a single reduction step past a shift.
type StrengthenStep :: Sig -> Nat -> List Entry -> Expr -> Expr -> Type
data StrengthenStep sig c g e e' where
    StrengthenStep ::
        Is e0' ->
        e' :~: shiftE c e0' ->
        Step sig g e e0' ->
        StrengthenStep sig c g e e'

-- | Outcome of strengthening a multi-step reduction trace past a shift.
type StrengthenSteps :: Sig -> Nat -> List Entry -> Expr -> Expr -> Type
data StrengthenSteps sig c g e e' where
    StrengthenSteps ::
        Is e0' ->
        e' :~: shiftE c e0' ->
        StepsTo sig g e e0' ->
        StrengthenSteps sig c g e e'

-- | Witnessed target of a strengthened 'Step'.
type StepFrom :: Sig -> List Entry -> Expr -> Type
data StepFrom sig g e where
    StepFrom :: foreach (e0' :: Expr) -> Step sig g e e0' -> StepFrom sig g e

-- | Witnessed target of a strengthened strict-field reduction.
type FieldStepFrom :: Sig -> List Entry -> List SlotTag -> List Expr -> Type
data FieldStepFrom sig g ord es where
    FieldStepFrom :: foreach (fs0 :: List Expr) -> FieldStep ELit (PrimFieldReduction sig g) ord es fs0 -> FieldStepFrom sig g ord es

-- | Invert @TPrim p :~: shiftTy c u@.
expectTPrim :: forall (p :: PrimTy). foreach (c :: Nat) (u :: Ty) -> TPrim p :~: shiftTy c u -> u :~: TPrim p
expectTPrim c u Refl = case unshiftTy c u Refl of
    Refl -> case u of
        TPrim _ -> Refl

-- | 'IsCloseCoVal' strengthens past a shift.
isCloseCoValUnshift :: foreach (c :: Nat) (tgt :: CloseCoTarget) -> IsCloseCoVal (shiftCloseCoTarget c tgt) -> IsCloseCoVal tgt
isCloseCoValUnshift _ (CCTDelay _ _) ICCVDelay = ICCVDelay
isCloseCoValUnshift _ (CCTArr _ _ _ _ _) ICCVArr = ICCVArr
isCloseCoValUnshift _ (CCTCon _ _ _ _) icv = case icv of {}

-- | Outcome of inverting a 'Lookup' inside @shiftCloseCoPlans c plans@.
type LookupShiftPlansInv :: Nat -> List (List CloseCoSlot) -> Nat -> List CloseCoSlot -> Type
data LookupShiftPlansInv c plans idx plan' where
    LookupShiftPlansInv ::
        Is plan ->
        plan' :~: shiftCloseCoSlots c plan ->
        Lookup plans idx plan ->
        LookupShiftPlansInv c plans idx plan'

-- | Invert a 'Lookup' inside @shiftCloseCoPlans c plans@.
lookupShiftCloseCoPlansInv ::
    forall idx plan'.
    foreach (c :: Nat) (plans :: List (List CloseCoSlot)) ->
    Lookup (shiftCloseCoPlans c plans) idx plan' ->
    LookupShiftPlansInv c plans idx plan'
lookupShiftCloseCoPlansInv _ (p : _) LHere = LookupShiftPlansInv (Is p) Refl LHere
lookupShiftCloseCoPlansInv c (_ : ps) (LThere l) = case lookupShiftCloseCoPlansInv c ps l of
    LookupShiftPlansInv p Refl l0 -> LookupShiftPlansInv p Refl (LThere l0)

-- | Contextual 'Value' strengthens past a shift.
valueStrengthenShift ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (v :: Expr) ->
    Insert c en g g' ->
    Value sig g' (shiftE c v) ->
    Value sig g v
valueStrengthenShift _ _ _ (EMatch _) _ VMatch = VMatch
valueStrengthenShift _ _ _ EMultOne _ VMultOne = VMultOne
valueStrengthenShift _ _ _ EMultMany _ VMultMany = VMultMany
valueStrengthenShift _ _ _ (EMultMul _ _) _ VMultMul = VMultMul
valueStrengthenShift _ _ _ ESize0 _ VSize0 = VSize0
valueStrengthenShift _ _ _ (ESizeUp _) _ VSizeUp = VSizeUp
valueStrengthenShift _ _ _ (ESizeMax _ _) _ VSizeMax = VSizeMax
valueStrengthenShift _ _ _ (ESizeFin _) _ VSizeFin = VSizeFin
valueStrengthenShift _ _ _ ESizeInfty _ VSizeInfty = VSizeInfty
valueStrengthenShift _ _ _ (ELam _ _ _ _) _ VLam = VLam
valueStrengthenShift _ _ _ (ELamR _ _ _ _ _) _ VLamR = VLamR
valueStrengthenShift _ _ _ (ETLam _ _ _) _ VTLam = VTLam
valueStrengthenShift _ _ _ (ECoLam _ _ _) _ VCoLam = VCoLam
valueStrengthenShift _ _ _ (ECoLamR _ _ _) _ VCoLamR = VCoLamR
valueStrengthenShift _ _ _ (ESizeOrdLam _ _) _ VSizeOrdLam = VSizeOrdLam
valueStrengthenShift _ _ _ (ESizeSubLam _ _ _) _ VSizeSubLam = VSizeSubLam
valueStrengthenShift _ _ _ (EDelay _ _ _ _) _ VDelay = VDelay
valueStrengthenShift _ c _ (ECon _ _ _ _ _ _ es) _ (VCon ready) = VCon (readyUnshift c es ready)
valueStrengthenShift _ _ _ (ESolo _) _ VSolo = VSolo
valueStrengthenShift _ _ _ (EUTuple _ _ _) _ VUTuple = VUTuple
valueStrengthenShift _ _ _ (EUSum _ _ _ _) _ VUSum = VUSum
valueStrengthenShift _ _ _ (ECaseSolo _ _) _ v = case v of {}
valueStrengthenShift _ _ _ (ELit _) _ VLit = VLit
valueStrengthenShift sig c g (EPack _ _ payload) ins (VPack vp) = VPack (valueStrengthenShift sig c g payload ins vp)
valueStrengthenShift sig c g (ESubMult v sc) ins (VSubMult eq vv) = case isAtomSubMultShift c sc of
    Refl -> VSubMult eq (valueStrengthenShift sig c g v ins vv)
valueStrengthenShift sig c g (ECoerceSize v sc) ins (VCoerceSize eq vv) = case isAtomSizeSubShift c sc of
    Refl -> VCoerceSize eq (valueStrengthenShift sig c g v ins vv)
valueStrengthenShift sig c g (ECloseCo tgt v) ins (VCloseCo icv vv) =
    VCloseCo (isCloseCoValUnshift c tgt icv) (valueStrengthenShift sig (Succ c) (EType (kVal TSize) : g) v (InsS ins) vv)
valueStrengthenShift sig c g (ECastR body rco) ins (VCastR crv) = VCastR (castRValStrengthenShift sig c g body rco ins crv)
valueStrengthenShift _ _ _ (EVar _) _ val = case val of {}
valueStrengthenShift _ _ _ (EIntAdd _ _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (EPrimOp1 _ _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (EPrimOp2 _ _ _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (ECaseUTuple _ _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (ECaseUSum _ _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (EApp _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (ETApp _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (ECoApp _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (ECoAppR _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (ESizeOrdApp _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (ESizeSubApp _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (EForce _ _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (ECast _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (ECase _ _ _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (ECaseR _ _ _ _ _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (ECaseMatch _ _ _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (ECaseLit _ _ _ _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (EUnpack _ _ _ _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (EPrivateField _ _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (EObservedCase _ _ _ _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (EObservedField _ _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (EUnpackNested _ _ _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (EUnpackCase _ _ _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (EUnpackPack _ _ _ _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (ELet _ _ _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (EFix _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (EAbsurd _ _) _ val = case val of {}
valueStrengthenShift _ _ _ (ETy _) _ val = case val of {}

-- | Contextual 'CastRValue' strengthens past a shift.
castRValStrengthenShift ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (v :: Expr) (rco :: RCo) ->
    Insert c en g g' ->
    CastRValue sig g' (shiftE c v) (shiftRCo c rco) ->
    CastRValue sig g v rco
castRValStrengthenShift sig c g v rco ins crv = case crv of
    CRVLam lv -> CRVLam (lamValueUnshift c v lv)
    CRVMatch -> case unshiftE c v Refl of Refl -> CRVMatch
    CRVMultOne -> case unshiftE c v Refl of Refl -> CRVMultOne
    CRVMultMany -> case unshiftE c v Refl of Refl -> CRVMultMany
    CRVMultMul -> case unshiftE c v Refl of Refl -> CRVMultMul
    CRVSize0 -> case unshiftE c v Refl of Refl -> CRVSize0
    CRVSizeUp -> case unshiftE c v Refl of Refl -> CRVSizeUp
    CRVSizeMax -> case unshiftE c v Refl of Refl -> CRVSizeMax
    CRVSizeFin -> case unshiftE c v Refl of Refl -> CRVSizeFin
    CRVSizeInfty -> case unshiftE c v Refl of Refl -> CRVSizeInfty
    CRVDelay -> case unshiftE c v Refl of Refl -> CRVDelay
    CRVSolo -> case unshiftE c v Refl of Refl -> CRVSolo
    CRVUTuple -> case unshiftE c v Refl of Refl -> CRVUTuple
    CRVUSum -> case unshiftE c v Refl of Refl -> CRVUSum
    CRVLit -> case unshiftE c v Refl of Refl -> CRVLit
    CRVPack vp -> case unshiftE c v Refl of
        Refl -> case v of
            EPack _ _ payload -> CRVPack (valueStrengthenShift sig c g payload ins vp)
    CRVSubMult eq vv -> case unshiftE c v Refl of
        Refl -> case v of
            ESubMult v0 sc -> case isAtomSubMultShift c sc of
                Refl -> CRVSubMult eq (valueStrengthenShift sig c g v0 ins vv)
    CRVCoerceSize eq vv -> case unshiftE c v Refl of
        Refl -> case v of
            ECoerceSize v0 sc -> case isAtomSizeSubShift c sc of
                Refl -> CRVCoerceSize eq (valueStrengthenShift sig c g v0 ins vv)
    CRVCloseCo icv vv -> case unshiftE c v Refl of
        Refl -> case v of
            ECloseCo tgt v0 ->
                CRVCloseCo (isCloseCoValUnshift c tgt icv) (valueStrengthenShift sig (Succ c) (EType (kVal TSize) : g) v0 (InsS ins) vv)
    CRVNew ready neq drco eq -> case unshiftE c v Refl of
        Refl -> case v of
            ECon _ _ _ _ _ _ es -> case rcoStrengthenShift sig c g rco ins drco of
                StrengthenRCo _ (Is u20) _ Refl drco0 ->
                    case shiftTConSpineInv c u20 eq of
                        ShiftConSpineInv _ Refl eq0 -> CRVNew (readyUnshift c es ready) neq drco0 eq0
    CRVCast ready drco eq -> case unshiftE c v Refl of
        Refl -> case v of
            ECon _ _ _ _ _ _ es -> case rcoStrengthenShift sig c g rco ins drco of
                StrengthenRCo _ (Is u20) _ Refl drco0 -> CRVCast (readyUnshift c es ready) drco0 (shiftTConSpineCastInv c u20 eq)

-- | Strengthen a contextual 'PackedWitness' past a shift.
witnessStrengthenShift ::
    forall en g' w'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (terminal :: Expr) (schema :: Ty) ->
    Insert c en g g' ->
    PackedWitness sig g' (shiftE c terminal) (shiftTy c schema) w' ->
    WitnessStr sig c g terminal schema w'
witnessStrengthenShift sig c g terminal schema ins obs = case obs of
    BareWitness v -> case unshiftE c terminal Refl of
        Refl -> case terminal of
            EPack s0 w e -> case shiftTyInj c s0 schema Refl of
                Refl -> WitnessStr (Is w) Refl (BareWitness (valueStrengthenShift sig c g e ins v))
    CastWitness v tags -> case unshiftE c terminal Refl of
        Refl -> case unshiftTy c schema Refl of
            Refl -> case terminal of
                ECastR (EPack (TExists f k1 b1) w e) co -> case schema of
                    TExists _ k2 _ ->
                        let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) (EPack (TExists f k1 b1) w e) co
                         in case shiftPackWitness c k2 w marker of
                                Refl -> WitnessStr (Is (adjustPackWitness k2 w marker)) Refl (CastWitness (valueStrengthenShift sig c g e ins v) (sameKindTagUnshift c k1 k2 tags))

-- | Strengthen a strict-field reduction step past a shift.
fieldStrengthenShift ::
    forall en g' ord fs'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (es :: List Expr) ->
    Insert c en g g' ->
    FieldStep ELit (PrimFieldReduction sig g') ord (shiftEs c es) fs' ->
    FieldStepFrom sig g ord es
fieldStrengthenShift sig c g [] ins fs = case fs of
    FieldPastErased tag rest -> case fieldStrengthenShift sig c g [] ins rest of
        FieldStepFrom fs0 rest0 -> FieldStepFrom fs0 (FieldPastErased tag rest0)
fieldStrengthenShift sig c g (e : es) ins fs = case fs of
    FieldPastErased tag rest -> case fieldStrengthenShift sig c g (e : es) ins rest of
        FieldStepFrom fs0 rest0 -> FieldStepFrom fs0 (FieldPastErased tag rest0)
    FieldPastLazy tag rest -> case fieldStrengthenShift sig c g es ins rest of
        FieldStepFrom fs0 rest0 -> FieldStepFrom (e : fs0) (FieldPastLazy tag rest0)
    FieldPastPrim rest -> case unshiftE c e Refl of
        Refl -> case e of
            ELit l -> case fieldStrengthenShift sig c g es ins rest of
                FieldStepFrom fs0 rest0 -> FieldStepFrom (ELit l : fs0) (FieldPastPrim rest0)
    FieldHere (FieldReduces st) -> case stepStrengthenCore sig c g e ins st of
        StepFrom e0' st0 -> FieldStepFrom (e0' : es) (FieldHere (FieldReduces st0))
    FieldHere (FieldDropsCast drco) -> case unshiftE c e Refl of
        Refl -> case e of
            ECastR (ELit l) rco -> case rcoStrengthenShift sig c g rco ins drco of
                StrengthenRCo (Is u10) (Is u20) eq1 eq2 drco0 ->
                    case expectTPrim c u10 eq1 of
                        Refl -> case expectTPrim c u20 eq2 of
                            Refl -> FieldStepFrom (ELit l : es) (FieldHere (FieldDropsCast drco0))

-- | Core structural strengthening of a contextual 'Step'.
stepStrengthenCore ::
    forall en g' e'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (e :: Expr) ->
    Insert c en g g' ->
    Step sig g' (shiftE c e) e' ->
    StepFrom sig g e
stepStrengthenCore sig c g e ins st = case st of
    SConField fs -> case unshiftE c e Refl of
        Refl -> case e of
            ECon d i ts ord xs kos es -> case fieldStrengthenShift sig c g es ins fs of
                FieldStepFrom fs0 fs' -> StepFrom (ECon d i ts ord xs kos fs0) (SConField fs')
    SBeta -> case unshiftE c e Refl of
        Refl -> case e of
            EApp (ELam _ _ _ b) a -> StepFrom (substE Zero (termRepl a) b) SBeta
    SBetaR -> case unshiftE c e Refl of
        Refl -> case e of
            EApp (ELamR _ _ _ _ b) a -> StepFrom (substE Zero (termRepl a) b) SBetaR
    STBeta -> case unshiftE c e Refl of
        Refl -> case e of
            ETApp (ETLam _ _ b) t -> StepFrom (substE Zero (typeRepl t) b) STBeta
    SCoBeta -> case unshiftE c e Refl of
        Refl -> case e of
            ECoApp (ECoLam _ _ b) co -> StepFrom (substE Zero (coerRepl co) b) SCoBeta
    SCoBetaR -> case unshiftE c e Refl of
        Refl -> case e of
            ECoAppR (ECoLamR _ _ b) co -> StepFrom (substE Zero (repRepl co) b) SCoBetaR
    SAppL st1 -> case unshiftE c e Refl of
        Refl -> case e of
            EApp f a -> case stepStrengthenCore sig c g f ins st1 of
                StepFrom f0 st0 -> StepFrom (EApp f0 a) (SAppL st0)
    STAppL st1 -> case unshiftE c e Refl of
        Refl -> case e of
            ETApp e0 t -> case stepStrengthenCore sig c g e0 ins st1 of
                StepFrom e1 st0 -> StepFrom (ETApp e1 t) (STAppL st0)
    SCoAppL st1 -> case unshiftE c e Refl of
        Refl -> case e of
            ECoApp f co -> case stepStrengthenCore sig c g f ins st1 of
                StepFrom f0 st0 -> StepFrom (ECoApp f0 co) (SCoAppL st0)
    SCoAppLR st1 -> case unshiftE c e Refl of
        Refl -> case e of
            ECoAppR f co -> case stepStrengthenCore sig c g f ins st1 of
                StepFrom f0 st0 -> StepFrom (ECoAppR f0 co) (SCoAppLR st0)
    SUnpack trk -> case unshiftE c e Refl of
        Refl -> case e of
            EUnpack _ schema@(TExists _ k _) orig _ b ->
                StepFrom (openPackBody (THidden orig) (EPrivateField schema orig orig) b) (SUnpack (typeRetKindUnshift c k trk))
    SSuspendScrut st1 -> case unshiftE c e Refl of
        Refl -> case e of
            EPrivateField schema orig cur -> case stepStrengthenCore sig c g cur ins st1 of
                StepFrom q st0 -> StepFrom (EPrivateField schema orig q) (SSuspendScrut st0)
    SSuspendPack trk v -> case unshiftE c e Refl of
        Refl -> case e of
            EPrivateField (TExists _ k b) orig cur@(EPack _ w field) ->
                StepFrom
                    (ECastR field (RCoReplay (instTy b w) (instTy b (THidden orig)) orig cur))
                    (SSuspendPack (typeRetKindUnshift c k trk) (valueStrengthenShift sig c g field ins v))
    SSuspendCast trk v tags -> case unshiftE c e Refl of
        Refl -> case e of
            EPrivateField (TExists _ k b) orig cur@(ECastR (EPack (TExists f k1 b1) w field) co) ->
                case pushedParts f k1 b1 k b w field co of
                    Is2 w2 e2 ->
                        StepFrom
                            (ECastR e2 (RCoReplay (instTy b w2) (instTy b (THidden orig)) orig cur))
                            (SSuspendCast (typeRetKindUnshift c k trk) (valueStrengthenShift sig c g field ins v) (sameKindTagUnshift c k1 k tags))
    SObservedScrut st1 -> case unshiftE c e Refl of
        Refl -> case e of
            EObservedCase schema orig cur r arms -> case stepStrengthenCore sig c g cur ins st1 of
                StepFrom q st0 -> StepFrom (EObservedCase schema orig q r arms) (SObservedScrut st0)
    SObservedPack v -> case unshiftE c e Refl of
        Refl -> case e of
            EObservedCase schema orig cur@(EPack _ w field) r arms ->
                StepFrom (ECase TMultMany field r (openPackArms w (EObservedField schema orig cur) arms)) (SObservedPack (valueStrengthenShift sig c g field ins v))
    SObservedCast v tags -> case unshiftE c e Refl of
        Refl -> case e of
            EObservedCase schema@(TExists _ k2 b2) orig cur@(ECastR (EPack (TExists f k1 b1) w field) co) r arms ->
                case pushedParts f k1 b1 k2 b2 w field co of
                    Is2 w2 e2 ->
                        StepFrom
                            (ECase TMultMany e2 r (openPackArms w2 (EObservedField schema orig cur) arms))
                            (SObservedCast (valueStrengthenShift sig c g field ins v) (sameKindTagUnshift c k1 k2 tags))
    SObservedFieldScrut st1 -> case unshiftE c e Refl of
        Refl -> case e of
            EObservedField schema cur end -> case stepStrengthenCore sig c g cur ins st1 of
                StepFrom q st0 -> StepFrom (EObservedField schema q end) (SObservedFieldScrut st0)
    SObservedFieldPack v -> case unshiftE c e Refl of
        Refl -> case e of
            EObservedField _ (EPack _ _ field) _ -> StepFrom field (SObservedFieldPack (valueStrengthenShift sig c g field ins v))
    SObservedFieldCast v tags -> case unshiftE c e Refl of
        Refl -> case e of
            EObservedField (TExists _ k2 b2) (ECastR (EPack (TExists f k1 b1) w field) co) _ ->
                case pushedParts f k1 b1 k2 b2 w field co of
                    Is2 _ e2 -> StepFrom e2 (SObservedFieldCast (valueStrengthenShift sig c g field ins v) (sameKindTagUnshift c k1 k2 tags))
    SNestedScrut st1 -> case unshiftE c e Refl of
        Refl -> case e of
            EUnpackNested schema p r arms -> case stepStrengthenCore sig c g p ins st1 of
                StepFrom p0 st0 -> StepFrom (EUnpackNested schema p0 r arms) (SNestedScrut st0)
    SNestedPack v -> case unshiftE c e Refl of
        Refl -> case e of
            EUnpackNested (TExists _ _ inner) (EPack _ w field) r arms ->
                StepFrom
                    (EUnpackCase (instTy inner w) field r (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms))
                    (SNestedPack (valueStrengthenShift sig c g field ins v))
    SNestedCast v tags -> case unshiftE c e Refl of
        Refl -> case e of
            EUnpackNested (TExists _ k2 b2) (ECastR (EPack (TExists f k1 b1) w field) co) r arms ->
                case pushedParts f k1 b1 k2 b2 w field co of
                    Is2 w2 e2 ->
                        StepFrom
                            (EUnpackCase (instTy b2 w2) e2 r (substEs (Succ Zero) (shiftRepl Zero (typeRepl w2)) arms))
                            (SNestedCast (valueStrengthenShift sig c g field ins v) (sameKindTagUnshift c k1 k2 tags))
    SOpenCaseScrut st1 -> case unshiftE c e Refl of
        Refl -> case e of
            EUnpackCase schema p r arms -> case stepStrengthenCore sig c g p ins st1 of
                StepFrom p0 st0 -> StepFrom (EUnpackCase schema p0 r arms) (SOpenCaseScrut st0)
    SOpenCasePack v -> case unshiftE c e Refl of
        Refl -> case e of
            EUnpackCase _ (EPack _ w field) r arms ->
                StepFrom (ECase TMultMany field r (substEs Zero (typeRepl w) arms)) (SOpenCasePack (valueStrengthenShift sig c g field ins v))
    SOpenCaseCast v tags -> case unshiftE c e Refl of
        Refl -> case e of
            EUnpackCase (TExists _ k2 b2) (ECastR (EPack (TExists f k1 b1) w field) co) r arms ->
                case pushedParts f k1 b1 k2 b2 w field co of
                    Is2 w2 e2 ->
                        StepFrom
                            (ECase TMultMany e2 r (substEs Zero (typeRepl w2) arms))
                            (SOpenCaseCast (valueStrengthenShift sig c g field ins v) (sameKindTagUnshift c k1 k2 tags))
    SUnpackPack -> case unshiftE c e Refl of
        Refl -> case e of
            EUnpackPack _ _ w p b -> StepFrom (openPackBody w p b) SUnpackPack
    SPackCong st1 -> case unshiftE c e Refl of
        Refl -> case e of
            EPack schema w payload -> case stepStrengthenCore sig c g payload ins st1 of
                StepFrom e0 st0 -> StepFrom (EPack schema w e0) (SPackCong st0)
    SSubMultRefl -> case unshiftE c e Refl of
        Refl -> case e of
            ESubMult e0 (SMCoRefl _) -> StepFrom e0 SSubMultRefl
    SSubMultTrans -> case unshiftE c e Refl of
        Refl -> case e of
            ESubMult e0 (SMCoTrans c1 c2) -> StepFrom (ESubMult (ESubMult e0 c1) c2) SSubMultTrans
    SSubMultCong eq st1 -> case unshiftE c e Refl of
        Refl -> case e of
            ESubMult e0 sc -> case isAtomSubMultShift c sc of
                Refl -> case stepStrengthenCore sig c g e0 ins st1 of
                    StepFrom e1 st0 -> StepFrom (ESubMult e1 sc) (SSubMultCong eq st0)
    SSubMultAppOne vv -> case unshiftE c e Refl of
        Refl -> case e of
            EApp (ESubMult v (SMCoOne _ _ _ _ _ _ _)) a ->
                StepFrom (EApp v a) (SSubMultAppOne (valueStrengthenShift sig c g v ins vv))
    SSubMultAppArr vv -> case unshiftE c e Refl of
        Refl -> case e of
            EApp (ESubMult v (SMCoArr _ _ _ _ _ sc1 sc2)) a ->
                StepFrom (ESubMult (EApp v (ESubMult a sc1)) sc2) (SSubMultAppArr (valueStrengthenShift sig c g v ins vv))
    SSubMultTApp vv -> case unshiftE c e Refl of
        Refl -> case e of
            ETApp (ESubMult v (SMCoAll _ _ _ sc)) t ->
                StepFrom (ESubMult (ETApp v t) (substSubMultCo Zero (typeRepl t) sc)) (SSubMultTApp (valueStrengthenShift sig c g v ins vv))
    SSubMultAppPi vv -> case unshiftE c e Refl of
        Refl -> case e of
            EApp (ESubMult v (SMCoPi _ _ _ _ sc)) a ->
                StepFrom (ESubMult (EApp v a) (substSubMultCo Zero (termRepl a) sc)) (SSubMultAppPi (valueStrengthenShift sig c g v ins vv))
    SCastCong eq st1 -> case unshiftE c e Refl of
        Refl -> case e of
            ECast e0 co -> case isCastShift c e0 of
                Refl -> case stepStrengthenCore sig c g e0 ins st1 of
                    StepFrom e1 st0 -> StepFrom (ECast e1 co) (SCastCong eq st0)
    SCastLam lv -> case unshiftE c e Refl of
        Refl -> case e of
            ECast v co -> StepFrom (ECastR v (RCoSub co)) (SCastLam (lamValueUnshift c v lv))
    SCastMatch -> case unshiftE c e Refl of
        Refl -> case e of
            ECast (EMatch m) co -> StepFrom (ECastR (EMatch m) (RCoSub co)) SCastMatch
    SCastMultOne -> case unshiftE c e Refl of
        Refl -> case e of
            ECast EMultOne co -> StepFrom (ECastR EMultOne (RCoSub co)) SCastMultOne
    SCastMultMany -> case unshiftE c e Refl of
        Refl -> case e of
            ECast EMultMany co -> StepFrom (ECastR EMultMany (RCoSub co)) SCastMultMany
    SCastMultMul -> case unshiftE c e Refl of
        Refl -> case e of
            ECast (EMultMul p q) co -> StepFrom (ECastR (EMultMul p q) (RCoSub co)) SCastMultMul
    SCastLit -> case unshiftE c e Refl of
        Refl -> case e of
            ECast (ELit l) co -> StepFrom (ECastR (ELit l) (RCoSub co)) SCastLit
    SCastPack vp -> case unshiftE c e Refl of
        Refl -> case e of
            ECast (EPack schema w payload) co ->
                StepFrom (ECastR (EPack schema w payload) (RCoSub co)) (SCastPack (valueStrengthenShift sig c g payload ins vp))
    SCastSubMult eq vv -> case unshiftE c e Refl of
        Refl -> case e of
            ECast (ESubMult v sc) co -> case isAtomSubMultShift c sc of
                Refl -> StepFrom (ECastR (ESubMult v sc) (RCoSub co)) (SCastSubMult eq (valueStrengthenShift sig c g v ins vv))
    SCastCon ready dco eq -> case unshiftE c e Refl of
        Refl -> case e of
            ECast (ECon d j ts ord xs kos es) co -> case coStrengthenShift sig c g co ins dco of
                StrengthenCo _ (Is u20) _ Refl dco0 ->
                    StepFrom (ECastR (ECon d j ts ord xs kos es) (RCoSub co)) (SCastCon (readyUnshift c es ready) dco0 (shiftTConSpineCastInv c u20 eq))
    SCastTrans -> case unshiftE c e Refl of
        Refl -> case e of
            ECast (ECast v c1) c2 ->
                StepFrom (ECast v (CoTrans c1 c2)) SCastTrans
    SCastNomR -> case unshiftE c e Refl of
        Refl -> case e of
            ECast (ECastR v rco) co ->
                StepFrom (ECastR v (RCoTrans rco (RCoSub co))) SCastNomR
    SPush ld@(LookupAlg ld' alg) lc ready dco eq -> case unshiftE c e Refl of
        Refl -> case e of
            ECast (ECon d j _ _ xs kos es) co -> case alg of
                AlgInd -> case lookupVal sig ld' of
                    Is (MkDecl ks cs) -> case lookupVal cs lc of
                        Is (MkCon slots) -> case coStrengthenShift sig c g co ins dco of
                            StrengthenCo _ (Is u20) _ Refl dco0 -> case shiftTConSpineInv c u20 eq of
                                ShiftConSpineInv (Is ts20) Refl eq0 ->
                                    let c0 = kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero
                                     in StepFrom
                                            (ECon d j ts20 (slotOrder slots) (kpushXs slots c0 xs kos es) (kpushKos slots c0 xs kos es) (kpushEs slots c0 xs kos es))
                                            (SPush ld lc (readyUnshift c es ready) dco0 eq0)
                AlgCo -> case lookupVal sig ld' of
                    Is (MkCoDecl ks cs) -> case lookupVal cs lc of
                        Is (MkCon slots) -> case coStrengthenShift sig c g co ins dco of
                            StrengthenCo _ (Is u20) _ Refl dco0 -> case shiftTConSpineInv c u20 eq of
                                ShiftConSpineInv (Is ts20) Refl eq0 ->
                                    let c0 = kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero
                                     in StepFrom
                                            (ECon d j ts20 (slotOrder slots) (kpushXs slots c0 xs kos es) (kpushKos slots c0 xs kos es) (kpushEs slots c0 xs kos es))
                                            (SPush ld lc (readyUnshift c es ready) dco0 eq0)
    SCastRCong eq st1 -> case unshiftE c e Refl of
        Refl -> case e of
            ECastR e0 rco -> case isCastShift c e0 of
                Refl -> case stepStrengthenCore sig c g e0 ins st1 of
                    StepFrom e1 st0 -> StepFrom (ECastR e1 rco) (SCastRCong eq st0)
    SCastRNom -> case unshiftE c e Refl of
        Refl -> case e of
            ECastR (ECast v c1) r2 ->
                StepFrom (ECastR v (RCoTrans (RCoSub c1) r2)) SCastRNom
    SCastRTrans -> case unshiftE c e Refl of
        Refl -> case e of
            ECastR (ECastR v r1) r2 ->
                StepFrom (ECastR v (RCoTrans r1 r2)) SCastRTrans
    SPushRCon ready drco eq -> case unshiftE c e Refl of
        Refl -> case e of
            ECastR (ECon d j _ ord xs kos es) rco -> case rcoStrengthenShift sig c g rco ins drco of
                StrengthenRCo _ (Is u20) _ Refl drco0 -> case shiftTConSpineInv c u20 eq of
                    ShiftConSpineInv (Is ts20) Refl eq0 ->
                        StepFrom
                            (ECon d j ts20 ord (pushXsOrdR ord j rco xs Zero xs kos es) (pushKosOrdR ord j rco xs Zero kos es kos es) (pushEsOrdR ord j rco xs Zero kos es kos es))
                            (SPushRCon (readyUnshift c es ready) drco0 eq0)
    SPushRApp -> case unshiftE c e Refl of
        Refl -> case e of
            EApp (ECastR (ELam tm mp a b) rco) x ->
                StepFrom (ECastR (EApp (ELam tm mp a b) (ECastR x (RCoSym (RCoFunDom rco)))) (RCoFunInst rco x)) SPushRApp
    SPushRAppR -> case unshiftE c e Refl of
        Refl -> case e of
            EApp (ECastR (ELamR tm vis mp a b) rco) x ->
                StepFrom (ECastR (EApp (ELamR tm vis mp a b) (ECastR x (RCoSym (RCoFunDom rco)))) (RCoFunInst rco x)) SPushRAppR
    SPushRAppSM fsm vv -> case unshiftE c e Refl of
        Refl -> case e of
            EApp (ECastR (ESubMult v sc) rco) x ->
                StepFrom
                    (ECastR (EApp (ESubMult v sc) (ECastR x (RCoSym (RCoFunDom rco)))) (RCoFunInst rco x))
                    (SPushRAppSM (funSubMultUnshift c sc fsm) (valueStrengthenShift sig c g v ins vv))
    SPushRTAppK drco -> case unshiftE c e Refl of
        Refl -> case e of
            ETApp (ECastR (ETLam tm (KTy (KClassVal h1) a) b) rco) t -> case rcoStrengthenShift sig c g rco ins drco of
                StrengthenRCo (Is u10) (Is u20) eq1 eq2 drco0 -> case eq1 of
                    Refl -> case unshiftTy c u10 Refl of
                        Refl -> case u10 of
                            TAll _ _ (KTy (KClassVal h10) a0) _ -> case shiftTyInj c h1 h10 Refl of
                                Refl -> case shiftTyInj c a a0 Refl of
                                    Refl -> case eq2 of
                                        Refl -> case unshiftTy c u20 Refl of
                                            Refl -> case u20 of
                                                TAll _ _ (KTy (KClassVal _) _) _ ->
                                                    StepFrom (ECastR (ETApp (ETLam tm (KTy (KClassVal h1) a) b) (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom rco)))))) (RCoInstK rco t)) (SPushRTAppK drco0)
    SPushRTAppArr shk drco -> case unshiftE c e Refl of
        Refl -> case e of
            ETApp (ECastR (ETLam tm k1 b) rco) t -> case rcoStrengthenShift sig c g rco ins drco of
                StrengthenRCo (Is u10) (Is u20) eq1 eq2 drco0 -> case eq1 of
                    Refl -> case unshiftTy c u10 Refl of
                        Refl -> case u10 of
                            TAll _ _ k10 _ -> case shiftKindInj c k1 k10 Refl of
                                Refl -> case eq2 of
                                    Refl -> case unshiftTy c u20 Refl of
                                        Refl -> case u20 of
                                            TAll _ _ k20 _ ->
                                                StepFrom
                                                    (ECastR (ETApp (ETLam tm k1 b) (TCast t (KCoSym (KCoAllDom rco)))) (RCoInstArr rco t))
                                                    (SPushRTAppArr (sameHigherKindUnshift c k1 k20 shk) drco0)
    SPushRTAppKSM vv drco -> case unshiftE c e Refl of
        Refl -> case e of
            ETApp (ECastR (ESubMult v (SMCoAll tm mf (KTy (KClassVal h1) a) sc)) rco) t -> case rcoStrengthenShift sig c g rco ins drco of
                StrengthenRCo (Is u10) (Is u20) eq1 eq2 drco0 -> case eq1 of
                    Refl -> case unshiftTy c u10 Refl of
                        Refl -> case u10 of
                            TAll _ _ (KTy (KClassVal h10) a0) _ -> case shiftTyInj c h1 h10 Refl of
                                Refl -> case shiftTyInj c a a0 Refl of
                                    Refl -> case eq2 of
                                        Refl -> case unshiftTy c u20 Refl of
                                            Refl -> case u20 of
                                                TAll _ _ (KTy (KClassVal _) _) _ ->
                                                    StepFrom
                                                        (ECastR (ETApp (ESubMult v (SMCoAll tm mf (KTy (KClassVal h1) a) sc)) (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom rco)))))) (RCoInstK rco t))
                                                        (SPushRTAppKSM (valueStrengthenShift sig c g v ins vv) drco0)
    SPushRTAppArrSM vv shk drco -> case unshiftE c e Refl of
        Refl -> case e of
            ETApp (ECastR (ESubMult v (SMCoAll tm mf k1 sc)) rco) t -> case rcoStrengthenShift sig c g rco ins drco of
                StrengthenRCo (Is u10) (Is u20) eq1 eq2 drco0 -> case eq1 of
                    Refl -> case unshiftTy c u10 Refl of
                        Refl -> case u10 of
                            TAll _ _ k10 _ -> case shiftKindInj c k1 k10 Refl of
                                Refl -> case eq2 of
                                    Refl -> case unshiftTy c u20 Refl of
                                        Refl -> case u20 of
                                            TAll _ _ k20 _ ->
                                                StepFrom
                                                    (ECastR (ETApp (ESubMult v (SMCoAll tm mf k1 sc)) (TCast t (KCoSym (KCoAllDom rco)))) (RCoInstArr rco t))
                                                    (SPushRTAppArrSM (valueStrengthenShift sig c g v ins vv) (sameHigherKindUnshift c k1 k20 shk) drco0)
    SPushRCoApp -> case unshiftE c e Refl of
        Refl -> case e of
            ECoApp (ECastR (ECoLam t1 t2 b) rco) co ->
                StepFrom (ECastR (ECoApp (ECoLam t1 t2 b) (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco))))) (RCoCoInst rco co)) SPushRCoApp
    SPushRCoAppR -> case unshiftE c e Refl of
        Refl -> case e of
            ECoAppR (ECastR (ECoLamR t1 t2 b) rco) co ->
                StepFrom (ECastR (ECoAppR (ECoLamR t1 t2 b) (RCoTrans (RCoRCoArrL rco) (RCoTrans co (RCoSym (RCoRCoArrR rco))))) (RCoRCoInst rco co)) SPushRCoAppR
    SCase ready l -> case unshiftE c e Refl of
        Refl -> case e of
            ECase _ (ECon _ _ _ ord xs kos es) _ alts -> case lookupShiftEInv c alts l of
                LookupShiftEInv (Is alt) Refl l0 -> StepFrom (applyOrd ord alt xs kos es) (SCase (readyUnshift c es ready) l0)
    SCaseMatchScrut st1 -> case unshiftE c e Refl of
        Refl -> case e of
            ECaseMatch scrut r m u -> case stepStrengthenCore sig c g scrut ins st1 of
                StepFrom s0 st0 -> StepFrom (ECaseMatch s0 r m u) (SCaseMatchScrut st0)
    SCaseMatchM -> case unshiftE c e Refl of
        Refl -> case e of
            ECaseMatch (EMatch Matchable) _ m _ -> StepFrom m SCaseMatchM
    SCaseMatchU -> case unshiftE c e Refl of
        Refl -> case e of
            ECaseMatch (EMatch Unmatchable) _ _ u -> StepFrom u SCaseMatchU
    SCaseMatchCastM -> case unshiftE c e Refl of
        Refl -> case e of
            ECaseMatch (ECastR (EMatch Matchable) _) _ m _ -> StepFrom m SCaseMatchCastM
    SCaseMatchCastU -> case unshiftE c e Refl of
        Refl -> case e of
            ECaseMatch (ECastR (EMatch Unmatchable) _) _ _ u -> StepFrom u SCaseMatchCastU
    SCastSolo -> case unshiftE c e Refl of
        Refl -> case e of ECast (ESolo field) co -> StepFrom (ECastR (ESolo field) (RCoSub co)) SCastSolo
    SCastUTuple -> case unshiftE c e Refl of
        Refl -> case e of ECast (EUTuple rs ts es) co -> StepFrom (ECastR (EUTuple rs ts es) (RCoSub co)) SCastUTuple
    SCastUSum -> case unshiftE c e Refl of
        Refl -> case e of ECast (EUSum rs ts i payload) co -> StepFrom (ECastR (EUSum rs ts i payload) (RCoSub co)) SCastUSum
    SCaseSolo -> case unshiftE c e Refl of
        Refl -> case e of ECaseSolo (ESolo field) arm -> StepFrom (EApp arm field) SCaseSolo
    SCaseSoloScrut s -> case unshiftE c e Refl of
        Refl -> case e of
            ECaseSolo producer arm -> case stepStrengthenCore sig c g producer ins s of
                StepFrom p s0 -> StepFrom (ECaseSolo p arm) (SCaseSoloScrut s0)
    SCaseSoloCast d -> case unshiftE c e Refl of
        Refl -> case e of
            ECaseSolo (ECastR (ESolo field) r) arm -> case rcoStrengthenShift sig c g r ins d of
                StrengthenRCo (Is t1) (Is t2) Refl Refl d0 -> case t1 of
                    TSolo _ -> case t2 of
                        TSolo _ -> StepFrom (EApp arm (ECastR field (RCoSoloField r))) (SCaseSoloCast d0)
    SIntAddLeft (FieldReduces s) -> case unshiftE c e Refl of
        Refl -> case e of
            EIntAdd w a b -> case stepStrengthenCore sig c g a ins s of
                StepFrom a0 s0 -> StepFrom (EIntAdd w a0 b) (SIntAddLeft (FieldReduces s0))
    SIntAddLeft (FieldDropsCast d) -> case unshiftE c e Refl of
        Refl -> case e of
            EIntAdd w (ECastR (ELit l) r) b -> case rcoStrengthenShift sig c g r ins d of
                StrengthenRCo (Is u1) (Is u2) eq1 eq2 d0 -> case expectTPrim c u1 eq1 of
                    Refl -> case expectTPrim c u2 eq2 of
                        Refl -> StepFrom (EIntAdd w (ELit l) b) (SIntAddLeft (FieldDropsCast d0))
    SIntAddRight (FieldReduces s) -> case unshiftE c e Refl of
        Refl -> case e of
            EIntAdd w (ELit (LInt a)) b -> case stepStrengthenCore sig c g b ins s of
                StepFrom b0 s0 -> StepFrom (EIntAdd w (ELit (LInt a)) b0) (SIntAddRight (FieldReduces s0))
    SIntAddRight (FieldDropsCast d) -> case unshiftE c e Refl of
        Refl -> case e of
            EIntAdd w (ELit (LInt a)) (ECastR (ELit l) r) -> case rcoStrengthenShift sig c g r ins d of
                StrengthenRCo (Is u1) (Is u2) eq1 eq2 d0 -> case expectTPrim c u1 eq1 of
                    Refl -> case expectTPrim c u2 eq2 of
                        Refl -> StepFrom (EIntAdd w (ELit (LInt a)) (ELit l)) (SIntAddRight (FieldDropsCast d0))
    SIntAddValues -> case unshiftE c e Refl of
        Refl -> case e of
            EIntAdd w (ELit (LInt a)) (ELit (LInt b)) -> StepFrom (ELit (LInt (addMachineInt w a b))) SIntAddValues
    SPrimOp1Arg (FieldReduces s) -> case unshiftE c e Refl of
        Refl -> case e of
            EPrimOp1 w op a -> case stepStrengthenCore sig c g a ins s of
                StepFrom a0 s0 -> StepFrom (EPrimOp1 w op a0) (SPrimOp1Arg (FieldReduces s0))
    SPrimOp1Arg (FieldDropsCast d) -> case unshiftE c e Refl of
        Refl -> case e of
            EPrimOp1 w op (ECastR (ELit l) r) -> case rcoStrengthenShift sig c g r ins d of
                StrengthenRCo (Is u1) (Is u2) eq1 eq2 d0 -> case expectTPrim c u1 eq1 of
                    Refl -> case expectTPrim c u2 eq2 of
                        Refl -> StepFrom (EPrimOp1 w op (ELit l)) (SPrimOp1Arg (FieldDropsCast d0))
    SPrimOp1Val eq -> case unshiftE c e Refl of
        Refl -> case e of
            EPrimOp1 w op (ELit l) -> case evalPrimOp1Lit w op l of
                Just res -> case eq of Refl -> StepFrom (ELit res) (SPrimOp1Val Refl)
                Nothing -> case eq of {}
    SPrimOp2Left (FieldReduces s) -> case unshiftE c e Refl of
        Refl -> case e of
            EPrimOp2 w op a b -> case stepStrengthenCore sig c g a ins s of
                StepFrom a0 s0 -> StepFrom (EPrimOp2 w op a0 b) (SPrimOp2Left (FieldReduces s0))
    SPrimOp2Left (FieldDropsCast d) -> case unshiftE c e Refl of
        Refl -> case e of
            EPrimOp2 w op (ECastR (ELit l) r) b -> case rcoStrengthenShift sig c g r ins d of
                StrengthenRCo (Is u1) (Is u2) eq1 eq2 d0 -> case expectTPrim c u1 eq1 of
                    Refl -> case expectTPrim c u2 eq2 of
                        Refl -> StepFrom (EPrimOp2 w op (ELit l) b) (SPrimOp2Left (FieldDropsCast d0))
    SPrimOp2Right (FieldReduces s) -> case unshiftE c e Refl of
        Refl -> case e of
            EPrimOp2 w op (ELit l) b -> case stepStrengthenCore sig c g b ins s of
                StepFrom b0 s0 -> StepFrom (EPrimOp2 w op (ELit l) b0) (SPrimOp2Right (FieldReduces s0))
    SPrimOp2Right (FieldDropsCast d) -> case unshiftE c e Refl of
        Refl -> case e of
            EPrimOp2 w op (ELit l1) (ECastR (ELit l2) r) -> case rcoStrengthenShift sig c g r ins d of
                StrengthenRCo (Is u1) (Is u2) eq1 eq2 d0 -> case expectTPrim c u1 eq1 of
                    Refl -> case expectTPrim c u2 eq2 of
                        Refl -> StepFrom (EPrimOp2 w op (ELit l1) (ELit l2)) (SPrimOp2Right (FieldDropsCast d0))
    SPrimOp2Val eq -> case unshiftE c e Refl of
        Refl -> case e of
            EPrimOp2 w op (ELit l1) (ELit l2) -> case evalPrimOp2Lit w op l1 l2 of
                Just res -> case eq of Refl -> StepFrom (ELit res) (SPrimOp2Val Refl)
                Nothing -> case eq of {}
    SCaseUTupleScrut s -> case unshiftE c e Refl of
        Refl -> case e of
            ECaseUTuple scrut r arm -> case stepStrengthenCore sig c g scrut ins s of
                StepFrom scrut0 s0 -> StepFrom (ECaseUTuple scrut0 r arm) (SCaseUTupleScrut s0)
    SCaseUTuple -> case unshiftE c e Refl of
        Refl -> case e of
            ECaseUTuple (EUTuple _ _ es) _ arm -> StepFrom (applyArgs arm es) SCaseUTuple
    SCaseUTupleCast drco sl -> case unshiftE c e Refl of
        Refl -> case e of
            ECaseUTuple (ECastR (EUTuple rs1 ts1 es) rco) _ arm -> case rcoStrengthenShift sig c g rco ins drco of
                StrengthenRCo (Is u10) (Is u20) Refl Refl drco0 -> case unshiftTy c u10 Refl of
                    Refl -> case u10 of
                        TUnboxedTuple rs10 ts10 -> case shiftTysInj c rs1 rs10 Refl of
                            Refl -> case shiftTysInj c ts1 ts10 Refl of
                                Refl -> case unshiftTy c u20 Refl of
                                    Refl -> case u20 of
                                        TUnboxedTuple _ ts20 ->
                                            StepFrom
                                                (applyArgs arm (castUTupleElems Zero rco es))
                                                (SCaseUTupleCast drco0 (sameLenTysUnshift c ts10 ts20 sl))
    SCaseUSumScrut s -> case unshiftE c e Refl of
        Refl -> case e of
            ECaseUSum scrut r arms -> case stepStrengthenCore sig c g scrut ins s of
                StepFrom scrut0 s0 -> StepFrom (ECaseUSum scrut0 r arms) (SCaseUSumScrut s0)
    SCaseUSum l -> case unshiftE c e Refl of
        Refl -> case e of
            ECaseUSum (EUSum _ _ _ payload) _ arms -> case lookupShiftEInv c arms l of
                LookupShiftEInv (Is arm) Refl l0 -> StepFrom (EApp arm payload) (SCaseUSum l0)
    SCaseUSumCast drco l -> case unshiftE c e Refl of
        Refl -> case e of
            ECaseUSum (ECastR (EUSum rs1 ts1 i payload) rco) _ arms -> case rcoStrengthenShift sig c g rco ins drco of
                StrengthenRCo (Is u10) (Is u20) Refl Refl drco0 -> case unshiftTy c u10 Refl of
                    Refl -> case u10 of
                        TUnboxedSum rs10 ts10 -> case shiftTysInj c rs1 rs10 Refl of
                            Refl -> case shiftTysInj c ts1 ts10 Refl of
                                Refl -> case unshiftTy c u20 Refl of
                                    Refl -> case u20 of
                                        TUnboxedSum _ _ -> case lookupShiftEInv c arms l of
                                            LookupShiftEInv (Is arm) Refl l0 ->
                                                StepFrom (EApp arm (ECastR payload (RCoUSumElem i rco))) (SCaseUSumCast drco0 l0)
    SCaseLitScrut st1 -> case unshiftE c e Refl of
        Refl -> case e of
            ECaseLit a r ks arms def -> case stepStrengthenCore sig c g a ins st1 of
                StepFrom a0 st0 -> StepFrom (ECaseLit a0 r ks arms def) (SCaseLitScrut st0)
    SLitCase -> case unshiftE c e Refl of
        Refl -> case e of
            ECaseLit (ELit l) _ ks arms def -> StepFrom (substE Zero (termRepl (ELit l)) (branchAt (findLit l ks) arms def)) SLitCase
    SLitCaseCast drco -> case unshiftE c e Refl of
        Refl -> case e of
            ECaseLit (ECastR (ELit l) rco) _ ks arms def -> case rcoStrengthenShift sig c g rco ins drco of
                StrengthenRCo (Is u10) (Is u20) eq1 eq2 drco0 ->
                    case expectTPrim c u10 eq1 of
                        Refl -> case expectTPrim c u20 eq2 of
                            Refl -> StepFrom (substE Zero (termRepl (ELit l)) (branchAt (findLit l ks) arms def)) (SLitCaseCast drco0)
    SCaseScrut st1 -> case unshiftE c e Refl of
        Refl -> case e of
            ECase q e0 r alts -> case stepStrengthenCore sig c g e0 ins st1 of
                StepFrom e1 st0 -> StepFrom (ECase q e1 r alts) (SCaseScrut st0)
    SCaseR ready l -> case unshiftE c e Refl of
        Refl -> case e of
            ECaseR _ _ (ECon _ _ _ ord xs kos es) co _ alts -> case lookupShiftEInv c alts l of
                LookupShiftEInv (Is alt) Refl l0 -> StepFrom (ECoApp (applyOrd ord alt xs kos es) co) (SCaseR (readyUnshift c es ready) l0)
    SCaseRScrut st1 -> case unshiftE c e Refl of
        Refl -> case e of
            ECaseR q i e0 co r alts -> case stepStrengthenCore sig c g e0 ins st1 of
                StepFrom e1 st0 -> StepFrom (ECaseR q i e1 (CoTrans co (CoStep e0 e1)) r alts) (SCaseRScrut st0)
    SLet -> case unshiftE c e Refl of
        Refl -> case e of
            ELet _ _ a b -> StepFrom (substE Zero (termRepl a) b) SLet
    SFix -> case unshiftE c e Refl of
        Refl -> case e of
            EFix t e0 -> StepFrom (substE Zero (termRepl (EFix t e0)) e0) SFix
    SCastSize0 -> case unshiftE c e Refl of
        Refl -> case e of
            ECast ESize0 co -> StepFrom (ECastR ESize0 (RCoSub co)) SCastSize0
    SCastSizeUp -> case unshiftE c e Refl of
        Refl -> case e of
            ECast (ESizeUp i) co -> StepFrom (ECastR (ESizeUp i) (RCoSub co)) SCastSizeUp
    SCastSizeMax -> case unshiftE c e Refl of
        Refl -> case e of
            ECast (ESizeMax i j) co -> StepFrom (ECastR (ESizeMax i j) (RCoSub co)) SCastSizeMax
    SCastSizeFin -> case unshiftE c e Refl of
        Refl -> case e of
            ECast (ESizeFin i) co -> StepFrom (ECastR (ESizeFin i) (RCoSub co)) SCastSizeFin
    SCastSizeInfty -> case unshiftE c e Refl of
        Refl -> case e of
            ECast ESizeInfty co -> StepFrom (ECastR ESizeInfty (RCoSub co)) SCastSizeInfty
    SCastDelay -> case unshiftE c e Refl of
        Refl -> case e of
            ECast (EDelay s i f b) co -> StepFrom (ECastR (EDelay s i f b) (RCoSub co)) SCastDelay
    SCastCoerceSize eq vv -> case unshiftE c e Refl of
        Refl -> case e of
            ECast (ECoerceSize v sc) co -> case isAtomSizeSubShift c sc of
                Refl -> StepFrom (ECastR (ECoerceSize v sc) (RCoSub co)) (SCastCoerceSize eq (valueStrengthenShift sig c g v ins vv))
    SCastCloseCo icv vv -> case unshiftE c e Refl of
        Refl -> case e of
            ECast (ECloseCo tgt v) co ->
                StepFrom
                    (ECastR (ECloseCo tgt v) (RCoSub co))
                    (SCastCloseCo (isCloseCoValUnshift c tgt icv) (valueStrengthenShift sig (Succ c) (EType (kVal TSize) : g) v (InsS ins) vv))
    SSizeOrdBeta -> case unshiftE c e Refl of
        Refl -> case e of
            ESizeOrdApp (ESizeOrdLam _ b) ev -> StepFrom (substE Zero (sizeOrdRepl ev) b) SSizeOrdBeta
    SSizeSubBeta -> case unshiftE c e Refl of
        Refl -> case e of
            ESizeSubApp (ESizeSubLam _ _ b) sc -> StepFrom (substE Zero (sizeSubRepl sc) b) SSizeSubBeta
    SSizeOrdAppL st1 -> case unshiftE c e Refl of
        Refl -> case e of
            ESizeOrdApp f ev -> case stepStrengthenCore sig c g f ins st1 of
                StepFrom f0 st0 -> StepFrom (ESizeOrdApp f0 ev) (SSizeOrdAppL st0)
    SSizeSubAppL st1 -> case unshiftE c e Refl of
        Refl -> case e of
            ESizeSubApp f sc -> case stepStrengthenCore sig c g f ins st1 of
                StepFrom f0 st0 -> StepFrom (ESizeSubApp f0 sc) (SSizeSubAppL st0)
    SForceCong st1 -> case unshiftE c e Refl of
        Refl -> case e of
            EForce j ev d0 -> case stepStrengthenCore sig c g d0 ins st1 of
                StepFrom d1 st0 -> StepFrom (EForce j ev d1) (SForceCong st0)
    SForceBeta -> case unshiftE c e Refl of
        Refl -> case e of
            EForce j ev (EDelay _ _ _ body) -> StepFrom (ESizeOrdApp (ETApp body j) ev) SForceBeta
    SForceSubDelay vv -> case unshiftE c e Refl of
        Refl -> case e of
            EForce j ev (ECoerceSize v (SubDelay s _ _ _ _ le pw)) ->
                StepFrom (ECoerceSize (EForce j (SOrdTransLtLe s ev le) v) (instSizeSubDelay pw j ev)) (SForceSubDelay (valueStrengthenShift sig c g v ins vv))
    SCoerceSizeRefl -> case unshiftE c e Refl of
        Refl -> case e of
            ECoerceSize e0 (SubRefl _) -> StepFrom e0 SCoerceSizeRefl
    SCoerceSizeTrans -> case unshiftE c e Refl of
        Refl -> case e of
            ECoerceSize e0 (SubTrans s1 s2) -> StepFrom (ECoerceSize (ECoerceSize e0 s1) s2) SCoerceSizeTrans
    SCoerceSizeCast -> case unshiftE c e Refl of
        Refl -> case e of
            ECoerceSize e0 (SubCast sc co) -> StepFrom (ECast (ECoerceSize (ECast e0 (CoSym (CoSizeSubL co))) sc) (CoSizeSubR co)) SCoerceSizeCast
    SCoerceSizeCong eq st1 -> case unshiftE c e Refl of
        Refl -> case e of
            ECoerceSize e0 sc -> case needsEvalSizeSubShift c sc of
                Refl -> case stepStrengthenCore sig c g e0 ins st1 of
                    StepFrom e1 st0 -> StepFrom (ECoerceSize e1 sc) (SCoerceSizeCong eq st0)
    SCoerceSizeConCov ready ld lc -> case unshiftE c e Refl of
        Refl -> case e of
            ECoerceSize (ECon d con ts _ xs kos es) (SubCov _ _ pre post i j ev) -> case shiftAppendTys c pre (i : post) of
                Refl -> case shiftTysInj c ts (appendTys pre (i : post)) Refl of
                    Refl -> case lookupVal sig ld of
                        Is (MkDecl _ cs) -> case lookupVal cs lc of
                            Is (MkCon slots) ->
                                StepFrom
                                    ( ECon
                                        d
                                        con
                                        (appendTys pre (j : post))
                                        (slotOrder slots)
                                        xs
                                        (pushSizeSubKos VarCov (lenTys post) (tyArgs (revTys (appendTys pre (i : post)))) (tyArgs (revTys (appendTys pre (j : post)))) ev slots xs kos es)
                                        (pushSizeSubEs sig VarCov (lenTys post) (tyArgs (revTys (appendTys pre (i : post)))) (tyArgs (revTys (appendTys pre (j : post)))) ev slots xs kos es)
                                    )
                                    (SCoerceSizeConCov (readyUnshift c es ready) ld lc)
    SCoerceSizeConContra ready ld lc -> case unshiftE c e Refl of
        Refl -> case e of
            ECoerceSize (ECon d con ts _ xs kos es) (SubContra _ _ pre post i j ev) -> case shiftAppendTys c pre (i : post) of
                Refl -> case shiftTysInj c ts (appendTys pre (i : post)) Refl of
                    Refl -> case lookupVal sig ld of
                        Is (MkCoDecl _ cs) -> case lookupVal cs lc of
                            Is (MkCon slots) ->
                                StepFrom
                                    ( ECon
                                        d
                                        con
                                        (appendTys pre (j : post))
                                        (slotOrder slots)
                                        xs
                                        (pushSizeSubKos VarContra (lenTys post) (tyArgs (revTys (appendTys pre (i : post)))) (tyArgs (revTys (appendTys pre (j : post)))) ev slots xs kos es)
                                        (pushSizeSubEs sig VarContra (lenTys post) (tyArgs (revTys (appendTys pre (i : post)))) (tyArgs (revTys (appendTys pre (j : post)))) ev slots xs kos es)
                                    )
                                    (SCoerceSizeConContra (readyUnshift c es ready) ld lc)
    SCoerceSizeAppFun vv -> case unshiftE c e Refl of
        Refl -> case e of
            EApp (ECoerceSize v (SubFun _ _ _ s1 s2)) arg ->
                StepFrom (ECoerceSize (EApp v (ECoerceSize arg s1)) s2) (SCoerceSizeAppFun (valueStrengthenShift sig c g v ins vv))
    SCloseCoCong st1 -> case unshiftE c e Refl of
        Refl -> case e of
            ECloseCo tgt body -> case stepStrengthenCore sig (Succ c) (EType (kVal TSize) : g) body (InsS ins) st1 of
                StepFrom body0 st0 -> StepFrom (ECloseCo tgt body0) (SCloseCoCong st0)
    SCloseCoCon ready lp pma -> case unshiftE c e Refl of
        Refl -> case e of
            ECloseCo (CCTCon d pre post plans) (ECon _ con _ ord xs kos es) ->
                case lookupShiftCloseCoPlansInv c plans lp of
                    LookupShiftPlansInv (Is plan) Refl lp0 -> case planMatchesArgsShift c (Succ c) plan ord xs kos es of
                        Refl ->
                            StepFrom
                                (ECon d con (appendTys pre (TSizeInfty : post)) ord (pushCloseCoXs plan ord xs) (pushCloseCoKos plan ord kos) (pushCloseCoEs plan ord es))
                                (SCloseCoCon (readyUnshift (Succ c) es ready) lp0 pma)
    SForceCloseCo vv -> case unshiftE c e Refl of
        Refl -> case e of
            EForce j _ (ECloseCo (CCTDelay _ _) v) ->
                StepFrom
                    (EForce j (SOrdFinLt (SOrdUpLt j)) (substE Zero (typeRepl (TSizeUp j)) v))
                    (SForceCloseCo (valueStrengthenShift sig (Succ c) (EType (kVal TSize) : g) v (InsS ins) vv))
    SAppCloseCo vv -> case unshiftE c e Refl of
        Refl -> case e of
            EApp (ECloseCo (CCTArr _ _ _ _ tgt) v) arg ->
                StepFrom
                    (ECloseCo tgt (EApp v (shiftE Zero arg)))
                    (SAppCloseCo (valueStrengthenShift sig (Succ c) (EType (kVal TSize) : g) v (InsS ins) vv))
    SPushRAppCS vv -> case unshiftE c e Refl of
        Refl -> case e of
            EApp (ECastR (ECoerceSize v sc@(SubFun _ _ _ _ _)) rco) x ->
                StepFrom
                    (ECastR (EApp (ECoerceSize v sc) (ECastR x (RCoSym (RCoFunDom rco)))) (RCoFunInst rco x))
                    (SPushRAppCS (valueStrengthenShift sig c g v ins vv))
    SPushRAppCloseCo vv -> case unshiftE c e Refl of
        Refl -> case e of
            EApp (ECastR (ECloseCo tgt@(CCTArr _ _ _ _ _) v) rco) x ->
                StepFrom
                    (ECastR (EApp (ECloseCo tgt v) (ECastR x (RCoSym (RCoFunDom rco)))) (RCoFunInst rco x))
                    (SPushRAppCloseCo (valueStrengthenShift sig (Succ c) (EType (kVal TSize) : g) v (InsS ins) vv))
    SPushRSizeOrdAppLt drco -> case unshiftE c e Refl of
        Refl -> case e of
            ESizeOrdApp (ECastR (ESizeOrdLam (TSizeLt s i1 j1) b) rco) ev -> case rcoStrengthenShift sig c g rco ins drco of
                StrengthenRCo (Is u10) (Is u20) Refl Refl drco0 -> case u10 of
                    TSizeArr (TSizeLt _ i10 j10) _ -> case shiftTyInj c i1 i10 Refl of
                        Refl -> case shiftTyInj c j1 j10 Refl of
                            Refl -> case u20 of
                                TSizeArr (TSizeLt _ _ _) _ ->
                                    StepFrom
                                        (ECastR (ESizeOrdApp (ESizeOrdLam (TSizeLt s i1 j1) b) (SOrdCast ev (CoSizeOrdL (CoSym (CoSizeArrDom rco))) (CoSizeOrdR (CoSym (CoSizeArrDom rco))))) (RCoSizeArrCod rco))
                                        (SPushRSizeOrdAppLt drco0)
    SPushRSizeOrdAppLe drco -> case unshiftE c e Refl of
        Refl -> case e of
            ESizeOrdApp (ECastR (ESizeOrdLam (TSizeLe s i1 j1) b) rco) ev -> case rcoStrengthenShift sig c g rco ins drco of
                StrengthenRCo (Is u10) (Is u20) Refl Refl drco0 -> case u10 of
                    TSizeArr (TSizeLe _ i10 j10) _ -> case shiftTyInj c i1 i10 Refl of
                        Refl -> case shiftTyInj c j1 j10 Refl of
                            Refl -> case u20 of
                                TSizeArr (TSizeLe _ _ _) _ ->
                                    StepFrom
                                        (ECastR (ESizeOrdApp (ESizeOrdLam (TSizeLe s i1 j1) b) (SOrdCast ev (CoSizeOrdL (CoSym (CoSizeArrDom rco))) (CoSizeOrdR (CoSym (CoSizeArrDom rco))))) (RCoSizeArrCod rco))
                                        (SPushRSizeOrdAppLe drco0)
    SPushRSizeSubApp drco -> case unshiftE c e Refl of
        Refl -> case e of
            ESizeSubApp (ECastR (ESizeSubLam a1 b1 b) rco) sc -> case rcoStrengthenShift sig c g rco ins drco of
                StrengthenRCo (Is u10) (Is u20) Refl Refl drco0 -> case u10 of
                    TSizeArr (TSizeSub a10 b10) _ -> case shiftTyInj c a1 a10 Refl of
                        Refl -> case shiftTyInj c b1 b10 Refl of
                            Refl -> case u20 of
                                TSizeArr (TSizeSub _ _) _ ->
                                    StepFrom
                                        (ECastR (ESizeSubApp (ESizeSubLam a1 b1 b) (SubCast sc (CoSym (CoSizeArrDom rco)))) (RCoSizeArrCod rco))
                                        (SPushRSizeSubApp drco0)
    SPushRForce dv drco -> case unshiftE c e Refl of
        Refl -> case e of
            EForce j ev (ECastR v rco) -> case rcoStrengthenShift sig c g rco ins drco of
                StrengthenRCo (Is u10) (Is u20) Refl Refl drco0 -> case u10 of
                    TDelayed _ _ _ _ -> case u20 of
                        TDelayed _ _ _ _ -> case dv of
                            DVDelay -> case v of
                                EDelay _ _ _ _ ->
                                    StepFrom
                                        (ECastR (EForce j (SOrdCast ev (CoRefl j) (CoSym (CoDelayedSize rco))) v) (RCoApp (RCoSub (CoDelayedFn rco)) (CoRefl j)))
                                        (SPushRForce DVDelay drco0)
                            DVCoerceDelay vv -> case v of
                                ECoerceSize v0 sc0 -> case sc0 of
                                    SubDelay _ _ _ _ _ _ _ ->
                                        StepFrom
                                            (ECastR (EForce j (SOrdCast ev (CoRefl j) (CoSym (CoDelayedSize rco))) v) (RCoApp (RCoSub (CoDelayedFn rco)) (CoRefl j)))
                                            (SPushRForce (DVCoerceDelay (valueStrengthenShift sig c g v0 ins vv)) drco0)
                            DVCloseCoDelay vv -> case v of
                                ECloseCo (CCTDelay _ _) v0 ->
                                    StepFrom
                                        (ECastR (EForce j (SOrdCast ev (CoRefl j) (CoSym (CoDelayedSize rco))) v) (RCoApp (RCoSub (CoDelayedFn rco)) (CoRefl j)))
                                        (SPushRForce (DVCloseCoDelay (valueStrengthenShift sig (Succ c) (EType (kVal TSize) : g) v0 (InsS ins) vv)) drco0)

-- | Lemma C.11 part 7 (shifted form): a contextual step from @shiftE c e@ comes from a step from @e@.
stepStrengthenShift ::
    forall en g' e'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (e :: Expr) ->
    Insert c en g g' ->
    Step sig g' (shiftE c e) e' ->
    StrengthenStep sig c g e e'
stepStrengthenShift sig c g e ins st = case stepStrengthenCore sig c g e ins st of
    StepFrom e0' st0 -> StrengthenStep (Is e0') (stepUnique st (stepWk sig c g e ins st0)) st0

-- | Lemma C.11 part 7 (exact shifted target): @Step sig g' (shiftE c e) (shiftE c e') -> Step sig g e e'@.
stepStrengthenShiftEq ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (e :: Expr) (e' :: Expr) ->
    Insert c en g g' ->
    Step sig g' (shiftE c e) (shiftE c e') ->
    Step sig g e e'
stepStrengthenShiftEq sig c g e e' ins st = case stepStrengthenShift sig c g e ins st of
    StrengthenStep (Is e0') eq st0 -> case shiftEInj c e' e0' eq of
        Refl -> st0

-- | Strengthen a contextual multi-step 'StepsTo' trace past a shift.
stepsToStrengthenShift ::
    forall en g' e'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (e :: Expr) ->
    Insert c en g g' ->
    StepsTo sig g' (shiftE c e) e' ->
    StrengthenSteps sig c g e e'
stepsToStrengthenShift _ _ _ e _ StarRefl = StrengthenSteps (Is e) Refl StarRefl
stepsToStrengthenShift sig c g e ins (StarStep st rest) = case stepStrengthenShift sig c g e ins st of
    StrengthenStep (Is e1) Refl st0 -> case stepsToStrengthenShift sig c g e1 ins rest of
        StrengthenSteps e2 eq2 rest0 -> StrengthenSteps e2 eq2 (StarStep st0 rest0)

-- | Strengthen a contextual 'StepsTo' trace with a known shifted target.
stepsToStrengthenShiftEq ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (e :: Expr) (e' :: Expr) ->
    Insert c en g g' ->
    StepsTo sig g' (shiftE c e) (shiftE c e') ->
    StepsTo sig g e e'
stepsToStrengthenShiftEq sig c g e e' ins tr = case stepsToStrengthenShift sig c g e ins tr of
    StrengthenSteps (Is e0') eq tr0 -> case shiftEInj c e' e0' eq of
        Refl -> tr0

-- | Lemma C.11 (freshness form) for 'WfKind'.
wfKindStrengthen ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (k :: Kind) ->
    Insert c en g g' ->
    FreshK c k ->
    WfKind sig g' k ->
    StrengthenedWfKind sig c g k
wfKindStrengthen sig c g k ins fr wk =
    case shiftSubstFreshK c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) k fr of
        Refl ->
            StrengthenedWfKind
                (Is (substKind c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) k))
                Refl
                (wfKindStrengthenShift sig c g (substKind c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) k) ins wk)

-- | Lemma C.11 part 1 (freshness form) for 'HasKind'.
kindStrengthen ::
    forall en g' k.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (t :: Ty) ->
    Insert c en g g' ->
    FreshTy c t ->
    HasKind sig g' t k ->
    StrengthenedKind sig c g t k
kindStrengthen sig c g t ins fr hk =
    case shiftSubstFreshTy c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) t fr of
        Refl -> case kindStrengthenShift sig c g (substTy c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) t) ins hk of
            StrengthenKind k0 eqk hk0 ->
                StrengthenedKind (Is (substTy c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) t)) k0 Refl eqk hk0

-- | Lemma C.11 part 2 (freshness form) for 'CoHas'.
coStrengthen ::
    forall en g' t1 t2.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (co :: Co) ->
    Insert c en g g' ->
    FreshCo c co ->
    CoHas sig g' co t1 t2 ->
    StrengthenedCo sig c g co t1 t2
coStrengthen sig c g co ins fr d =
    case shiftSubstFreshCo c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) co fr of
        Refl -> case coStrengthenShift sig c g (substCo c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) co) ins d of
            StrengthenCo t10 t20 eq1 eq2 d0 ->
                StrengthenedCo (Is (substCo c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) co)) t10 t20 Refl eq1 eq2 d0

-- | Lemma C.11 part 2 (freshness form) for 'RCoHas'.
rcoStrengthen ::
    forall en g' t1 t2.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (rco :: RCo) ->
    Insert c en g g' ->
    FreshRCo c rco ->
    RCoHas sig g' rco t1 t2 ->
    StrengthenedRCo sig c g rco t1 t2
rcoStrengthen sig c g rco ins fr d =
    case shiftSubstFreshRCo c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) rco fr of
        Refl -> case rcoStrengthenShift sig c g (substRCo c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) rco) ins d of
            StrengthenRCo t10 t20 eq1 eq2 d0 ->
                StrengthenedRCo (Is (substRCo c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) rco)) t10 t20 Refl eq1 eq2 d0

-- | Lemma C.11 part 1 (freshness form) for 'HasType'.
tyStrengthen ::
    forall m en g' a.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (e :: Expr) ->
    Insert c en g g' ->
    FreshE c e ->
    HasTypeM m sig g' e a ->
    StrengthenedTy m sig c g e a
tyStrengthen sig c g e ins fr d =
    case shiftSubstFreshE c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) e fr of
        Refl -> case tyStrengthenShift sig c g (substE c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) e) ins d of
            StrengthenTy a0 eqa d0 ->
                StrengthenedTy (Is (substE c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) e)) a0 Refl eqa d0

-- | Lemma C.11 part 7 (freshness form) for 'Step'.
stepStrengthen ::
    forall en g' e'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (e :: Expr) ->
    Insert c en g g' ->
    FreshE c e ->
    Step sig g' e e' ->
    StrengthenedStep sig c g e e'
stepStrengthen sig c g e ins fr st =
    case shiftSubstFreshE c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) e fr of
        Refl -> case stepStrengthenShift sig c g (substE c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) e) ins st of
            StrengthenStep e0' eq' st0 ->
                StrengthenedStep (Is (substE c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) e)) e0' Refl eq' st0

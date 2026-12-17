{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Weakening for the judgments of the second kernel: a derivation stays
valid with one more entry in the context, for the shifted syntax. In slice
1b kinding, coercions and typing depend on each other, so the lemmas are
mutually recursive.
-}
module DHCore.Dep.Weaken (
    shiftAltTy (..),
    shiftGAltTy (..),
    shiftGAltTyH (..),
    shiftGAltRTy (..),
    shiftGAltRTyEnv (..),
    slotsOkWk (..),
    apartShift (..),
    lookupShiftTy (..),
    consVal (..),
    algConsVal (..),
    shiftSizeSortKind (..),
    shiftSizeOrdPred (..),
    shiftPrimRepTy (..),
    wfKindWk (..),
    wfResultKindWk (..),
    krepTysWk (..),
    kutupleTysWk (..),
    kindWk (..),
    kcoWk (..),
    coWk (..),
    rcoWk (..),
    rcoListWk (..),
    rcoArgsWk (..),
    subMultWk (..),
    sizeOrdWk (..),
    sizeSubWk (..),
    closeCoTargetOkWk (..),
    tyWk (..),
    utupleExprsWk (..),
    usumAltsWk (..),
    runtimeWk (..),
    someRuntimeWk (..),
    valueWk (..),
    delayValWk (..),
    castRValWk (..),
    fieldWk (..),
    witnessWk (..),
    stepWk (..),
    traceWk (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.AlmostDevoid (devoidKShift, devoidShift)
import DHCore.Dep.Context
import DHCore.Dep.Ends (allFreshPlan (..), conPushTy (..), kpushEs (..), kpushKos (..), kpushParams (..), kpushXs (..), planMatchesArgsShift (..), pushCloseCoEs (..), pushCloseCoKos (..), pushCloseCoXs (..), pushEsOrdR (..), pushKosOrdR (..), pushSizeSubEs (..), pushSizeSubKos (..), pushXsOrdR (..))
import DHCore.Dep.Eq (eqTy)
import DHCore.Dep.Erase (eraseShiftTys (..), eraseTys (..))
import DHCore.Dep.Family.Equation (FamilyRule (..), executableRules (..), patternArgs (..))
import DHCore.Dep.Fresh (freshShiftTy, letIndexShift)
import DHCore.Dep.Lemmas
import DHCore.Dep.Par (shiftSelected (..))
import DHCore.Dep.Params (shiftParamsDK, shiftParamsDTy, shiftShiftArgs, shiftTyArgs)
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Retained
import DHCore.Dep.Sig (AlgDecl (..), LookupAlg (..), galtRTy (..), galtTy (..), galtTyH (..), galtTyHead (..), revEs (..), revRArgs (..), shiftFieldPis (..), shiftSlotPis (..), slotOrder (..))
import DHCore.Dep.Step (stepTarget, witnessOfPack)
import DHCore.Dep.StepLemmas (funSubMultShift, lamShift, lenTysShift, lookupShiftCloseCoPlans, lookupShiftE, readyShift, shiftAllDRight, shiftApplyArgs, shiftApplyOrd, shiftBranchAt, shiftCall, shiftCallE, shiftCanonTm, shiftCastUTupleElems, shiftCoArrRight, shiftCoLamBody, shiftCohRepl, shiftDummyArgs, shiftFieldMultsOk, shiftFixBody, shiftInstSizeSubDelay, shiftInstSlotAt, shiftKCoFunRight, shiftKFunRight, shiftKPushEs, shiftKPushKos, shiftKPushParams, shiftKPushXs, shiftLamBody, shiftNestedArms, shiftNestedPackArms, shiftObservedArms, shiftPackArms, shiftPackInst, shiftPackWitness, shiftParamsKindU, shiftParamsListU, shiftParamsU, shiftPiDRight, shiftPiDRightR, shiftPushCloseCoEs, shiftPushCloseCoKos, shiftPushCloseCoXs, shiftPushEsOrdR, shiftPushKosOrdR, shiftPushSizeSubEs, shiftPushSizeSubKos, shiftPushXsOrdR, shiftReflect, shiftReflectCon, shiftRevEs, shiftRevRArgs, shiftRevTys, shiftSlotMultsOk, shiftTConSpine, shiftTConSpineCast, shiftTLamBody, shiftUTupleAltTy, shiftUnreflect, shiftUnreflects, shiftWitnessArms, shiftWitnessInst)
import DHCore.Dep.StrictFields (FieldStep (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A shift moves into the type of an alternative of a retained match.
shiftAltTy ::
    forall d j.
    foreach (c :: Nat) (pis :: List Ty) (fs :: List Ty) (env :: List Arg) (i :: Ty) (ts :: List Ty) (r :: Ty) (acc :: List Ty) ->
    shiftTy c (altTy pis fs env i d j ts r acc)
        :~: altTy (shiftFieldPis c pis) fs (shiftArgs c env) (shiftTy c i) d j (shiftTys c ts) (shiftTy c r) (shiftTys c acc)
shiftAltTy c [] [] _ _ ts r acc = case shiftShiftTy (LEZero :: LE Zero c) r of
    Refl -> case shiftTConAppE @d c ts of
        Refl -> case shiftRevTys c acc of
            Refl -> Refl
shiftAltTy c (_ : pis) (f : fs) env i ts r acc =
    case shiftAltTy @d @j
        (Succ c)
        pis
        fs
        (ArgTy (TVar Zero) : shiftArgs Zero env)
        (shiftTy Zero i)
        (shiftTys Zero ts)
        (shiftTy Zero r)
        (TVar Zero : shiftTys Zero acc) of
        Refl -> case shiftParamsDTy Zero c env f of
            Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
                Refl -> case shiftShiftTy (LEZero :: LE Zero c) i of
                    Refl -> case shiftShiftTys (LEZero :: LE Zero c) ts of
                        Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                            Refl -> case shiftShiftTys (LEZero :: LE Zero c) acc of
                                Refl -> Refl
shiftAltTy _ [] (_ : _) _ _ _ _ _ = Refl
shiftAltTy _ (_ : _) [] _ _ _ _ _ = Refl

-- | A lookup moves into a shifted list of types.
lookupShiftTy :: forall (c :: Nat) ts k t. Lookup ts k t -> Lookup (shiftTys c ts) k (shiftTy c t)
lookupShiftTy LHere = LHere
lookupShiftTy (LThere l) = LThere (lookupShiftTy @c l)

-- | The constructors of a declaration, as a retained value.
consVal :: forall d ks cs. foreach (sig :: Sig) -> Lookup sig d (MkDecl ks cs) -> Is cs
consVal sig ld = case lookupVal sig ld of
    Is decl -> case decl of
        MkDecl _ cs' -> Is cs'

-- | The constructors of an algebraic or coinductive declaration, as a retained value.
algConsVal :: forall d ks cs. foreach (sig :: Sig) -> LookupAlg sig d ks cs -> Is cs
algConsVal sig (LookupAlg ld alg) = case lookupVal sig ld of
    Is decl -> case alg of
        AlgInd -> case decl of
            MkDecl _ cs' -> Is cs'
        AlgCo -> case decl of
            MkCoDecl _ cs' -> Is cs'

-- | Shifting leaves a size sort kind unchanged.
shiftSizeSortKind :: foreach (c :: Nat) (s :: SizeSort) -> shiftKind c (sizeSortKind s) :~: sizeSortKind s
shiftSizeSortKind _ SortSize = Refl
shiftSizeSortKind _ SortExtSize = Refl

-- | Shifting moves into 'sizeOrdPred'.
shiftSizeOrdPred ::
    foreach (c :: Nat) (rel :: SizeOrdRel) (s :: SizeSort) (l :: Ty) (r :: Ty) ->
    shiftTy c (sizeOrdPred rel s l r) :~: sizeOrdPred rel s (shiftTy c l) (shiftTy c r)
shiftSizeOrdPred _ SizeLt _ _ _ = Refl
shiftSizeOrdPred _ SizeLe _ _ _ = Refl

-- | Shifting leaves the closed runtime representation of a primitive type unchanged.
shiftPrimRepTy :: foreach (c :: Nat) (p :: PrimTy) -> shiftTy c (primRepTy p) :~: primRepTy p
shiftPrimRepTy _ PInt = Refl
shiftPrimRepTy _ PChar = Refl
shiftPrimRepTy _ PWord = Refl
shiftPrimRepTy _ PFloat = Refl
shiftPrimRepTy _ PDouble = Refl
shiftPrimRepTy _ PByteArray = Refl
shiftPrimRepTy _ PUnit = Refl
shiftPrimRepTy _ PAddr = Refl
shiftPrimRepTy _ PInt8 = Refl
shiftPrimRepTy _ PInt16 = Refl
shiftPrimRepTy _ PInt32 = Refl
shiftPrimRepTy _ PInt64 = Refl
shiftPrimRepTy _ PWord8 = Refl
shiftPrimRepTy _ PWord16 = Refl
shiftPrimRepTy _ PWord32 = Refl
shiftPrimRepTy _ PWord64 = Refl

-- | Weakening for kind well-formedness.
wfKindWk ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (k :: Kind) ->
    Insert c en g g' ->
    WfKind sig g k ->
    WfKind sig g' (shiftKind c k)
wfKindWk sig c g (KTy KClassSort (TTypeHead _ r)) ins (WfKTypeHead kr) = WfKTypeHead (kindWk sig c g r ins kr)
wfKindWk sig c g (KTy (KClassVal (TTypeHead _ r)) a) ins (WfKTy kr ka) =
    WfKTy (kindWk sig c g r ins kr) (kindWk sig c g a ins ka)
wfKindWk sig c g (KFun m k1 k2) ins (WfKFun km wk1 wk2 trk) =
    WfKFun (kindWk sig c g m ins km) (wfKindWk sig c g k1 ins wk1) (wfKindWk sig (Succ c) (EType k1 : g) k2 (InsS ins) wk2) (shiftKindTRK @(Succ c) trk)
wfKindWk sig c g (KCoFun t1 t2 k2) ins (WfKCoFun k1 ks wk2 trk) =
    WfKCoFun (kindWk sig c g t1 ins k1) (kindWk sig c g t2 ins ks) (wfKindWk sig (Succ c) (ECoer t1 t2 : g) k2 (InsS ins) wk2) (shiftKindTRK @(Succ c) trk)

-- | Weakening for result-kind well-formedness.
wfResultKindWk ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (k :: Kind) ->
    Insert c en g g' ->
    WfResultKind sig g k ->
    WfResultKind sig g' (shiftKind c k)
wfResultKindWk sig c g k ins (WRKBind wk) = WRKBind (wfKindWk sig c g k ins wk)
wfResultKindWk _ _ _ (KTy KClassSort TSort) _ WRKSort = WRKSort

-- | Weakening for lists of runtime representations.
krepTysWk ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (rs :: List Ty) ->
    Insert c en g g' ->
    KRepTys sig g rs ->
    KRepTys sig g' (shiftTys c rs)
krepTysWk _ _ _ [] _ KRepTysNil = KRepTysNil
krepTysWk sig c g (r : rs) ins (KRepTysCons kr rest) =
    KRepTysCons (kindWk sig c g r ins kr) (krepTysWk sig c g rs ins rest)

-- | Weakening for unboxed tuple and unboxed sum element kinds.
kutupleTysWk ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (rs :: List Ty) (ts :: List Ty) ->
    Insert c en g g' ->
    KUTupleTys sig g rs ts ->
    KUTupleTys sig g' (shiftTys c rs) (shiftTys c ts)
kutupleTysWk _ _ _ [] [] _ KUTupleTysNil = KUTupleTysNil
kutupleTysWk sig c g (r : rs) (t : ts) ins (KUTupleTysCons kr kt rest) =
    KUTupleTysCons (kindWk sig c g r ins kr) (kindWk sig c g t ins kt) (kutupleTysWk sig c g rs ts ins rest)
kutupleTysWk _ _ _ [] (_ : _) _ ku = case ku of {}
kutupleTysWk _ _ _ (_ : _) [] _ ku = case ku of {}

-- | Weakening for value-head runtime witnesses on 'KVarT'.
wfKindValHeadWk ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (k :: Kind) ->
    Insert c en g g' ->
    WfKindValHead sig g k ->
    WfKindValHead sig g' (shiftKind c k)
wfKindValHeadWk _ _ _ (KTy KClassSort _) _ WKHeadSort = WKHeadSort
wfKindValHeadWk sig c g (KTy (KClassVal _) a) ins (WKHeadVal rt) = WKHeadVal (runtimeWk sig c g a ins rt)
wfKindValHeadWk _ _ _ (KFun _ _ _) _ WKHeadFun = WKHeadFun
wfKindValHeadWk _ _ _ (KCoFun _ _ _) _ WKHeadCoFun = WKHeadCoFun

-- | Weakening for kinding.
kindWk ::
    forall en g' k.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (t :: Ty) ->
    Insert c en g g' ->
    HasKind sig g t k ->
    HasKind sig g' (shiftTy c t) (shiftKind c k)
kindWk _ _ _ TMatchability _ KMatchability = KMatchability
kindWk _ _ _ TMultiplicity _ KMultiplicity = KMultiplicity
kindWk _ _ _ TMultOne _ KMultOne = KMultOne
kindWk _ _ _ TMultMany _ KMultMany = KMultMany
kindWk sig c g (TMultMul p q) ins (KMultMul hp hq) = KMultMul (kindWk sig c g p ins hp) (kindWk sig c g q ins hq)
kindWk _ _ _ TSize _ KSize = KSize
kindWk _ _ _ TExtSize _ KExtSize = KExtSize
kindWk _ _ _ TSize0 _ KSize0 = KSize0
kindWk sig c g (TSizeUp i) ins (KSizeUp hi) = KSizeUp (kindWk sig c g i ins hi)
kindWk sig c g (TSizeMax i j) ins (KSizeMax hi hj) = KSizeMax (kindWk sig c g i ins hi) (kindWk sig c g j ins hj)
kindWk sig c g (TSizeFin i) ins (KSizeFin hi) = KSizeFin (kindWk sig c g i ins hi)
kindWk _ _ _ TSizeInfty _ KSizeInfty = KSizeInfty
kindWk sig c g (TSizeLt s i j) ins (KSizeLt hi hj) = case shiftSizeSortKind c s of
    Refl -> KSizeLt (kindWk sig c g i ins hi) (kindWk sig c g j ins hj)
kindWk sig c g (TSizeLe s i j) ins (KSizeLe hi hj) = case shiftSizeSortKind c s of
    Refl -> KSizeLe (kindWk sig c g i ins hi) (kindWk sig c g j ins hj)
kindWk sig c g (TSizeSub a b) ins (KSizeSub ha hb) = KSizeSub (kindWk sig c g a ins ha) (kindWk sig c g b ins hb)
kindWk sig c g (TDelayed s mf i f) ins (KDelayed kmf hi hf) = case shiftSizeSortKind c s of
    Refl -> KDelayed (kindWk sig c g mf ins kmf) (kindWk sig c g i ins hi) (kindWk sig c g f ins hf)
kindWk sig c g (TSizeArr p b) ins (KSizeArr hp hb) = KSizeArr (kindWk sig c g p ins hp) (kindWk sig c g b ins hb)
kindWk sig c g (TVar _) ins (KVarT l wh) = case entryAt g l of
    Is (EType k) -> KVarT (lookupWk g ins l) (wfKindValHeadWk sig c (relCtx g) k (insertRel g ins) wh)
kindWk sig c g (TVar _) ins (KVarTR l rt) = case entryAt g l of
    Is (ETypeR a) -> KVarTR (lookupWk g ins l) (runtimeWk sig c (relCtx g) a (insertRel g ins) rt)
kindWk sig c g (TVar _) ins (KVarR l rt) = case entryAt g l of
    Is (ERet a) -> KVarR (lookupWk g ins l) (runtimeWk sig c (relCtx g) a (insertRel g ins) rt)
kindWk sig c g (TVar _) ins (KVarO l rt) = case entryAt g l of
    Is (ETerm a) -> KVarO (lookupWk g ins l) (runtimeWk sig c (relCtx g) a (insertRel g ins) rt)
kindWk sig c g (TTypeHead _ r) ins (KTypeHead kr) = KTypeHead (kindWk sig c g r ins kr)
kindWk _ _ _ TLevity _ KLevity = KLevity
kindWk _ _ _ (TLevVal _) _ KLevVal = KLevVal
kindWk _ _ _ TRuntimeRep _ KRuntimeRep = KRuntimeRep
kindWk sig c g (TRepBoxed l) ins (KRepBoxed kl) = KRepBoxed (kindWk sig c g l ins kl)
kindWk _ _ _ (TRepScalar _) _ KRepScalar = KRepScalar
kindWk sig c g (TRepTuple rs) ins (KRepTuple krs) = KRepTuple (krepTysWk sig c g rs ins krs)
kindWk sig c g (TRepSum rs) ins (KRepSum krs) = KRepSum (krepTysWk sig c g rs ins krs)
kindWk sig c g (TStatePrim s) ins (KStatePrim ks) = KStatePrim (kindWk sig c g s ins ks)
kindWk sig c g (TUnboxedTuple rs ts) ins (KUTuple ku) = KUTuple (kutupleTysWk sig c g rs ts ins ku)
kindWk sig c g (TUnboxedSum rs ts) ins (KUSum ku) = KUSum (kutupleTysWk sig c g rs ts ins ku)
kindWk sig c g (TSolo a) ins (KSolo ka) = KSolo (kindWk sig c g a ins ka)
kindWk _ c _ (TPrim p) _ KPrim = case shiftPrimRepTy c p of Refl -> KPrim
kindWk sig c g (TArr _ m mp (TTypeHead _ r1) (TTypeHead _ r2) a b) ins (KArr km kpi kr1 kr2 ka kb) =
    KArr
        (kindWk sig c g m ins km)
        (kindWk sig c g mp ins kpi)
        (kindWk sig c g r1 ins kr1)
        (kindWk sig c g r2 ins kr2)
        (kindWk sig c g a ins ka)
        (kindWk sig c g b ins kb)
kindWk sig c g (TAll _ m k b) ins (KAll km wk kb) =
    KAll (kindWk sig c g m ins km) (wfKindWk sig c g k ins wk) (kindWk sig (Succ c) (EType k : g) b (InsS ins) kb)
kindWk sig c g (TExists _ k b) ins (KExists wk kb) =
    KExists (wfKindWk sig c g k ins wk) (kindWk sig (Succ c) (EType k : g) b (InsS ins) kb)
kindWk sig c g (TPi tm vis mp a b) ins (KPi Refl kpi ka kb) = case shiftRetFun c tm vis mp a b of
    Refl -> KPi Refl (kindWk sig c g mp ins kpi) (kindWk sig c g a ins ka) (kindWk sig (Succ c) (ERet a : g) b (InsS ins) kb)
kindWk sig c g (TCoArr kk1 kk2 t1 t2 b) ins (KCoArr wrk1 wrk2 k1 k2 kb) =
    KCoArr (wfResultKindWk sig c g kk1 ins wrk1) (wfResultKindWk sig c g kk2 ins wrk2) (kindWk sig c g t1 ins k1) (kindWk sig c g t2 ins k2) (kindWk sig (Succ c) (ECoer t1 t2 : g) b (InsS ins) kb)
kindWk sig c g (TCoArrR t1 t2 b) ins (KCoArrR k1 k2 kb) =
    KCoArrR (kindWk sig c g t1 ins k1) (kindWk sig c g t2 ins k2) (kindWk sig (Succ c) (ECoerR t1 t2 : g) b (InsS ins) kb)
kindWk sig c _ (TCon _) _ (KCon l) = case lookupVal sig l of
    Is decl -> case shiftParamsKindU c [] (declKind (declParams decl)) of
        Refl -> KCon l
kindWk sig c g (TApp f a) ins (KApp hf ha trk) = case kindOfD sig g f hf of
    Is (KFun _ _ k2) -> case shiftInstK Zero c LEZero (typeRepl a) k2 of
        Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect a) of
            Refl -> case shiftUnreflect c a of
                Refl -> KApp (kindWk sig c g f ins hf) (kindWk sig c g a ins ha) (shiftKindTRK @(Succ c) trk)
kindWk sig c g (TCApp f co) ins (KCApp hf dco trk) = case kindOfD sig g f hf of
    Is (KCoFun _ _ k) -> case shiftInstK Zero c LEZero (coerRepl co) k of
        Refl -> KCApp (kindWk sig c g f ins hf) (coWk sig c (relCtx g) co (insertRel g ins) dco) (shiftKindTRK @(Succ c) trk)
kindWk sig c g (TCast t kco) ins (KCast shk ht hkco) =
    KCast (shiftSameHigherKind @c shk) (kindWk sig c g t ins ht) (kcoWk sig c g kco ins hkco)
kindWk sig c g (THidden p) ins (KHidden trk d) = KHidden (shiftKindTRK @c trk) (tyWk sig c (relCtx g) p (insertRel g ins) d)
kindWk sig c g (TFam _ args) ins (KFamily l ka) = case lookupVal sig l of
    Is (MkFamilyDecl ks _ _) -> KFamily l (kargsWk sig c g args ks [] ins ka)
kindWk sig c g (TFam _ args) ins (KIdxFamily l ka kr) = case lookupVal sig l of
    Is (MkIdxFamilyDecl ks res _ _) -> case shiftRevTys c args of
        Refl -> case shiftParamsU c (revTys args) res of
            Refl -> KIdxFamily l (kargsWk sig c g args ks [] ins ka) (kindWk sig c g (substParams (revTys args) res) ins kr)
kindWk sig c g (TPro d _ ts fs) ins (KPro l ka lc fo kf) = case algKinds sig l of
    Is ks -> case algConsVal sig l of
        Is cs -> case lookupVal cs lc of
            Is (MkCon slots) -> case fieldsVal slots fo of
                Is fts -> case shiftRevTys c ts of
                    Refl -> case shiftTyArgs c (revTys ts) of
                        Refl -> case shiftApplyTyArgs c (TCon d) ts of
                            Refl -> KPro l (kargsWk sig c g ts ks [] ins ka) lc fo (kfieldsWk sig c g fs fts (tyArgs (revTys ts)) ins kf)
kindWk sig c g (TTm e) ins (KTm de rt eq) = case typeOfD sig (relCtx g) e de of
    Is a -> KTm (tyWk sig c (relCtx g) e (insertRel g ins) de) (runtimeWk sig c (relCtx g) a (insertRel g ins) rt) (shiftCanonTm c e eq)

-- | 'kindWk' on the arguments of a datatype.
kargsWk ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    Insert c en g g' ->
    KArgs sig g ts ks env ->
    KArgs sig g' (shiftTys c ts) ks (shiftTys c env)
kargsWk _ _ _ [] [] _ _ KArgsNil = KArgsNil
kargsWk sig c g (t : ts) (k : ks) env ins (KArgsCons hk ka) = case shiftParamsKindU c env k of
    Refl -> KArgsCons (kindWk sig c g t ins hk) (kargsWk sig c g ts ks (t : env) ins ka)
kargsWk _ _ _ [] (_ : _) _ _ ka = case ka of {}
kargsWk _ _ _ (_ : _) [] _ _ ka = case ka of {}

-- | 'kindWk' on the index terms of a promoted constructor.
kfieldsWk ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (fs :: List Ty) (fts :: List Ty) (env :: List Arg) ->
    Insert c en g g' ->
    KFields sig g fs fts env ->
    KFields sig g' (shiftTys c fs) fts (shiftArgs c env)
kfieldsWk _ _ _ [] [] _ _ KFieldsNil = KFieldsNil
kfieldsWk sig c g (f : fs) (ft : fts) env ins (KFieldsCons kf k ks) =
    case shiftParamsDTy Zero c env ft of
        Refl -> KFieldsCons (kindWk sig c (relCtx g) (substParamsD Zero env ft) (insertRel g ins) kf) (kindWk sig c g f ins k) (kfieldsWk sig c g fs fts (ArgTy f : env) ins ks)

-- | Weakening preserves nominal head matchability.
matchHeadsWk ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (f1 :: Ty) (f2 :: Ty) ->
    Insert c en g g' -> MatchHeads sig g f1 f2 -> MatchHeads sig g' (shiftTy c f1) (shiftTy c f2)
matchHeadsWk _ c _ _ _ _ (MHsRigid h1 h2) = MHsRigid (rigidHeadShift @c h1) (rigidHeadShift @c h2)
matchHeadsWk sig c g f1 f2 ins (MHsSameKind hk1 hk2) = MHsSameKind (kindWk sig c g f1 ins hk1) (kindWk sig c g f2 ins hk2)

-- | Weakening for kind coercions.
kcoWk ::
    forall en g' k1 k2.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (kco :: KCo) ->
    Insert c en g g' ->
    KCoHas sig g kco k1 k2 ->
    KCoHas sig g' (shiftKCo c kco) (shiftKind c k1) (shiftKind c k2)
kcoWk sig c g (KCoRefl k) ins (KCRefl w) = KCRefl (wfKindWk sig c g k ins w)
kcoWk sig c g (KCoSym kc) ins (KCSym d) = KCSym (kcoWk sig c g kc ins d)
kcoWk sig c g (KCoTrans kc1 kc2) ins (KCTrans d1 d2) = KCTrans (kcoWk sig c g kc1 ins d1) (kcoWk sig c g kc2 ins d2)
kcoWk sig c g (KCoTy co) ins (KCTy w1 w2 d) = case coEnds sig g co d of
    Is2 a1 a2 -> case w1 of
        WfKTy _ ka1 -> case kindOfD sig g a1 ka1 of
            Is (KTy KClassSort h1) -> case w2 of
                WfKTy _ ka2 -> case kindOfD sig g a2 ka2 of
                    Is (KTy KClassSort h2) ->
                        KCTy
                            (wfKindWk sig c g (KTy (KClassVal h1) a1) ins w1)
                            (wfKindWk sig c g (KTy (KClassVal h2) a2) ins w2)
                            (coWk sig c g co ins d)
kcoWk sig c g (KCoTy co) ins (KCTySort w1 w2 d) = case coEnds sig g co d of
    Is2 h1 h2 ->
        KCTySort
            (wfKindWk sig c g (KTy KClassSort h1) ins w1)
            (wfKindWk sig c g (KTy KClassSort h2) ins w2)
            (coWk sig c g co ins d)
kcoWk sig c g (KCoFunK cm kc1 kc2) ins (KCFun skt dm km1 km2 dk1 wk1 wk2 wkb1 wkb2 t1 t2 dk2) = case coEnds sig g cm dm of
    Is2 m1 m2 -> case kcoEnds sig g kc1 dk1 of
        Is2 k1a k2a -> case kcoEnds sig (EType k1a : g) kc2 dk2 of
            Is2 k1b k2b -> case shiftKFunRight c k1a kc1 k2b of
                Refl ->
                    KCFun
                        (shiftSameKindTag c k1a k2a skt)
                        (coWk sig c g cm ins dm)
                        (kindWk sig c g m1 ins km1)
                        (kindWk sig c g m2 ins km2)
                        (kcoWk sig c g kc1 ins dk1)
                        (wfKindWk sig c g k1a ins wk1)
                        (wfKindWk sig c g k2a ins wk2)
                        (wfKindWk sig (Succ c) (EType k1a : g) k1b (InsS ins) wkb1)
                        (wfKindWk sig (Succ c) (EType k1a : g) k2b (InsS ins) wkb2)
                        (shiftKindTRK @(Succ c) t1)
                        (shiftKindTRK @(Succ c) t2)
                        (kcoWk sig (Succ c) (EType k1a : g) kc2 (InsS ins) dk2)
kcoWk sig c g (KCoCoFun e1 e2 kc) ins (KCCoFun kt1 ks1 kt2 ks2 wkb1 wkb2 t1 t2 de1 de2 dk ad) = case coEnds sig g e1 de1 of
    Is2 t1' t2' -> case coEnds sig g e2 de2 of
        Is2 s1' s2' -> case kcoEnds sig (ECoer t1' s1' : g) kc dk of
            Is2 kb1 kb2 -> case shiftKCoFunRight c e1 e2 kb2 of
                Refl ->
                    KCCoFun
                        (kindWk sig c g t1' ins kt1)
                        (kindWk sig c g s1' ins ks1)
                        (kindWk sig c g t2' ins kt2)
                        (kindWk sig c g s2' ins ks2)
                        (wfKindWk sig (Succ c) (ECoer t1' s1' : g) kb1 (InsS ins) wkb1)
                        (wfKindWk sig (Succ c) (ECoer t1' s1' : g) kb2 (InsS ins) wkb2)
                        (shiftKindTRK @(Succ c) t1)
                        (shiftKindTRK @(Succ c) t2)
                        (coWk sig c g e1 ins de1)
                        (coWk sig c g e2 ins de2)
                        (kcoWk sig (Succ c) (ECoer t1' s1' : g) kc (InsS ins) dk)
                        (devoidKShift (Succ c) (True : []) kc ad)
kcoWk sig c g (KCoAllDom rco) ins (KCAllDom r) = KCAllDom (rcoWk sig c g rco ins r)
kcoWk sig c g (KCoKind co) ins (KCKind hk1 hk2 wk1 wk2 d) = case coEnds sig g co d of
    Is2 t1 t2 -> case kindOfD sig g t1 hk1 of
        Is k1 -> case kindOfD sig g t2 hk2 of
            Is k2 ->
                KCKind
                    (kindWk sig c g t1 ins hk1)
                    (kindWk sig c g t2 ins hk2)
                    (wfKindWk sig c g k1 ins wk1)
                    (wfKindWk sig c g k2 ins wk2)
                    (coWk sig c g co ins d)

-- | Weakening for coercions.
coWk ::
    forall en g' t1 t2.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (co :: Co) ->
    Insert c en g g' ->
    CoHas sig g co t1 t2 ->
    CoHas sig g' (shiftCo c co) (shiftTy c t1) (shiftTy c t2)
coWk sig c g (CoRefl t) ins (CRefl h) = CRefl (kindWk sig c g t ins h)
coWk sig c g (CoSym co) ins (CSym k) = CSym (coWk sig c g co ins k)
coWk sig c g (CoTrans co1 co2) ins (CTrans k1 k2) = CTrans (coWk sig c g co1 ins k1) (coWk sig c g co2 ins k2)
coWk _ _ g (CoVar _) ins (CVar l) = CVar (lookupWk g ins l)
coWk sig c g (CoFamily _ _ ts _) ins (CFamily l li ka chosen) = case lookupVal sig l of
    Is (MkFamilyDecl _ mode rules) -> case lookupVal (executableRules mode rules) li of
        Is (MkFamilyRule binds ps rhs) -> case shiftRevTys c ts of
            Refl -> case shiftParamsListU c (revTys ts) (patternArgs Zero ps) of
                Refl -> case shiftParamsU c (revTys ts) rhs of
                    Refl -> case eraseShiftTys c (substParamsList (revTys ts) (patternArgs Zero ps)) of
                        Refl -> case eraseShiftTys c (revTys ts) of
                            Refl -> CFamily l li (kargsWk sig c g ts binds [] ins ka) (shiftSelected c (executableRules mode rules) (eraseTys (substParamsList (revTys ts) (patternArgs Zero ps))) chosen)
coWk sig c g (CoFamilyCong _ cs) ins (CFamilyCong l ds ka kb) = case lookupVal sig l of
    Is (MkFamilyDecl ks _ _) -> case coEndsArgs sig g cs ds of
        Is2 as bs -> CFamilyCong l (coArgsWk sig c g cs ins ds) (kargsWk sig c g as ks [] ins ka) (kargsWk sig c g bs ks [] ins kb)
coWk sig c g (CoFamily _ _ ts _) ins (CFamilyIdx l li ka chosen) = case lookupVal sig l of
    Is (MkIdxFamilyDecl _ _ mode rules) -> case lookupVal (executableRules mode rules) li of
        Is (MkFamilyRule binds ps rhs) -> case shiftRevTys c ts of
            Refl -> case shiftParamsListU c (revTys ts) (patternArgs Zero ps) of
                Refl -> case shiftParamsU c (revTys ts) rhs of
                    Refl -> case eraseShiftTys c (substParamsList (revTys ts) (patternArgs Zero ps)) of
                        Refl -> case eraseShiftTys c (revTys ts) of
                            Refl -> CFamilyIdx l li (kargsWk sig c g ts binds [] ins ka) (shiftSelected c (executableRules mode rules) (eraseTys (substParamsList (revTys ts) (patternArgs Zero ps))) chosen)
coWk sig c g (CoFamilyCong _ cs) ins (CFamilyIdxCong l ds ka kb kra krb) = case lookupVal sig l of
    Is (MkIdxFamilyDecl ks res _ _) -> case coEndsArgs sig g cs ds of
        Is2 as bs -> case shiftRevTys c as of
            Refl -> case shiftRevTys c bs of
                Refl -> case shiftParamsU c (revTys as) res of
                    Refl -> case shiftParamsU c (revTys bs) res of
                        Refl ->
                            CFamilyIdxCong
                                l
                                (coArgsWk sig c g cs ins ds)
                                (kargsWk sig c g as ks [] ins ka)
                                (kargsWk sig c g bs ks [] ins kb)
                                (kindWk sig c g (substParams (revTys as) res) ins kra)
                                (kindWk sig c g (substParams (revTys bs) res) ins krb)
coWk sig c g (CoCon d kos) ins (CCon ks k1 k2) = case coEndsArgs sig g kos ks of
    Is2 ts1 ts2 -> case shiftApplyTyArgs c (TCon d) ts1 of
        Refl -> case shiftApplyTyArgs c (TCon d) ts2 of
            Refl -> CCon (coArgsWk sig c g kos ins ks) (kindWk sig c g (tConApp d ts1) ins k1) (kindWk sig c g (tConApp d ts2) ins k2)
coWk sig c g (CoApp c1 c2) ins (CApp d1 d2 k1 k2) = case coEnds sig g c1 d1 of
    Is2 f1 f2 -> case coEnds sig g c2 d2 of
        Is2 a1 a2 ->
            CApp
                (coWk sig c g c1 ins d1)
                (coWk sig c g c2 ins d2)
                (kindWk sig c g (TApp f1 a1) ins k1)
                (kindWk sig c g (TApp f2 a2) ins k2)
coWk sig c g (CoAppE c1 c2) ins (CAppE d1 d2 de1 de2) = case coEnds sig g c1 d1 of
    Is2 f1 f2 -> case coEnds sig g c2 d2 of
        Is2 a1 a2 -> case shiftUnreflect c f1 of
            Refl -> case shiftUnreflect c f2 of
                Refl -> case shiftUnreflect c a1 of
                    Refl -> case shiftUnreflect c a2 of
                        Refl ->
                            CAppE
                                (coWk sig c g c1 ins d1)
                                (coWk sig c g c2 ins d2)
                                (tyWk sig c (relCtx g) (EApp (unreflect f1) (unreflect a1)) (insertRel g ins) de1)
                                (tyWk sig c (relCtx g) (EApp (unreflect f2) (unreflect a2)) (insertRel g ins) de2)
coWk sig c g (CoCApp c0 c1 c2) ins (CCApp d0 k1 k2) = case coEnds sig g c0 d0 of
    Is2 f1 f2 ->
        CCApp
            (coWk sig c g c0 ins d0)
            (kindWk sig c g (TCApp f1 c1) ins k1)
            (kindWk sig c g (TCApp f2 c2) ins k2)
coWk sig c g (CoAppL co) ins (CAppL hs d) = case coEnds sig g co d of
    Is2 (TApp f1 _) (TApp f2 _) ->
        CAppL (matchHeadsWk sig c g f1 f2 ins hs) (coWk sig c g co ins d)
coWk sig c g (CoAppR co) ins (CAppR hs d) = case coEnds sig g co d of
    Is2 (TApp f1 _) (TApp f2 _) ->
        CAppR (matchHeadsWk sig c g f1 f2 ins hs) (coWk sig c g co ins d)
coWk sig c g (CoPro d i ts kos) ins (CPro ks k1 k2) = case coEndsArgs sig g kos ks of
    Is2 fs1 fs2 -> CPro (coArgsWk sig c g kos ins ks) (kindWk sig c g (TPro d i ts fs1) ins k1) (kindWk sig c g (TPro d i ts fs2) ins k2)
coWk sig c g (CoStep e e') ins (CStep st de' de) = case shiftReflect c e' of
    Refl -> CStep (stepWk sig c (relCtx g) e (insertRel g ins) st) (tyWk sig c (relCtx g) e' (insertRel g ins) de') (tyWk sig c (relCtx g) e (insertRel g ins) de)
coWk sig c g (CoNth _ co) ins (CNthCon k eq1 eq2 l1 l2) = case coEnds sig g co k of
    Is2 u1 u2 ->
        CNthCon
            (coWk sig c g co ins k)
            (shiftTConSpine c u1 eq1)
            (shiftTConSpine c u2 eq2)
            (lookupShiftTy @c l1)
            (lookupShiftTy @c l2)
coWk sig c g (CoNth _ co) ins (CNthPro k l1 l2) = CNthPro (coWk sig c g co ins k) (lookupShiftTy @c l1) (lookupShiftTy @c l2)
coWk sig c g (CoCaseR q i k1 k2 r s ks) ins (CCaseR di dr ds dks dl du) = case coEnds sig g i di of
    Is2 i1 i2 -> case coEnds sig g r dr of
        Is2 r1 r2 -> case coEnds sig g s ds of
            Is2 s1 s2 -> case coEndsArgs sig g ks dks of
                Is2 as bs -> case shiftUnreflect c s1 of
                    Refl -> case shiftUnreflect c s2 of
                        Refl -> case shiftUnreflects c as of
                            Refl -> case shiftUnreflects c bs of
                                Refl ->
                                    CCaseR
                                        (coWk sig c g i ins di)
                                        (coWk sig c g r ins dr)
                                        (coWk sig c g s ins ds)
                                        (coArgsWk sig c g ks ins dks)
                                        (tyWk sig c (relCtx g) (retainedCaseTerm q i1 k1 r1 s1 as) (insertRel g ins) dl)
                                        (tyWk sig c (relCtx g) (retainedCaseTerm q i2 k2 r2 s2 bs) (insertRel g ins) du)
coWk sig c g (CoCase q r s ks) ins (CCase dr ds dks dl du) = case coEnds sig g r dr of
    Is2 r1 r2 -> case coEnds sig g s ds of
        Is2 s1 s2 -> case coEndsArgs sig g ks dks of
            Is2 as bs -> case shiftUnreflect c s1 of
                Refl -> case shiftUnreflect c s2 of
                    Refl -> case shiftUnreflects c as of
                        Refl -> case shiftUnreflects c bs of
                            Refl ->
                                CCase
                                    (coWk sig c g r ins dr)
                                    (coWk sig c g s ins ds)
                                    (coArgsWk sig c g ks ins dks)
                                    (tyWk sig c (relCtx g) (caseTerm q r1 s1 as) (insertRel g ins) dl)
                                    (tyWk sig c (relCtx g) (caseTerm q r2 s2 bs) (insertRel g ins) du)
coWk sig c g (CoCall f kos) ins (CCall ks d1 d2) = case coEndsArgs sig g kos ks of
    Is2 ts1 ts2 -> case shiftCall c f ts1 of
        Refl -> case shiftCall c f ts2 of
            Refl -> case shiftCallE c f ts1 of
                Refl -> case shiftCallE c f ts2 of
                    Refl -> CCall (coArgsWk sig c g kos ins ks) (tyWk sig c (relCtx g) (applyArgs f (unreflects ts1)) (insertRel g ins) d1) (tyWk sig c (relCtx g) (applyArgs f (unreflects ts2)) (insertRel g ins) d2)
coWk sig c g (CoMultMul c1 c2) ins (CMultMul d1 d2 kp1 kp2 kq1 kq2) = case coEnds sig g c1 d1 of
    Is2 p1 p2 -> case coEnds sig g c2 d2 of
        Is2 q1 q2 -> CMultMul (coWk sig c g c1 ins d1) (coWk sig c g c2 ins d2) (kindWk sig c g p1 ins kp1) (kindWk sig c g p2 ins kp2) (kindWk sig c g q1 ins kq1) (kindWk sig c g q2 ins kq2)
coWk sig c g (CoSelMult co) ins (CSelMult v1 v2 d) = case coEnds sig g co d of
    Is2 t1 t2 -> CSelMult (shiftFunView c t1 v1) (shiftFunView c t2 v2) (coWk sig c g co ins d)
coWk sig c g (CoSelMultR rco) ins (CSelMultR v1 v2 d) = case rcoEnds sig g rco d of
    Is2 t1 t2 -> CSelMultR (shiftFunView c t1 v1) (shiftFunView c t2 v2) (rcoWk sig c g rco ins d)
coWk sig c g (CoArr _ m cpi c1 c2) ins (CArr km dpi kpi1 kpi2 d1 ka1 ka2 d2 kb1 kb2) = case coEnds sig g cpi dpi of
    Is2 mp1 mp2 -> case coEnds sig g c1 d1 of
        Is2 a1 a2 -> case coEnds sig g c2 d2 of
            Is2 b1 b2 ->
                CArr
                    (kindWk sig c g m ins km)
                    (coWk sig c g cpi ins dpi)
                    (kindWk sig c g mp1 ins kpi1)
                    (kindWk sig c g mp2 ins kpi2)
                    (coWk sig c g c1 ins d1)
                    (runtimeWk sig c g a1 ins ka1)
                    (runtimeWk sig c g a2 ins ka2)
                    (coWk sig c g c2 ins d2)
                    (runtimeWk sig c g b1 ins kb1)
                    (runtimeWk sig c g b2 ins kb2)
coWk sig c g (CoAll _ m k co) ins (CAll km wk kb1 kb2 d) = case coEnds sig (EType k : g) co d of
    Is2 b1 b2 ->
        CAll
            (kindWk sig c g m ins km)
            (wfKindWk sig c g k ins wk)
            (kindWk sig (Succ c) (EType k : g) b1 (InsS ins) kb1)
            (kindWk sig (Succ c) (EType k : g) b2 (InsS ins) kb2)
            (coWk sig (Succ c) (EType k : g) co (InsS ins) d)
coWk sig c g (CoAllD _ cm kco cb) ins (CAllD skt dm km1 km2 dk wk1 wk2 kb1 kb2 db) = case coEnds sig g cm dm of
    Is2 mf1 mf2 -> case kcoEnds sig g kco dk of
        Is2 k1 k2 -> case coEnds sig (EType k1 : g) cb db of
            Is2 b1 b2 -> case shiftAllDRight c k1 kco b2 of
                Refl ->
                    CAllD
                        (shiftSameKindTag c k1 k2 skt)
                        (coWk sig c g cm ins dm)
                        (kindWk sig c g mf1 ins km1)
                        (kindWk sig c g mf2 ins km2)
                        (kcoWk sig c g kco ins dk)
                        (wfKindWk sig c g k1 ins wk1)
                        (wfKindWk sig c g k2 ins wk2)
                        (kindWk sig (Succ c) (EType k1 : g) b1 (InsS ins) kb1)
                        (kindWk sig (Succ c) (EType k1 : g) b2 (InsS ins) kb2)
                        (coWk sig (Succ c) (EType k1 : g) cb (InsS ins) db)
coWk sig c g (CoExists _ scoped) ins (CExists d h1 h2) = case coEnds sig g scoped d of
    Is2 (TAll _ _ k1 b1) (TAll _ _ k2 b2) ->
        CExists
            (coWk sig c g scoped ins d)
            (kindWk sig c g (TAll ModeP (TTm (EMatch Unmatchable)) k1 b1) ins h1)
            (kindWk sig c g (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) ins h2)
coWk sig c g (CoPi tm vl vr mp a co) ins (CPi v kpi ka k1 k2 d) = case coEnds sig (ERet a : g) co d of
    Is2 b1 b2 -> case shiftRetFun c tm vl mp a b1 of
        Refl -> case shiftRetFun c tm vr mp a b2 of
            Refl ->
                CPi
                    v
                    (kindWk sig c g mp ins kpi)
                    (kindWk sig c g a ins ka)
                    (kindWk sig (Succ c) (ERet a : g) b1 (InsS ins) k1)
                    (kindWk sig (Succ c) (ERet a : g) b2 (InsS ins) k2)
                    (coWk sig (Succ c) (ERet a : g) co (InsS ins) d)
coWk sig c g (CoPiD tm vl vr cpi c1 c2) ins (CPiD v dpi kpi1 kpi2 d1 ka1 ka2 k1 k2 d2) = case coEnds sig g cpi dpi of
    Is2 mp1 mp2 -> case coEnds sig g c1 d1 of
        Is2 a1 a2 -> case coEnds sig (ERet a1 : g) c2 d2 of
            Is2 b1 b2 -> case shiftRetFun c tm vl mp1 a1 b1 of
                Refl -> case shiftRetFun c tm vr mp2 a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1)))) of
                    Refl -> case shiftPiDRight c c1 b2 of
                        Refl ->
                            CPiD
                                v
                                (coWk sig c g cpi ins dpi)
                                (kindWk sig c g mp1 ins kpi1)
                                (kindWk sig c g mp2 ins kpi2)
                                (coWk sig c g c1 ins d1)
                                (kindWk sig c g a1 ins ka1)
                                (kindWk sig c g a2 ins ka2)
                                (kindWk sig (Succ c) (ERet a1 : g) b1 (InsS ins) k1)
                                (kindWk sig (Succ c) (ERet a1 : g) b2 (InsS ins) k2)
                                (coWk sig (Succ c) (ERet a1 : g) c2 (InsS ins) d2)
coWk sig c g (CoCoArr e1 e2 b) ins (CCoArr kt1 ks1 kt2 ks2 kb1 kb2 d1 d2 db ad) = case coEnds sig g e1 d1 of
    Is2 t1 t2 -> case coEnds sig g e2 d2 of
        Is2 s1 s2 -> case coEnds sig (ECoer t1 s1 : g) b db of
            Is2 b1 b2 -> case shiftCoArrRight c e1 e2 b2 of
                Refl ->
                    CCoArr
                        (kindWk sig c g t1 ins kt1)
                        (kindWk sig c g s1 ins ks1)
                        (kindWk sig c g t2 ins kt2)
                        (kindWk sig c g s2 ins ks2)
                        (kindWk sig (Succ c) (ECoer t1 s1 : g) b1 (InsS ins) kb1)
                        (kindWk sig (Succ c) (ECoer t1 s1 : g) b2 (InsS ins) kb2)
                        (coWk sig c g e1 ins d1)
                        (coWk sig c g e2 ins d2)
                        (coWk sig (Succ c) (ECoer t1 s1 : g) b (InsS ins) db)
                        (devoidShift (Succ c) (True : []) b ad)
coWk sig c g (CoPiDom co) ins (CPiDom d) = CPiDom (coWk sig c g co ins d)
coWk sig c g (CoDom co) ins (CDom v1 v2 d) = case coEnds sig g co d of
    Is2 t1 t2 -> CDom (shiftFunView c t1 v1) (shiftFunView c t2 v2) (coWk sig c g co ins d)
coWk sig c g (CoCod co) ins (CCod d) = CCod (coWk sig c g co ins d)
coWk sig c g (CoInst co arg) ins (CInst d darg kt1 kt2) = case coEnds sig g co d of
    Is2 (TAll _ _ _ b1) (TAll _ _ _ b2) -> case coEnds sig g arg darg of
        Is2 t1 t2 -> case shiftInstTy Zero c LEZero (typeRepl t1) b1 of
            Refl -> case shiftInstTy Zero c LEZero (typeRepl t2) b2 of
                Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t1) of
                    Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t2) of
                        Refl -> case shiftUnreflect c t1 of
                            Refl -> case shiftUnreflect c t2 of
                                Refl -> CInst (coWk sig c g co ins d) (coWk sig c g arg ins darg) (kindWk sig c g t1 ins kt1) (kindWk sig c g t2 ins kt2)
coWk sig c g (CoInstR co arg) ins (CInstR d darg kt1 kt2) = case coEnds sig g co d of
    Is2 (TPi _ _ _ _ b1) (TPi _ _ _ _ b2) -> case coEnds sig g arg darg of
        Is2 t1 t2 -> case shiftInstTy Zero c LEZero (typeRepl t1) b1 of
            Refl -> case shiftInstTy Zero c LEZero (typeRepl t2) b2 of
                Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t1) of
                    Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t2) of
                        Refl -> case shiftUnreflect c t1 of
                            Refl -> case shiftUnreflect c t2 of
                                Refl -> CInstR (coWk sig c g co ins d) (coWk sig c g arg ins darg) (kindWk sig c g t1 ins kt1) (kindWk sig c g t2 ins kt2)
coWk sig c g (CoCoInst co c1 c2) ins (CCoInst d d1 d2) = case coEnds sig g co d of
    Is2 (TCoArr _ _ _ _ b1) (TCoArr _ _ _ _ b2) -> case shiftInstTy Zero c LEZero (coerRepl c1) b1 of
        Refl -> case shiftInstTy Zero c LEZero (coerRepl c2) b2 of
            Refl -> CCoInst (coWk sig c g co ins d) (coWk sig c g c1 ins d1) (coWk sig c g c2 ins d2)
coWk sig c g (CoGReflFun t co) ins (CGReflFun kt) = CGReflFun (kindWk sig c g (TCast t co) ins kt)
coWk sig c g (CoGRefl t co) ins (CGRefl kt d kc) = case shiftUnreflect c t of
    Refl -> CGRefl (kindWk sig c g t ins kt) (coWk sig c g co ins d) (kindWk sig c g (TTm (ECast (unreflect t) co)) ins kc)
coWk sig c g (CoFieldR j k xs kos es rco) ins (CFieldR r eqSp1 eqSp2 ld lc sl1 sl2 sa ok eq1 eq2) = case rcoEnds sig g rco r of
    Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eqSp1 of
        Is2 _ ts1 -> case isConSpineVal (tConSpine u2) eqSp2 of
            Is2 _ ts2 -> case algKinds sig ld of
                Is ks -> case sameLenKindsShift c ks ts1 of
                    Refl -> case sameLenKindsShift c ks ts2 of
                        Refl -> case slotVal sig ld lc sa of
                            Is2 slots _ -> case shiftRevTys c ts1 of
                                Refl -> case shiftRevTys c ts2 of
                                    Refl -> case shiftPushXsOrdR c (slotOrder slots) j rco xs Zero xs kos es of
                                        Refl -> case shiftPushKosOrdR c (slotOrder slots) j rco xs Zero kos es kos es of
                                            Refl -> case shiftPushEsOrdR c (slotOrder slots) j rco xs Zero kos es kos es of
                                                Refl ->
                                                    CFieldR
                                                        (rcoWk sig c g rco ins r)
                                                        (shiftTConSpine c u1 eqSp1)
                                                        (shiftTConSpine c u2 eqSp2)
                                                        ld
                                                        lc
                                                        sl1
                                                        sl2
                                                        sa
                                                        (slotsOkWk sig c g slots xs kos es (revTys ts1) ins ok)
                                                        (shiftInstSlotAt c slots k (revTys ts1) xs kos es eq1)
                                                        ( shiftInstSlotAt
                                                            c
                                                            slots
                                                            k
                                                            (revTys ts2)
                                                            (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
                                                            (pushKosOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                                                            (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                                                            eq2
                                                        )
coWk sig c g (CoCoArrL rco) ins (CCoArrL r) = CCoArrL (rcoWk sig c g rco ins r)
coWk sig c g (CoCoArrR rco) ins (CCoArrR r) = CCoArrR (rcoWk sig c g rco ins r)
coWk sig c g (CoKindDom kco) ins (CKindDom dk) = CKindDom (kcoWk sig c g kco ins dk)
coWk sig c g (CoKindDom kco) ins (CKindDomSort dk) = CKindDomSort (kcoWk sig c g kco ins dk)
coWk sig c g (CoLam _ mp ca cb) ins (CLam kpi da cr1 cr2 ka1 ka2 db du1 fr1 kb1 du2 fr2 kb2) = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig (ETerm a1 : g) cb db of
        Is2 u1 u2 -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u1) du1 of
            Is b1 -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u2) du2 of
                Is b2 -> case shiftUnreflect (Succ c) u1 of
                    Refl -> case shiftUnreflect (Succ c) u2 of
                        Refl -> case shiftLamBody c ca (unreflect u2) of
                            Refl -> case shiftInstTy Zero c LEZero (coerRepl (CoRefl unitBody)) b1 of
                                Refl -> case shiftInstTy Zero c LEZero (coerRepl (CoRefl unitBody)) b2 of
                                    Refl ->
                                        CLam
                                            (kindWk sig c g mp ins kpi)
                                            (coWk sig c g ca ins da)
                                            (isConcreteRepShift @c cr1)
                                            (isConcreteRepShift @c cr2)
                                            (kindWk sig c g a1 ins ka1)
                                            (kindWk sig c g a2 ins ka2)
                                            (coWk sig (Succ c) (ETerm a1 : g) cb (InsS ins) db)
                                            (tyWk sig (Succ c) (ETerm a1 : relCtx g) (unreflect u1) (InsS (insertRel g ins)) du1)
                                            (freshShiftTy (Succ c) fr1)
                                            (runtimeWk sig c g (lowerTy b1) ins kb1)
                                            (tyWk sig (Succ c) (ETerm a1 : relCtx g) (unreflect u2) (InsS (insertRel g ins)) du2)
                                            (freshShiftTy (Succ c) fr2)
                                            (runtimeWk sig c g (lowerTy b2) ins kb2)
coWk sig c g (CoLamR _ _ _ mp ca cb) ins (CLamR v kpi da ka1 ka2 db kr1 du1 kr2 du2) = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig (ERet a1 : g) cb db of
        Is2 u1 u2 -> case shiftUnreflect (Succ c) u1 of
            Refl -> case shiftUnreflect (Succ c) u2 of
                Refl -> case shiftLamBody c ca (unreflect u2) of
                    Refl -> case typeOfD sig (ERet a1 : relCtx g) (unreflect u1) du1 of
                        Is r1 -> case typeOfD sig (ERet a1 : relCtx g) (unreflect u2) du2 of
                            Is r2 ->
                                CLamR
                                    v
                                    (kindWk sig c g mp ins kpi)
                                    (coWk sig c g ca ins da)
                                    (kindWk sig c g a1 ins ka1)
                                    (kindWk sig c g a2 ins ka2)
                                    (coWk sig (Succ c) (ERet a1 : g) cb (InsS ins) db)
                                    (kindWk sig (Succ c) (ERet a1 : relCtx g) r1 (InsS (insertRel g ins)) kr1)
                                    (tyWk sig (Succ c) (ERet a1 : relCtx g) (unreflect u1) (InsS (insertRel g ins)) du1)
                                    (kindWk sig (Succ c) (ERet a1 : relCtx g) r2 (InsS (insertRel g ins)) kr2)
                                    (tyWk sig (Succ c) (ERet a1 : relCtx g) (unreflect u2) (InsS (insertRel g ins)) du2)
coWk sig c g (CoTLam _ kco cb) ins (CTLam skt dk wk1 wk2 db kr1 du1 kr2 du2) = case kcoEnds sig g kco dk of
    Is2 k1 k2 -> case coEnds sig (EType k1 : g) cb db of
        Is2 u1 u2 -> case shiftUnreflect (Succ c) u1 of
            Refl -> case shiftUnreflect (Succ c) u2 of
                Refl -> case shiftTLamBody c k1 kco (unreflect u2) of
                    Refl -> case typeOfD sig (EType k1 : relCtx g) (unreflect u1) du1 of
                        Is r1 -> case typeOfD sig (EType k1 : relCtx g) (unreflect u2) du2 of
                            Is r2 ->
                                CTLam
                                    (shiftSameKindTag c k1 k2 skt)
                                    (kcoWk sig c g kco ins dk)
                                    (wfKindWk sig c g k1 ins wk1)
                                    (wfKindWk sig c g k2 ins wk2)
                                    (coWk sig (Succ c) (EType k1 : g) cb (InsS ins) db)
                                    (kindWk sig (Succ c) (EType k1 : relCtx g) r1 (InsS (insertRel g ins)) kr1)
                                    (tyWk sig (Succ c) (EType k1 : relCtx g) (unreflect u1) (InsS (insertRel g ins)) du1)
                                    (kindWk sig (Succ c) (EType k1 : relCtx g) r2 (InsS (insertRel g ins)) kr2)
                                    (tyWk sig (Succ c) (EType k1 : relCtx g) (unreflect u2) (InsS (insertRel g ins)) du2)
coWk sig c g (CoCoLam e1 e2 cb) ins (CCoLam kt1 ks1 kt2 ks2 d1 d2 db ad kr1 du1 kr2 du2) = case coEnds sig g e1 d1 of
    Is2 t1 t2 -> case coEnds sig g e2 d2 of
        Is2 s1 s2 -> case coEnds sig (ECoer t1 s1 : g) cb db of
            Is2 u1 u2 -> case shiftUnreflect (Succ c) u1 of
                Refl -> case shiftUnreflect (Succ c) u2 of
                    Refl -> case shiftCoLamBody c e1 e2 (unreflect u2) of
                        Refl -> case typeOfD sig (ECoer t1 s1 : relCtx g) (unreflect u1) du1 of
                            Is r1 -> case typeOfD sig (ECoer t1 s1 : relCtx g) (unreflect u2) du2 of
                                Is r2 ->
                                    CCoLam
                                        (kindWk sig c g t1 ins kt1)
                                        (kindWk sig c g s1 ins ks1)
                                        (kindWk sig c g t2 ins kt2)
                                        (kindWk sig c g s2 ins ks2)
                                        (coWk sig c g e1 ins d1)
                                        (coWk sig c g e2 ins d2)
                                        (coWk sig (Succ c) (ECoer t1 s1 : g) cb (InsS ins) db)
                                        (devoidShift (Succ c) (True : []) cb ad)
                                        (kindWk sig (Succ c) (ECoer t1 s1 : relCtx g) r1 (InsS (insertRel g ins)) kr1)
                                        (tyWk sig (Succ c) (ECoer t1 s1 : relCtx g) (unreflect u1) (InsS (insertRel g ins)) du1)
                                        (kindWk sig (Succ c) (ECoer t1 s1 : relCtx g) r2 (InsS (insertRel g ins)) kr2)
                                        (tyWk sig (Succ c) (ECoer t1 s1 : relCtx g) (unreflect u2) (InsS (insertRel g ins)) du2)
coWk sig c g (CoFix ca cb) ins (CFix da ka1 ka2 db du1 du2) = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig (ETerm a1 : g) cb db of
        Is2 u1 u2 -> case shiftUnreflect (Succ c) u1 of
            Refl -> case shiftUnreflect (Succ c) u2 of
                Refl -> case shiftFixBody c ca (unreflect u2) of
                    Refl -> case shiftShiftTy (LEZero :: LE Zero c) a1 of
                        Refl ->
                            CFix
                                (coWk sig c g ca ins da)
                                (kindWk sig c g a1 ins ka1)
                                (kindWk sig c g a2 ins ka2)
                                (coWk sig (Succ c) (ETerm a1 : g) cb (InsS ins) db)
                                (tyWk sig (Succ c) (ETerm a1 : relCtx g) (unreflect u1) (InsS (insertRel g ins)) du1)
                                (tyWk sig (Succ c) (ETerm a1 : relCtx g) (unreflect u2) (InsS (insertRel g ins)) du2)
coWk sig c g (CoLet mp ca ce cb) ins (CLet kpi da ka1 ka2 de dv1 dv2 db du1 fr1 li1 du2 fr2 li2) = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig g ce de of
        Is2 v1 v2 -> case coEnds sig (ETerm a1 : g) cb db of
            Is2 u1 u2 -> case shiftUnreflect c v1 of
                Refl -> case shiftUnreflect c v2 of
                    Refl -> case shiftUnreflect (Succ c) u1 of
                        Refl -> case shiftUnreflect (Succ c) u2 of
                            Refl -> case shiftLamBody c ca (unreflect u2) of
                                Refl ->
                                    CLet
                                        (kindWk sig c g mp ins kpi)
                                        (coWk sig c g ca ins da)
                                        (kindWk sig c g a1 ins ka1)
                                        (kindWk sig c g a2 ins ka2)
                                        (coWk sig c g ce ins de)
                                        (tyWk sig c (relCtx g) (unreflect v1) (insertRel g ins) dv1)
                                        (tyWk sig c (relCtx g) (unreflect v2) (insertRel g ins) dv2)
                                        (coWk sig (Succ c) (ETerm a1 : g) cb (InsS ins) db)
                                        (tyWk sig (Succ c) (ETerm a1 : relCtx g) (unreflect u1) (InsS (insertRel g ins)) du1)
                                        (freshShiftTy (Succ c) fr1)
                                        (letIndexShift c mp (unreflect u1) li1)
                                        (tyWk sig (Succ c) (ETerm a1 : relCtx g) (unreflect u2) (InsS (insertRel g ins)) du2)
                                        (freshShiftTy (Succ c) fr2)
                                        (letIndexShift c mp (unreflect u2) li2)
coWk sig c g (CoAbsurd dr c1 c2) ins (CAbsurd ddr kr1 kr2 dc1 ap1 dc2 ap2) = case coEnds sig g dr ddr of
    Is2 r1 r2 ->
        CAbsurd
            (coWk sig c g dr ins ddr)
            (runtimeWk sig c g r1 ins kr1)
            (runtimeWk sig c g r2 ins kr2)
            (coWk sig c (relCtx g) c1 (insertRel g ins) dc1)
            (apartShift @c ap1)
            (coWk sig c (relCtx g) c2 (insertRel g ins) dc2)
            (apartShift @c ap2)
coWk sig c g (CoTypeHead _ cr) ins (CTypeHead dr kr1 kr2) = case coEnds sig g cr dr of
    Is2 r1 r2 -> CTypeHead (coWk sig c g cr ins dr) (kindWk sig c g r1 ins kr1) (kindWk sig c g r2 ins kr2)
coWk sig c g (CoTypeHeadRep co) ins (CTypeHeadRep d) = CTypeHeadRep (coWk sig c g co ins d)
coWk sig c g (CoRepBoxed cl) ins (CRepBoxed dl kl1 kl2) = case coEnds sig g cl dl of
    Is2 l1 l2 -> CRepBoxed (coWk sig c g cl ins dl) (kindWk sig c g l1 ins kl1) (kindWk sig c g l2 ins kl2)
coWk sig c g (CoRepBoxedLev co) ins (CRepBoxedLev d) = CRepBoxedLev (coWk sig c g co ins d)
coWk sig c g (CoRepTuple cs) ins (CRepTuple dcs krs1 krs2) = case coEndsArgs sig g cs dcs of
    Is2 rs1 rs2 -> CRepTuple (coArgsWk sig c g cs ins dcs) (krepTysWk sig c g rs1 ins krs1) (krepTysWk sig c g rs2 ins krs2)
coWk sig c g (CoRepTupleNth _ co) ins (CRepTupleNth d l1 l2) = CRepTupleNth (coWk sig c g co ins d) (lookupShiftTy @c l1) (lookupShiftTy @c l2)
coWk sig c g (CoRepSum cs) ins (CRepSum dcs krs1 krs2) = case coEndsArgs sig g cs dcs of
    Is2 rs1 rs2 -> CRepSum (coArgsWk sig c g cs ins dcs) (krepTysWk sig c g rs1 ins krs1) (krepTysWk sig c g rs2 ins krs2)
coWk sig c g (CoRepSumNth _ co) ins (CRepSumNth d l1 l2) = CRepSumNth (coWk sig c g co ins d) (lookupShiftTy @c l1) (lookupShiftTy @c l2)
coWk sig c g (CoStatePrim cs) ins (CStatePrim ds ks1 ks2) = case coEnds sig g cs ds of
    Is2 s1 s2 -> CStatePrim (coWk sig c g cs ins ds) (kindWk sig c g s1 ins ks1) (kindWk sig c g s2 ins ks2)
coWk sig c g (CoStatePrimDom co) ins (CStatePrimDom d) = CStatePrimDom (coWk sig c g co ins d)
coWk sig c g (CoUTuple crs cts) ins (CUTuple dcrs dcts ku1 ku2) = case coEndsArgs sig g crs dcrs of
    Is2 rs1 rs2 -> case coEndsArgs sig g cts dcts of
        Is2 ts1 ts2 -> CUTuple (coArgsWk sig c g crs ins dcrs) (coArgsWk sig c g cts ins dcts) (kutupleTysWk sig c g rs1 ts1 ins ku1) (kutupleTysWk sig c g rs2 ts2 ins ku2)
coWk sig c g (CoUTupleRepNth _ co) ins (CUTupleRepNth d l1 l2) = CUTupleRepNth (coWk sig c g co ins d) (lookupShiftTy @c l1) (lookupShiftTy @c l2)
coWk sig c g (CoUTupleElemNth _ co) ins (CUTupleElemNth d l1 l2) = CUTupleElemNth (coWk sig c g co ins d) (lookupShiftTy @c l1) (lookupShiftTy @c l2)
coWk sig c g (CoUSum crs cts) ins (CUSum dcrs dcts ku1 ku2) = case coEndsArgs sig g crs dcrs of
    Is2 rs1 rs2 -> case coEndsArgs sig g cts dcts of
        Is2 ts1 ts2 -> CUSum (coArgsWk sig c g crs ins dcrs) (coArgsWk sig c g cts ins dcts) (kutupleTysWk sig c g rs1 ts1 ins ku1) (kutupleTysWk sig c g rs2 ts2 ins ku2)
coWk sig c g (CoUSumRepNth _ co) ins (CUSumRepNth d l1 l2) = CUSumRepNth (coWk sig c g co ins d) (lookupShiftTy @c l1) (lookupShiftTy @c l2)
coWk sig c g (CoUSumElemNth _ co) ins (CUSumElemNth d l1 l2) = CUSumElemNth (coWk sig c g co ins d) (lookupShiftTy @c l1) (lookupShiftTy @c l2)
coWk sig c g (CoSizeUp co) ins (CSizeUp d ki1 ki2) = case coEnds sig g co d of
    Is2 i1 i2 -> CSizeUp (coWk sig c g co ins d) (kindWk sig c g i1 ins ki1) (kindWk sig c g i2 ins ki2)
coWk sig c g (CoSizeUpDom co) ins (CSizeUpDom d) = CSizeUpDom (coWk sig c g co ins d)
coWk sig c g (CoSizeMax c1 c2) ins (CSizeMax d1 d2 ki1 ki2 kj1 kj2) = case coEnds sig g c1 d1 of
    Is2 i1 i2 -> case coEnds sig g c2 d2 of
        Is2 j1 j2 -> CSizeMax (coWk sig c g c1 ins d1) (coWk sig c g c2 ins d2) (kindWk sig c g i1 ins ki1) (kindWk sig c g i2 ins ki2) (kindWk sig c g j1 ins kj1) (kindWk sig c g j2 ins kj2)
coWk sig c g (CoSizeFin co) ins (CSizeFin d ki1 ki2) = case coEnds sig g co d of
    Is2 i1 i2 -> CSizeFin (coWk sig c g co ins d) (kindWk sig c g i1 ins ki1) (kindWk sig c g i2 ins ki2)
coWk sig c g (CoSizeFinDom co) ins (CSizeFinDom d) = CSizeFinDom (coWk sig c g co ins d)
coWk sig c g (CoSizeLt s c1 c2) ins (CSizeLt d1 d2 ki1 ki2 kj1 kj2) = case shiftSizeSortKind c s of
    Refl -> case coEnds sig g c1 d1 of
        Is2 i1 i2 -> case coEnds sig g c2 d2 of
            Is2 j1 j2 -> CSizeLt (coWk sig c g c1 ins d1) (coWk sig c g c2 ins d2) (kindWk sig c g i1 ins ki1) (kindWk sig c g i2 ins ki2) (kindWk sig c g j1 ins kj1) (kindWk sig c g j2 ins kj2)
coWk sig c g (CoSizeLe s c1 c2) ins (CSizeLe d1 d2 ki1 ki2 kj1 kj2) = case shiftSizeSortKind c s of
    Refl -> case coEnds sig g c1 d1 of
        Is2 i1 i2 -> case coEnds sig g c2 d2 of
            Is2 j1 j2 -> CSizeLe (coWk sig c g c1 ins d1) (coWk sig c g c2 ins d2) (kindWk sig c g i1 ins ki1) (kindWk sig c g i2 ins ki2) (kindWk sig c g j1 ins kj1) (kindWk sig c g j2 ins kj2)
coWk sig c g (CoSizeOrdL co) ins (CSizeOrdLtL d) = CSizeOrdLtL (coWk sig c g co ins d)
coWk sig c g (CoSizeOrdL co) ins (CSizeOrdLeL d) = CSizeOrdLeL (coWk sig c g co ins d)
coWk sig c g (CoSizeOrdR co) ins (CSizeOrdLtR d) = CSizeOrdLtR (coWk sig c g co ins d)
coWk sig c g (CoSizeOrdR co) ins (CSizeOrdLeR d) = CSizeOrdLeR (coWk sig c g co ins d)
coWk sig c g (CoSizeSub c1 c2) ins (CSizeSub d1 d2 ka1 ka2 kb1 kb2) = case coEnds sig g c1 d1 of
    Is2 a1 a2 -> case coEnds sig g c2 d2 of
        Is2 b1 b2 -> CSizeSub (coWk sig c g c1 ins d1) (coWk sig c g c2 ins d2) (kindWk sig c g a1 ins ka1) (kindWk sig c g a2 ins ka2) (kindWk sig c g b1 ins kb1) (kindWk sig c g b2 ins kb2)
coWk sig c g (CoSizeSubL co) ins (CSizeSubL d) = CSizeSubL (coWk sig c g co ins d)
coWk sig c g (CoSizeSubR co) ins (CSizeSubR d) = CSizeSubR (coWk sig c g co ins d)
coWk sig c g (CoDelayed s c1 c2) ins (CDelayed d1 d2 kmf1 kmf2 ki1 ki2 kf1 kf2) = case shiftSizeSortKind c s of
    Refl -> case coEnds sig g c1 d1 of
        Is2 i1 i2 -> case coEnds sig g c2 d2 of
            Is2 f1 f2 -> case kindOfD sig g f1 kf1 of
                Is (KFun mf1 _ _) -> case kindOfD sig g f2 kf2 of
                    Is (KFun mf2 _ _) ->
                        CDelayed
                            (coWk sig c g c1 ins d1)
                            (coWk sig c g c2 ins d2)
                            (kindWk sig c g mf1 ins kmf1)
                            (kindWk sig c g mf2 ins kmf2)
                            (kindWk sig c g i1 ins ki1)
                            (kindWk sig c g i2 ins ki2)
                            (kindWk sig c g f1 ins kf1)
                            (kindWk sig c g f2 ins kf2)
coWk sig c g (CoDelayedSize rco) ins (CDelayedSize d) = CDelayedSize (rcoWk sig c g rco ins d)
coWk sig c g (CoDelayedFn rco) ins (CDelayedFn d) = CDelayedFn (rcoWk sig c g rco ins d)
coWk sig c g (CoSizeArr c1 c2) ins (CSizeArr d1 d2 kp1 kp2 kb1 kb2) = case coEnds sig g c1 d1 of
    Is2 p1 p2 -> case coEnds sig g c2 d2 of
        Is2 b1 b2 -> CSizeArr (coWk sig c g c1 ins d1) (coWk sig c g c2 ins d2) (kindWk sig c g p1 ins kp1) (kindWk sig c g p2 ins kp2) (kindWk sig c g b1 ins kb1) (kindWk sig c g b2 ins kb2)
coWk sig c g (CoSizeArrDom rco) ins (CSizeArrDom d) = CSizeArrDom (rcoWk sig c g rco ins d)
coWk sig c g (CoSizeArrCod co) ins (CSizeArrCod d) = CSizeArrCod (coWk sig c g co ins d)

-- | 'coWk' on each coercion of a list.
coArgsWk ::
    forall en g' ts1 ts2.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (kos :: List Co) ->
    Insert c en g g' ->
    CoArgs sig g kos ts1 ts2 ->
    CoArgs sig g' (shiftCos c kos) (shiftTys c ts1) (shiftTys c ts2)
coArgsWk _ _ _ [] _ CoArgsNil = CoArgsNil
coArgsWk sig c g (co : kos) ins (CoArgsCons k ks) = CoArgsCons (coWk sig c g co ins k) (coArgsWk sig c g kos ins ks)

-- | Weakening for representational coercions.
rcoWk ::
    forall en g' t1 t2.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (rco :: RCo) ->
    Insert c en g g' ->
    RCoHas sig g rco t1 t2 ->
    RCoHas sig g' (shiftRCo c rco) (shiftTy c t1) (shiftTy c t2)
rcoWk sig c g (RCoPackPush _ _ pkg@(EPack (TExists _ k1 b1) w e) co) ins (RCPackKind v dp kt dc) = case rcoEnds sig g co dc of
    Is2 _ target@(TExists _ k2 b2) ->
        RCPackKind (valueWk sig c g e ins v) (tyWk sig c g pkg ins dp) (kindWk sig c g target ins kt) (rcoWk sig c g co ins dc)
rcoWk sig c g (RCoPackPush _ _ pkg@(EPack (TExists _ k1 b1) w e) co) ins (RCPackField v skt dp kt dc) = case rcoEnds sig g co dc of
    Is2 _ target@(TExists _ k2 b2) ->
        let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
         in case shiftWitnessInst c w b1 of
                Refl -> case shiftPackInst c k2 w marker b2 of
                    Refl -> RCPackField (valueWk sig c g e ins v) (shiftSameKindTag c k1 k2 skt) (tyWk sig c g pkg ins dp) (kindWk sig c g target ins kt) (rcoWk sig c g co ins dc)
rcoWk sig c g (RCoReplay _ _ orig cur) ins (RCReplay trk obs dp dq kw tr) =
    case typeOfD sig g orig dp of
        Is schema@(TExists _ _ b) -> case witnessOfPack cur schema obs of
            Is w -> case shiftWitnessInst c w b of
                Refl -> case shiftWitnessInst c (THidden orig) b of
                    Refl -> RCReplay (shiftKindTRK @c trk) (witnessWk sig c g cur schema ins obs) (tyWk sig c g orig ins dp) (tyWk sig c g cur ins dq) (kindWk sig c g w ins kw) (traceWk sig c g orig ins tr)
rcoWk sig c g (RCoRefl t) ins (RCRefl h) = RCRefl (kindWk sig c g t ins h)
rcoWk sig c g (RCoSym r) ins (RCSym d) = RCSym (rcoWk sig c g r ins d)
rcoWk sig c g (RCoTrans r1 r2) ins (RCTrans d1 d2) = RCTrans (rcoWk sig c g r1 ins d1) (rcoWk sig c g r2 ins d2)
rcoWk sig c g (RCoSub co) ins (RCSub d) = RCSub (coWk sig c g co ins d)
rcoWk sig c g (RCoRCoArrR rco) ins (RCCoArrRR r) = RCCoArrRR (rcoWk sig c g rco ins r)
rcoWk sig c g (RCoRCoArrL rco) ins (RCCoArrLR r) = RCCoArrLR (rcoWk sig c g rco ins r)
rcoWk _ _ g (RCoVar _) ins (RCVar l) = RCVar (lookupWk g ins l)
rcoWk sig c g (RCoNew d ts) ins (RCNew ld ka) = case lookupVal sig ld of
    Is decl -> case decl of
        MkNewDecl ks rep -> case shiftRevTys c ts of
            Refl -> case shiftParamsU c (revTys ts) rep of
                Refl -> case shiftApplyTyArgs c (TCon d) ts of
                    Refl -> RCNew ld (kargsWk sig c g ts ks [] ins ka)
rcoWk sig c g (RCoArr _ m cpi r1 r2) ins (RCArr km dpi kpi1 kpi2 d1 ka1 ka2 d2 kb1 kb2) = case coEnds sig g cpi dpi of
    Is2 mp1 mp2 -> case rcoEnds sig g r1 d1 of
        Is2 a1 a2 -> case rcoEnds sig g r2 d2 of
            Is2 b1 b2 ->
                RCArr
                    (kindWk sig c g m ins km)
                    (coWk sig c g cpi ins dpi)
                    (kindWk sig c g mp1 ins kpi1)
                    (kindWk sig c g mp2 ins kpi2)
                    (rcoWk sig c g r1 ins d1)
                    (runtimeWk sig c g a1 ins ka1)
                    (runtimeWk sig c g a2 ins ka2)
                    (rcoWk sig c g r2 ins d2)
                    (runtimeWk sig c g b1 ins kb1)
                    (runtimeWk sig c g b2 ins kb2)
rcoWk sig c g (RCoAll _ m k r) ins (RCAll km wk kb1 kb2 d) = case rcoEnds sig (EType k : g) r d of
    Is2 b1 b2 ->
        RCAll
            (kindWk sig c g m ins km)
            (wfKindWk sig c g k ins wk)
            (kindWk sig (Succ c) (EType k : g) b1 (InsS ins) kb1)
            (kindWk sig (Succ c) (EType k : g) b2 (InsS ins) kb2)
            (rcoWk sig (Succ c) (EType k : g) r (InsS ins) d)
rcoWk sig c g (RCoAllD _ cm kco rb) ins (RCAllD skt dm km1 km2 dk wk1 wk2 kb1 kb2 db) = case coEnds sig g cm dm of
    Is2 mf1 mf2 -> case kcoEnds sig g kco dk of
        Is2 k1 k2 -> case rcoEnds sig (EType k1 : g) rb db of
            Is2 b1 b2 -> case shiftAllDRight c k1 kco b2 of
                Refl ->
                    RCAllD
                        (shiftSameKindTag c k1 k2 skt)
                        (coWk sig c g cm ins dm)
                        (kindWk sig c g mf1 ins km1)
                        (kindWk sig c g mf2 ins km2)
                        (kcoWk sig c g kco ins dk)
                        (wfKindWk sig c g k1 ins wk1)
                        (wfKindWk sig c g k2 ins wk2)
                        (kindWk sig (Succ c) (EType k1 : g) b1 (InsS ins) kb1)
                        (kindWk sig (Succ c) (EType k1 : g) b2 (InsS ins) kb2)
                        (rcoWk sig (Succ c) (EType k1 : g) rb (InsS ins) db)
rcoWk sig c g (RCoExists _ scoped) ins (RCExists d h1 h2) = case rcoEnds sig g scoped d of
    Is2 (TAll _ _ k1 b1) (TAll _ _ k2 b2) ->
        RCExists
            (rcoWk sig c g scoped ins d)
            (kindWk sig c g (TAll ModeP (TTm (EMatch Unmatchable)) k1 b1) ins h1)
            (kindWk sig c g (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) ins h2)
rcoWk sig c g (RCoPi tm vl vr mp a r) ins (RCPi origin kpi ka k1 k2 d) = case rcoEnds sig (ERet a : g) r d of
    Is2 b1 b2 -> case shiftRetFun c tm vl mp a b1 of
        Refl -> case shiftRetFun c tm vr mp a b2 of
            Refl ->
                RCPi
                    origin
                    (kindWk sig c g mp ins kpi)
                    (kindWk sig c g a ins ka)
                    (kindWk sig (Succ c) (ERet a : g) b1 (InsS ins) k1)
                    (kindWk sig (Succ c) (ERet a : g) b2 (InsS ins) k2)
                    (rcoWk sig (Succ c) (ERet a : g) r (InsS ins) d)
rcoWk sig c g (RCoPiD tm vl vr cpi c1 c2) ins (RCPiD origin dpi kpi1 kpi2 d1 ka1 ka2 k1 k2 d2) = case coEnds sig g cpi dpi of
    Is2 mp1 mp2 -> case coEnds sig g c1 d1 of
        Is2 a1 a2 -> case rcoEnds sig (ERet a1 : g) c2 d2 of
            Is2 b1 b2 -> case shiftRetFun c tm vl mp1 a1 b1 of
                Refl -> case shiftRetFun c tm vr mp2 a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1)))) of
                    Refl -> case shiftPiDRight c c1 b2 of
                        Refl ->
                            RCPiD
                                origin
                                (coWk sig c g cpi ins dpi)
                                (kindWk sig c g mp1 ins kpi1)
                                (kindWk sig c g mp2 ins kpi2)
                                (coWk sig c g c1 ins d1)
                                (kindWk sig c g a1 ins ka1)
                                (kindWk sig c g a2 ins ka2)
                                (kindWk sig (Succ c) (ERet a1 : g) b1 (InsS ins) k1)
                                (kindWk sig (Succ c) (ERet a1 : g) b2 (InsS ins) k2)
                                (rcoWk sig (Succ c) (ERet a1 : g) c2 (InsS ins) d2)
rcoWk sig c g (RCoCon d rargs) ins (RCCon rsig lr drs k1 k2) = case rcoArgsEnds sig g rargs drs of
    Is2 ts1 ts2 -> case shiftApplyTyArgs c (TCon d) ts1 of
        Refl -> case shiftApplyTyArgs c (TCon d) ts2 of
            Refl -> RCCon rsig lr (rcoArgsWk sig c g rargs ins drs) (kindWk sig c g (tConApp d ts1) ins k1) (kindWk sig c g (tConApp d ts2) ins k2)
rcoWk sig c g (RCoApp r co) ins (RCApp dr dc k1 k2) = case rcoEnds sig g r dr of
    Is2 f1 f2 -> case coEnds sig g co dc of
        Is2 a1 a2 ->
            RCApp
                (rcoWk sig c g r ins dr)
                (coWk sig c g co ins dc)
                (kindWk sig c g (TApp f1 a1) ins k1)
                (kindWk sig c g (TApp f2 a2) ins k2)
rcoWk sig c g (RCoFunDom r) ins (RCFunDom v1 v2 d) = case rcoEnds sig g r d of
    Is2 t1 t2 -> RCFunDom (shiftFunView c t1 v1) (shiftFunView c t2 v2) (rcoWk sig c g r ins d)
rcoWk sig c g (RCoFunInst r e) ins (RCFunInst v1 v2 d de) = case rcoEnds sig g r d of
    Is2 t1 t2 -> case funParts t1 v1 of
        Is2 _ b1 -> case funParts t2 v2 of
            Is2 _ b2 -> case shiftInstTy Zero c LEZero (termRepl (ECastR e (RCoSym (RCoFunDom r)))) b1 of
                Refl -> case shiftInstTy Zero c LEZero (termRepl e) b2 of
                    Refl -> case shiftCohRepl c (CoRefl unitBody) (ECastR e (RCoSym (RCoFunDom r))) of
                        Refl -> case shiftCohRepl c (CoRefl unitBody) e of
                            Refl -> RCFunInst (shiftFunView c t1 v1) (shiftFunView c t2 v2) (rcoWk sig c g r ins d) (tyWk sig c g e ins de)
rcoWk sig c g (RCoDom r) ins (RCDom d) = RCDom (rcoWk sig c g r ins d)
rcoWk sig c g (RCoSoloField r) ins (RCSoloField ka kb d) = case rcoEnds sig g r d of
    Is2 (TSolo a) (TSolo b) ->
        RCSoloField (kindWk sig c g a ins ka) (kindWk sig c g b ins kb) (rcoWk sig c g r ins d)
rcoWk sig c g (RCoCod r) ins (RCCod d) = RCCod (rcoWk sig c g r ins d)
rcoWk sig c g (RCoInst r t) ins (RCInst d kt) = case rcoEnds sig g r d of
    Is2 (TAll _ _ _ b1) (TAll _ _ _ b2) -> case shiftInstTy Zero c LEZero (typeRepl t) b1 of
        Refl -> case shiftInstTy Zero c LEZero (typeRepl t) b2 of
            Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t) of
                Refl -> case shiftUnreflect c t of
                    Refl -> RCInst (rcoWk sig c g r ins d) (kindWk sig c g t ins kt)
rcoWk sig c g (RCoInstK r t) ins (RCInstK d kt) = case rcoEnds sig g r d of
    Is2 (TAll _ _ _ b1) (TAll _ _ _ b2) ->
        case shiftInstTy Zero c LEZero (typeRepl (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom r)))))) b1 of
            Refl -> case shiftInstTy Zero c LEZero (typeRepl t) b2 of
                Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t) of
                    Refl -> case shiftUnreflect c t of
                        Refl -> RCInstK (rcoWk sig c g r ins d) (kindWk sig c g t ins kt)
rcoWk sig c g (RCoInstArr r t) ins (RCInstArr shk d kt) = case rcoEnds sig g r d of
    Is2 (TAll _ _ _ b1) (TAll _ _ _ b2) ->
        case shiftInstTy Zero c LEZero (typeRepl (TCast t (KCoSym (KCoAllDom r)))) b1 of
            Refl -> case shiftInstTy Zero c LEZero (typeRepl t) b2 of
                Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t) of
                    Refl -> case shiftUnreflect c t of
                        Refl -> RCInstArr (shiftSameHigherKind @c shk) (rcoWk sig c g r ins d) (kindWk sig c g t ins kt)
rcoWk sig c g (RCoPiDom r) ins (RCPiDom d) = RCPiDom (rcoWk sig c g r ins d)
rcoWk sig c g (RCoInstR r e) ins (RCInstR d de) = case rcoEnds sig g r d of
    Is2 (TPi _ _ _ _ b1) (TPi _ _ _ _ b2) -> case shiftInstTy Zero c LEZero (termRepl (ECastR e (RCoSym (RCoPiDom r)))) b1 of
        Refl -> case shiftInstTy Zero c LEZero (termRepl e) b2 of
            Refl -> case shiftCohRepl c (CoRefl unitBody) (ECastR e (RCoSym (RCoPiDom r))) of
                Refl -> case shiftCohRepl c (CoRefl unitBody) e of
                    Refl -> RCInstR (rcoWk sig c g r ins d) (tyWk sig c g e ins de)
rcoWk sig c g (RCoCoInst r co) ins (RCCoInst d dco) = case rcoEnds sig g r d of
    Is2 (TCoArr _ _ _ _ b1) (TCoArr _ _ _ _ b2) -> case shiftInstTy Zero c LEZero (coerRepl (CoTrans (CoCoArrL r) (CoTrans co (CoSym (CoCoArrR r))))) b1 of
        Refl -> case shiftInstTy Zero c LEZero (coerRepl co) b2 of
            Refl -> RCCoInst (rcoWk sig c g r ins d) (coWk sig c g co ins dco)
rcoWk sig c g (RCoRCoInst r co) ins (RCCoInstR d dco) = case rcoEnds sig g r d of
    Is2 (TCoArrR _ _ b1) (TCoArrR _ _ b2) -> case shiftInstTy Zero c LEZero (repRepl (RCoTrans (RCoRCoArrL r) (RCoTrans co (RCoSym (RCoRCoArrR r))))) b1 of
        Refl -> case shiftInstTy Zero c LEZero (repRepl co) b2 of
            Refl -> RCCoInstR (rcoWk sig c g r ins d) (rcoWk sig c g co ins dco)
rcoWk sig c g (RCoField j k xs kos es r) ins (RCField d eqSp1 eqSp2 ld lc sl1 sl2 sa ok eq1 eq2) = case rcoEnds sig g r d of
    Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eqSp1 of
        Is2 _ ts1 -> case isConSpineVal (tConSpine u2) eqSp2 of
            Is2 _ ts2 -> case algKinds sig ld of
                Is ks -> case sameLenKindsShift c ks ts1 of
                    Refl -> case sameLenKindsShift c ks ts2 of
                        Refl -> case slotVal sig ld lc sa of
                            Is2 slots _ -> case shiftRevTys c ts1 of
                                Refl -> case shiftRevTys c ts2 of
                                    Refl -> case shiftPushXsOrdR c (slotOrder slots) j r xs Zero xs kos es of
                                        Refl -> case shiftPushKosOrdR c (slotOrder slots) j r xs Zero kos es kos es of
                                            Refl -> case shiftPushEsOrdR c (slotOrder slots) j r xs Zero kos es kos es of
                                                Refl ->
                                                    RCField
                                                        (rcoWk sig c g r ins d)
                                                        (shiftTConSpine c u1 eqSp1)
                                                        (shiftTConSpine c u2 eqSp2)
                                                        ld
                                                        lc
                                                        sl1
                                                        sl2
                                                        sa
                                                        (slotsOkWk sig c g slots xs kos es (revTys ts1) ins ok)
                                                        (shiftInstSlotAt c slots k (revTys ts1) xs kos es eq1)
                                                        ( shiftInstSlotAt
                                                            c
                                                            slots
                                                            k
                                                            (revTys ts2)
                                                            (pushXsOrdR (slotOrder slots) j r xs Zero xs kos es)
                                                            (pushKosOrdR (slotOrder slots) j r xs Zero kos es kos es)
                                                            (pushEsOrdR (slotOrder slots) j r xs Zero kos es kos es)
                                                            eq2
                                                        )
rcoWk sig c g (RCoSizeArr c1 r2) ins (RCSizeArr d1 d2 kp1 kp2 kb1 kb2) = case coEnds sig g c1 d1 of
    Is2 p1 p2 -> case rcoEnds sig g r2 d2 of
        Is2 b1 b2 -> RCSizeArr (coWk sig c g c1 ins d1) (rcoWk sig c g r2 ins d2) (kindWk sig c g p1 ins kp1) (kindWk sig c g p2 ins kp2) (kindWk sig c g b1 ins kb1) (kindWk sig c g b2 ins kb2)
rcoWk sig c g (RCoSizeArrCod r) ins (RCSizeArrCod d) = RCSizeArrCod (rcoWk sig c g r ins d)
rcoWk sig c g (RCoUTuple rs rcos) ins (RCUTuple drcos ku1 ku2) = case rcoListEnds sig g rcos drcos of
    Is2 ts1 ts2 -> RCUTuple (rcoListWk sig c g rcos ins drcos) (kutupleTysWk sig c g rs ts1 ins ku1) (kutupleTysWk sig c g rs ts2 ins ku2)
rcoWk sig c g (RCoUTupleElem _ r) ins (RCUTupleElem d l1 l2) = RCUTupleElem (rcoWk sig c g r ins d) (lookupShiftTy @c l1) (lookupShiftTy @c l2)
rcoWk sig c g (RCoUSum rs rcos) ins (RCUSum drcos ku1 ku2) = case rcoListEnds sig g rcos drcos of
    Is2 ts1 ts2 -> RCUSum (rcoListWk sig c g rcos ins drcos) (kutupleTysWk sig c g rs ts1 ins ku1) (kutupleTysWk sig c g rs ts2 ins ku2)
rcoWk sig c g (RCoUSumElem _ r) ins (RCUSumElem d l1 l2) = RCUSumElem (rcoWk sig c g r ins d) (lookupShiftTy @c l1) (lookupShiftTy @c l2)

-- | 'rcoWk' on each element of a representational coercion list.
rcoListWk ::
    forall en g' ts1 ts2.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (rcos :: List RCo) ->
    Insert c en g g' ->
    RCoList sig g rcos ts1 ts2 ->
    RCoList sig g' (shiftRCos c rcos) (shiftTys c ts1) (shiftTys c ts2)
rcoListWk _ _ _ [] _ RCoListNil = RCoListNil
rcoListWk sig c g (rco : rcos) ins (RCoListCons d rest) =
    RCoListCons (rcoWk sig c g rco ins d) (rcoListWk sig c g rcos ins rest)

-- | 'rcoWk' on the role-tagged arguments of 'RCoCon'.
rcoArgsWk ::
    forall en g' rs ts1 ts2.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (rargs :: List RArg) ->
    Insert c en g g' ->
    RCoArgs sig g rargs rs ts1 ts2 ->
    RCoArgs sig g' (shiftRArgs c rargs) rs (shiftTys c ts1) (shiftTys c ts2)
rcoArgsWk _ _ _ [] _ RCoArgsNil = RCoArgsNil
rcoArgsWk sig c g (RANom co : rargs) ins (RCoArgsNom d rest) =
    RCoArgsNom (coWk sig c g co ins d) (rcoArgsWk sig c g rargs ins rest)
rcoArgsWk sig c g (RARep r : rargs) ins (RCoArgsRep d rest) =
    RCoArgsRep (rcoWk sig c g r ins d) (rcoArgsWk sig c g rargs ins rest)
rcoArgsWk sig c g (RAPhant _ _ : rargs) ins (RCoArgsPhant rest) =
    RCoArgsPhant (rcoArgsWk sig c g rargs ins rest)

-- | Weakening for directed sub-multiplicity coercions.
subMultWk ::
    forall en g' t1 t2.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (sc :: SubMultCo) ->
    Insert c en g g' ->
    SubMultHas sig g sc t1 t2 ->
    SubMultHas sig g' (shiftSubMultCo c sc) (shiftTy c t1) (shiftTy c t2)
subMultWk _ _ _ (SMCoRefl _) _ SMRefl = SMRefl
subMultWk sig c g (SMCoOne _ mf w _ _ a b) ins (SMOne km kw ka kb) =
    SMOne (kindWk sig c g mf ins km) (kindWk sig c g w ins kw) (runtimeWk sig c g a ins ka) (runtimeWk sig c g b ins kb)
subMultWk sig c g (SMCoArr _ mf mp _ _ sc1 sc2) ins (SMArr km kpi ka1 ka2 kb1 kb2 d1 d2) = case subMultEnds sig g sc1 d1 of
    Is2 a2 a1 -> case subMultEnds sig g sc2 d2 of
        Is2 b1 b2 ->
            SMArr
                (kindWk sig c g mf ins km)
                (kindWk sig c g mp ins kpi)
                (runtimeWk sig c g a1 ins ka1)
                (runtimeWk sig c g a2 ins ka2)
                (runtimeWk sig c g b1 ins kb1)
                (runtimeWk sig c g b2 ins kb2)
                (subMultWk sig c g sc1 ins d1)
                (subMultWk sig c g sc2 ins d2)
subMultWk sig c g (SMCoAll _ mf k sc) ins (SMAll km wk kb1 kb2 d) = case subMultEnds sig (EType k : g) sc d of
    Is2 b1 b2 ->
        SMAll
            (kindWk sig c g mf ins km)
            (wfKindWk sig c g k ins wk)
            (kindWk sig (Succ c) (EType k : g) b1 (InsS ins) kb1)
            (kindWk sig (Succ c) (EType k : g) b2 (InsS ins) kb2)
            (subMultWk sig (Succ c) (EType k : g) sc (InsS ins) d)
subMultWk sig c g (SMCoPi tm vis mp a sc) ins (SMPi Refl Refl kpi ka kb1 kb2 d) = case subMultEnds sig (ERet a : g) sc d of
    Is2 b1 b2 -> case shiftRetFun c tm vis mp a b1 of
        Refl -> case shiftRetFun c tm vis mp a b2 of
            Refl ->
                SMPi
                    Refl
                    Refl
                    (kindWk sig c g mp ins kpi)
                    (kindWk sig c g a ins ka)
                    (kindWk sig (Succ c) (ERet a : g) b1 (InsS ins) kb1)
                    (kindWk sig (Succ c) (ERet a : g) b2 (InsS ins) kb2)
                    (subMultWk sig (Succ c) (ERet a : g) sc (InsS ins) d)
subMultWk sig c g (SMCoTrans c1 c2) ins (SMTrans d1 d2) =
    SMTrans (subMultWk sig c g c1 ins d1) (subMultWk sig c g c2 ins d2)

-- | Weakening for directed zero-bit size ordering evidence.
sizeOrdWk ::
    forall en g' p.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (ev :: SizeOrdEv) ->
    Insert c en g g' ->
    SizeOrdHas sig g ev p ->
    SizeOrdHas sig g' (shiftSizeOrd c ev) (shiftTy c p)
sizeOrdWk _ _ g (SOrdVar _) ins (SO_Var l) = SO_Var (lookupWk g ins l)
sizeOrdWk sig c g (SOrdCast ev c1 c2) ins (SO_CastLt dev d1 d2 ki2 kj2) =
    case sizeOrdPredOfD sig g ev dev of
        Is (TSizeLt s _ _) -> case coEnds sig g c1 d1 of
            Is2 _ i2 -> case coEnds sig g c2 d2 of
                Is2 _ j2 -> case shiftSizeSortKind c s of
                    Refl ->
                        SO_CastLt
                            (sizeOrdWk sig c g ev ins dev)
                            (coWk sig c g c1 ins d1)
                            (coWk sig c g c2 ins d2)
                            (kindWk sig c g i2 ins ki2)
                            (kindWk sig c g j2 ins kj2)
sizeOrdWk sig c g (SOrdCast ev c1 c2) ins (SO_CastLe dev d1 d2 ki2 kj2) =
    case sizeOrdPredOfD sig g ev dev of
        Is (TSizeLe s _ _) -> case coEnds sig g c1 d1 of
            Is2 _ i2 -> case coEnds sig g c2 d2 of
                Is2 _ j2 -> case shiftSizeSortKind c s of
                    Refl ->
                        SO_CastLe
                            (sizeOrdWk sig c g ev ins dev)
                            (coWk sig c g c1 ins d1)
                            (coWk sig c g c2 ins d2)
                            (kindWk sig c g i2 ins ki2)
                            (kindWk sig c g j2 ins kj2)
sizeOrdWk sig c g (SOrdReflLe s i) ins (SO_ReflLe ki) = case shiftSizeSortKind c s of
    Refl -> SO_ReflLe (kindWk sig c g i ins ki)
sizeOrdWk sig c g (SOrdZeroLe i) ins (SO_ZeroLe ki) = SO_ZeroLe (kindWk sig c g i ins ki)
sizeOrdWk sig c g (SOrdUpLt i) ins (SO_UpLt ki) = SO_UpLt (kindWk sig c g i ins ki)
sizeOrdWk sig c g (SOrdTransLe _ e1 e2) ins (SO_TransLe d1 d2) =
    SO_TransLe (sizeOrdWk sig c g e1 ins d1) (sizeOrdWk sig c g e2 ins d2)
sizeOrdWk sig c g (SOrdTransLt _ e1 e2) ins (SO_TransLt d1 d2) =
    SO_TransLt (sizeOrdWk sig c g e1 ins d1) (sizeOrdWk sig c g e2 ins d2)
sizeOrdWk sig c g (SOrdTransLtLe _ e1 e2) ins (SO_TransLtLe d1 d2) =
    SO_TransLtLe (sizeOrdWk sig c g e1 ins d1) (sizeOrdWk sig c g e2 ins d2)
sizeOrdWk sig c g (SOrdTransLeLt _ e1 e2) ins (SO_TransLeLt d1 d2) =
    SO_TransLeLt (sizeOrdWk sig c g e1 ins d1) (sizeOrdWk sig c g e2 ins d2)
sizeOrdWk sig c g (SOrdLtToLe e) ins (SO_LtToLe d) = SO_LtToLe (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdUpMonoLe e) ins (SO_UpMonoLe d) = SO_UpMonoLe (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdUpMonoLt e) ins (SO_UpMonoLt d) = SO_UpMonoLt (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdLtUp e) ins (SO_LtUp d) = SO_LtUp (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdUpLe e) ins (SO_UpLe d) = SO_UpLe (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdMaxL i j) ins (SO_MaxL ki kj) = SO_MaxL (kindWk sig c g i ins ki) (kindWk sig c g j ins kj)
sizeOrdWk sig c g (SOrdMaxR i j) ins (SO_MaxR ki kj) = SO_MaxR (kindWk sig c g i ins ki) (kindWk sig c g j ins kj)
sizeOrdWk sig c g (SOrdMaxLubLe e1 e2) ins (SO_MaxLubLe d1 d2) =
    SO_MaxLubLe (sizeOrdWk sig c g e1 ins d1) (sizeOrdWk sig c g e2 ins d2)
sizeOrdWk sig c g (SOrdMaxLubLt _ e1 e2) ins (SO_MaxLubLt d1 d2) =
    SO_MaxLubLt (sizeOrdWk sig c g e1 ins d1) (sizeOrdWk sig c g e2 ins d2)
sizeOrdWk sig c g (SOrdFinInf i) ins (SO_FinInf ki) = SO_FinInf (kindWk sig c g i ins ki)
sizeOrdWk sig c g (SOrdLeInf x) ins (SO_LeInf kx) = SO_LeInf (kindWk sig c g x ins kx)
sizeOrdWk sig c g (SOrdExtZeroLe x) ins (SO_ExtZeroLe kx) = SO_ExtZeroLe (kindWk sig c g x ins kx)
sizeOrdWk sig c g (SOrdFinMonoLe e) ins (SO_FinMonoLe d) = SO_FinMonoLe (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdFinUnpackLe e) ins (SO_FinUnpackLe d) = SO_FinUnpackLe (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdFinLt e) ins (SO_FinLt d) = SO_FinLt (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdFinUnpackLt e) ins (SO_FinUnpackLt d) = SO_FinUnpackLt (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdExtLtToLe e) ins (SO_ExtLtToLe d) = SO_ExtLtToLe (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdExtUpLe e) ins (SO_ExtUpLe d) = SO_ExtUpLe (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdExtLtToUpLe e) ins (SO_ExtLtToUpLe d) = SO_ExtLtToUpLe (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdExtMaxLubLe e1 e2) ins (SO_ExtMaxLubLe d1 d2) =
    SO_ExtMaxLubLe (sizeOrdWk sig c g e1 ins d1) (sizeOrdWk sig c g e2 ins d2)

-- | Weakening for directed zero-bit size subtyping evidence.
sizeSubWk ::
    forall en g' a b.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (sc :: SizeSubEv) ->
    Insert c en g g' ->
    SizeSubHas sig g sc a b ->
    SizeSubHas sig g' (shiftSizeSub c sc) (shiftTy c a) (shiftTy c b)
sizeSubWk _ _ g (SSubVar _) ins (SSubVarEv l) = SSubVarEv (lookupWk g ins l)
sizeSubWk sig c g (SubCast sc co) ins (SSubCast dsc dco ka1 ka2 kb2) =
    case coEnds sig g co dco of
        Is2 (TSizeSub a1 _) (TSizeSub a2 b2) ->
            SSubCast
                (sizeSubWk sig c g sc ins dsc)
                (coWk sig c g co ins dco)
                (kindWk sig c g a1 ins ka1)
                (kindWk sig c g a2 ins ka2)
                (kindWk sig c g b2 ins kb2)
sizeSubWk sig c g (SubRefl a) ins (SSubRefl ka) = SSubRefl (kindWk sig c g a ins ka)
sizeSubWk sig c g (SubTrans s1 s2) ins (SSubTrans d1 d2) =
    SSubTrans (sizeSubWk sig c g s1 ins d1) (sizeSubWk sig c g s2 ins d2)
sizeSubWk sig c g (SubFun _ mf mp s1 s2) ins (SSubFun kmf kmp ka1 ka2 kb1 kb2 d1 d2) =
    case sizeSubEnds sig g s1 d1 of
        Is2 a2 a1 -> case sizeSubEnds sig g s2 d2 of
            Is2 b1 b2 ->
                SSubFun
                    (kindWk sig c g mf ins kmf)
                    (kindWk sig c g mp ins kmp)
                    (kindWk sig c g a1 ins ka1)
                    (kindWk sig c g a2 ins ka2)
                    (kindWk sig c g b1 ins kb1)
                    (kindWk sig c g b2 ins kb2)
                    (sizeSubWk sig c g s1 ins d1)
                    (sizeSubWk sig c g s2 ins d2)
sizeSubWk sig c g (SubDelay s i k f h le pw) ins (SSubDelay kmf1 kmf2 ki kk kf kh dle dpw) =
    case kindOfD sig g f kf of
        Is (KFun mf1 _ _) -> case kindOfD sig g h kh of
            Is (KFun mf2 _ _) -> case shiftSizeSortKind c s of
                Refl -> case shiftShiftTy (LEZero :: LE Zero c) k of
                    Refl -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero f) of
                        Refl -> case shiftShiftTy (LEZero :: LE Zero c) f of
                            Refl -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero h) of
                                Refl -> case shiftShiftTy (LEZero :: LE Zero c) h of
                                    Refl ->
                                        SSubDelay
                                            (kindWk sig c g mf1 ins kmf1)
                                            (kindWk sig c g mf2 ins kmf2)
                                            (kindWk sig c g i ins ki)
                                            (kindWk sig c g k ins kk)
                                            (kindWk sig c g f ins kf)
                                            (kindWk sig c g h ins kh)
                                            (sizeOrdWk sig c g le ins dle)
                                            ( sizeSubWk
                                                sig
                                                (Succ (Succ c))
                                                (ESizeOrd (TSizeLt s (TVar Zero) (shiftTy Zero k)) : EType (kVal TSize) : g)
                                                pw
                                                (InsS (InsS ins))
                                                dpw
                                            )
sizeSubWk sig c g (SubCov s d pre post i j ev) ins (SSubCov ld lk sl ka1 ka2 ki kj pc dev) =
    case lookupVal sig ld of
        Is (MkDecl ks _) -> case shiftSizeSortKind c s of
            Refl -> case lenTysShift c pre of
                Refl -> case lenTysShift c post of
                    Refl -> case shiftAppendTys c pre (i : post) of
                        Refl -> case shiftAppendTys c pre (j : post) of
                            Refl -> case sameLenKindsShift c ks (appendTys pre (i : post)) of
                                Refl -> case shiftTConApp c d (appendTys pre (i : post)) of
                                    Refl -> case shiftTConApp c d (appendTys pre (j : post)) of
                                        Refl ->
                                            SSubCov
                                                ld
                                                lk
                                                sl
                                                (kindWk sig c g (tConApp d (appendTys pre (i : post))) ins ka1)
                                                (kindWk sig c g (tConApp d (appendTys pre (j : post))) ins ka2)
                                                (kindWk sig c g i ins ki)
                                                (kindWk sig c g j ins kj)
                                                pc
                                                (sizeOrdWk sig c g ev ins dev)
sizeSubWk sig c g (SubContra s d pre post i j ev) ins (SSubContra ld lk sl ka1 ka2 ki kj pc dev) =
    case lookupVal sig ld of
        Is (MkCoDecl ks _) -> case shiftSizeSortKind c s of
            Refl -> case lenTysShift c pre of
                Refl -> case lenTysShift c post of
                    Refl -> case shiftAppendTys c pre (i : post) of
                        Refl -> case shiftAppendTys c pre (j : post) of
                            Refl -> case sameLenKindsShift c ks (appendTys pre (i : post)) of
                                Refl -> case shiftTConApp c d (appendTys pre (i : post)) of
                                    Refl -> case shiftTConApp c d (appendTys pre (j : post)) of
                                        Refl ->
                                            SSubContra
                                                ld
                                                lk
                                                sl
                                                (kindWk sig c g (tConApp d (appendTys pre (i : post))) ins ka1)
                                                (kindWk sig c g (tConApp d (appendTys pre (j : post))) ins ka2)
                                                (kindWk sig c g i ins ki)
                                                (kindWk sig c g j ins kj)
                                                pc
                                                (sizeOrdWk sig c g ev ins dev)

-- | Weakening for 'CloseCoSlotsOk'.
closeCoSlotsOkWk ::
    forall en g' x.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (k :: Nat) (pre :: List Ty) (post :: List Ty) (slots :: List Slot) (plan :: List CloseCoSlot) ->
    Insert c en g g' ->
    CloseCoSlotsOk sig g k x pre post slots plan ->
    CloseCoSlotsOk sig g' k x (shiftTys c pre) (shiftTys c post) slots (shiftCloseCoSlots c plan)
closeCoSlotsOkWk _ _ _ _ _ _ [] [] _ CCSNil = CCSNil
closeCoSlotsOkWk sig c g k pre post (SPrimField _ : slots) (CCSlotFresh : plan) ins (CCSPrim rest) =
    CCSPrim (closeCoSlotsOkWk sig c g k pre post slots plan ins rest)
closeCoSlotsOkWk sig c g k pre post (SField _ _ : slots) (CCSlotFresh : plan) ins (CCSFieldFresh fbmp fbf frmp frf rest) =
    CCSFieldFresh fbmp fbf frmp frf (closeCoSlotsOkWk sig c g (Succ k) pre post slots plan ins rest)
closeCoSlotsOkWk sig c g k pre post (SField _ f : slots) (CCSlotClose tgt : plan) ins (CCSFieldClose fbmp fbf frmp okTgt eqB eqI rest) =
    case closeCoSlotsOkWkCloseEqB c k pre post f tgt eqB of
        Refl -> case closeCoSlotsOkWkCloseEqI c k pre post f tgt eqI of
            Refl ->
                CCSFieldClose
                    fbmp
                    fbf
                    frmp
                    (closeCoTargetOkWk sig c g tgt ins okTgt)
                    Refl
                    Refl
                    (closeCoSlotsOkWk sig c g (Succ k) pre post slots plan ins rest)

closeCoSlotsOkWkCloseEqB ::
    foreach (c :: Nat) (k :: Nat) (pre :: List Ty) (post :: List Ty) (f :: Ty) (tgt :: CloseCoTarget) ->
    substParamsD Zero (dummyArgs k (tyArgs (revTys (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post))))) f :~: closeCoBodyTy tgt ->
    substParamsD Zero (dummyArgs k (tyArgs (revTys (appendTys (shiftTys Zero (shiftTys c pre)) (TSizeFin (TVar Zero) : shiftTys Zero (shiftTys c post)))))) f :~: closeCoBodyTy (shiftCloseCoTarget c tgt)
closeCoSlotsOkWkCloseEqB c k pre post f tgt eq =
    let env = dummyArgs k (tyArgs (revTys (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post))))
     in case shiftParamsDTy Zero (Succ c) env f of
            Refl -> case shiftDummyArgs (Succ c) k (tyArgs (revTys (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))) of
                Refl -> case shiftTyArgs (Succ c) (revTys (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post))) of
                    Refl -> case shiftRevTys (Succ c) (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)) of
                        Refl -> case shiftAppendTys (Succ c) (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post) of
                            Refl -> case shiftShiftTys (LEZero :: LE Zero c) pre of
                                Refl -> case shiftShiftTys (LEZero :: LE Zero c) post of
                                    Refl -> case shiftCloseCoBodyTy c tgt of
                                        Refl -> case eq of Refl -> Refl

closeCoSlotsOkWkCloseEqI ::
    foreach (c :: Nat) (k :: Nat) (pre :: List Ty) (post :: List Ty) (f :: Ty) (tgt :: CloseCoTarget) ->
    substParamsD Zero (dummyArgs k (tyArgs (revTys (appendTys pre (TSizeInfty : post))))) f :~: closeCoInftyTy tgt ->
    substParamsD Zero (dummyArgs k (tyArgs (revTys (appendTys (shiftTys c pre) (TSizeInfty : shiftTys c post))))) f :~: closeCoInftyTy (shiftCloseCoTarget c tgt)
closeCoSlotsOkWkCloseEqI c k pre post f tgt eq =
    let env = dummyArgs k (tyArgs (revTys (appendTys pre (TSizeInfty : post))))
     in case shiftParamsDTy Zero c env f of
            Refl -> case shiftDummyArgs c k (tyArgs (revTys (appendTys pre (TSizeInfty : post)))) of
                Refl -> case shiftTyArgs c (revTys (appendTys pre (TSizeInfty : post))) of
                    Refl -> case shiftRevTys c (appendTys pre (TSizeInfty : post)) of
                        Refl -> case shiftAppendTys c pre (TSizeInfty : post) of
                            Refl -> case shiftCloseCoInftyTy c tgt of
                                Refl -> case eq of Refl -> Refl

-- | Shifting preserves 'allFreshPlan'.
shiftAllFreshPlan :: foreach (c :: Nat) (slots :: List Slot) -> shiftCloseCoSlots c (allFreshPlan slots) :~: allFreshPlan slots
shiftAllFreshPlan _ [] = Refl
shiftAllFreshPlan c (_ : ss) = case shiftAllFreshPlan c ss of Refl -> Refl

-- | Weakening for 'CloseCoConsOk'.
closeCoConsOkWk ::
    forall en g' x.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (pre :: List Ty) (post :: List Ty) (cs :: List Con) (plans :: List (List CloseCoSlot)) ->
    Insert c en g g' ->
    CloseCoConsOk sig g x pre post cs plans ->
    CloseCoConsOk sig g' x (shiftTys c pre) (shiftTys c post) cs (shiftCloseCoPlans c plans)
closeCoConsOkWk _ _ _ _ _ [] [] _ CCCNil = CCCNil
closeCoConsOkWk sig c g pre post (MkCon slots : cs) (_ : plans) ins (CCCConsFresh fs rest) =
    case shiftAllFreshPlan c slots of
        Refl -> CCCConsFresh fs (closeCoConsOkWk sig c g pre post cs plans ins rest)
closeCoConsOkWk sig c g pre post (MkCon slots : cs) (plan : plans) ins (CCCConsFields ok rest) =
    CCCConsFields (closeCoSlotsOkWk sig c g Zero pre post slots plan ins ok) (closeCoConsOkWk sig c g pre post cs plans ins rest)

-- | Weakening for 'CloseCoTargetOk'.
closeCoTargetOkWk ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (tgt :: CloseCoTarget) ->
    Insert c en g g' ->
    CloseCoTargetOk sig g tgt ->
    CloseCoTargetOk sig g' (shiftCloseCoTarget c tgt)
closeCoTargetOkWk sig c g (CCTCon d pre post plans) ins (CCTOkCon ld lk sl kInf kFin csOk) =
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
                                            Refl ->
                                                CCTOkCon
                                                    ld
                                                    lk
                                                    sl
                                                    (kindWk sig c g (tConApp d (appendTys pre (TSizeInfty : post))) ins kInf)
                                                    (kindWk sig (Succ c) (EType (kVal TSize) : g) (tConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post))) (InsS ins) kFin)
                                                    (closeCoConsOkWk sig c g pre post cs plans ins csOk)
closeCoTargetOkWk sig c g (CCTDelay mf fn) ins (CCTOkDelay kmf kfn) =
    CCTOkDelay (kindWk sig c g mf ins kmf) (kindWk sig c g fn ins kfn)
closeCoTargetOkWk sig c g (CCTArr _ mf mp a tgt) ins (CCTOkArr kmf kmp ka okTgt) =
    CCTOkArr (kindWk sig c g mf ins kmf) (kindWk sig c g mp ins kmp) (kindWk sig c g a ins ka) (closeCoTargetOkWk sig c g tgt ins okTgt)

-- | Weakening for typing.
tyWk ::
    forall en g' r m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (e :: Expr) ->
    Insert c en g g' ->
    HasTypeM m sig g e r ->
    HasTypeM m sig g' (shiftE c e) (shiftTy c r)
tyWk _ _ _ (EMatch _) _ TyMatch = TyMatch
tyWk _ _ _ EMultOne _ TyMultOne = TyMultOne
tyWk _ _ _ EMultMany _ TyMultMany = TyMultMany
tyWk sig c g (EMultMul p q) ins (TyMultMul dp dq) = TyMultMul (tyWk sig c g p ins dp) (tyWk sig c g q ins dq)
tyWk _ _ _ ESize0 _ TySize0 = TySize0
tyWk sig c g (ESizeUp i) ins (TySizeUp di) = TySizeUp (tyWk sig c g i ins di)
tyWk sig c g (ESizeMax i j) ins (TySizeMax di dj) = TySizeMax (tyWk sig c g i ins di) (tyWk sig c g j ins dj)
tyWk sig c g (ESizeFin i) ins (TySizeFin di) = TySizeFin (tyWk sig c g i ins di)
tyWk _ _ _ ESizeInfty _ TySizeInfty = TySizeInfty
tyWk _ _ g (EVar _) ins (TyVar l) = TyVar (lookupWk g ins l)
tyWk _ _ g (EVar _) ins (TyVarR l) = TyVarR (lookupWk g ins l)
tyWk _ _ g (EVar _) ins (TyVarTR l) = TyVarTR (lookupWk g ins l)
tyWk _ _ _ (ELit _) _ TyLit = TyLit
tyWk sig c g (ELam _ mp a body) ins (TyLam kpi cr ka db fr kb) = case typeOfD sig (ETerm a : g) body db of
    Is b -> case shiftInstTy Zero c LEZero (coerRepl (CoRefl unitBody)) b of
        Refl ->
            TyLam
                (kindWk sig c g mp ins kpi)
                (isConcreteRepShift @c cr)
                (kindWk sig c g a ins ka)
                (tyWk sig (Succ c) (ETerm a : g) body (InsS ins) db)
                (freshShiftTy (Succ c) fr)
                (runtimeWk sig c g (lowerTy b) ins kb)
tyWk sig c g (ELamR tm vis mp a body) ins (TyLamR kpi ka kb db) = case typeOfD sig (ERet a : g) body db of
    Is b -> case shiftRetFun c tm vis mp a b of
        Refl ->
            TyLamR
                (kindWk sig c g mp ins kpi)
                (kindWk sig c g a ins ka)
                (kindWk sig (Succ c) (ERet a : g) b (InsS ins) kb)
                (tyWk sig (Succ c) (ERet a : g) body (InsS ins) db)
tyWk sig c g (EApp f e) ins (TyApp df de) = TyApp (tyWk sig c g f ins df) (tyWk sig c g e ins de)
tyWk sig c g (EApp f e) ins (TyAppR df re) = case piBody (typeOfD sig g f df) of
    Is b -> case shiftInstTy Zero c LEZero (termRepl e) b of
        Refl -> case shiftCohRepl c (CoRefl unitBody) e of
            Refl -> TyAppR (tyWk sig c g f ins df) (tyWk sig c g e ins re)
tyWk sig c g (ETLam _ k body) ins (TyTLam wk kb db) = case typeOfD sig (EType k : g) body db of
    Is b -> TyTLam (wfKindWk sig c g k ins wk) (kindWk sig (Succ c) (EType k : g) b (InsS ins) kb) (tyWk sig (Succ c) (EType k : g) body (InsS ins) db)
tyWk sig c g (ETApp e t) ins (TyTApp de kt) = case allBody (typeOfD sig g e de) of
    Is b -> case shiftInstTy Zero c LEZero (typeRepl t) b of
        Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t) of
            Refl -> case shiftUnreflect c t of
                Refl -> TyTApp (tyWk sig c g e ins de) (kindWk sig c g t ins kt)
tyWk sig c g (ECoLam t1 t2 body) ins (TyCoLam wrk1 wrk2 k1 k2 kb db) = case kindOfD sig g t1 k1 of
    Is kk1 -> case kindOfD sig g t2 k2 of
        Is kk2 -> case typeOfD sig (ECoer t1 t2 : g) body db of
            Is b ->
                TyCoLam
                    (wfResultKindWk sig c g kk1 ins wrk1)
                    (wfResultKindWk sig c g kk2 ins wrk2)
                    (kindWk sig c g t1 ins k1)
                    (kindWk sig c g t2 ins k2)
                    (kindWk sig (Succ c) (ECoer t1 t2 : g) b (InsS ins) kb)
                    (tyWk sig (Succ c) (ECoer t1 t2 : g) body (InsS ins) db)
tyWk sig c g (ECoLamR t1 t2 body) ins (TyCoLamR k1 k2 kb db) = case typeOfD sig (ECoerR t1 t2 : g) body db of
    Is b -> TyCoLamR (kindWk sig c g t1 ins k1) (kindWk sig c g t2 ins k2) (kindWk sig (Succ c) (ECoerR t1 t2 : g) b (InsS ins) kb) (tyWk sig (Succ c) (ECoerR t1 t2 : g) body (InsS ins) db)
tyWk sig c g (EPack schema w e) ins (TyPack ks kw de) = case schema of
    TExists flag k b -> case shiftInstTy Zero c LEZero (typeRepl w) b of
        Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect w) of
            Refl -> case shiftUnreflect c w of
                Refl ->
                    TyPack
                        (kindWk sig c g (TExists flag k b) ins ks)
                        (kindWk sig c g w ins kw)
                        (tyWk sig c g e ins de)
tyWk sig c g (EUnpack mp schema@(TExists _ k b) p r body) ins (TyUnpack kpi trk ks dp db) =
    case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero r) of
        Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
            Refl ->
                TyUnpack
                    (kindWk sig c g mp ins kpi)
                    (shiftKindTRK @c trk)
                    (kindWk sig c g schema ins ks)
                    (tyWk sig c g p ins dp)
                    (tyWk sig (Succ (Succ c)) (ETerm b : EType k : g) body (InsS (InsS ins)) db)
tyWk sig c g (EPrivateField schema@(TExists _ k b) orig cur) ins (TyPrivateField trk ks dp dq tr) =
    case shiftWitnessInst c (THidden orig) b of
        Refl -> TyPrivateField (shiftKindTRK @c trk) (kindWk sig c g schema ins ks) (tyWk sig c g orig ins dp) (tyWk sig c g cur ins dq) (traceWk sig c g orig ins tr)
tyWk sig c g (EObservedField schema@(TExists _ _ b) q z) ins (TyObservedField obs dq dz tr) = case witnessOfPack z schema obs of
    Is w -> case shiftWitnessInst c w b of
        Refl -> TyObservedField (witnessWk sig c g z schema ins obs) (tyWk sig c g q ins dq) (tyWk sig c g z ins dz) (traceWk sig c g q ins tr)
tyWk sig c g (EObservedCase schema@(TExists _ k b) p q r arms) ins (TyObservedCase (Is d) (Is ts) ks dp dq tr l ka kr@(RuntimeType _ krt) da) =
    case kindOfD sig g r krt of
        Is (KTy KClassSort hr) -> case shiftApplyTyArgs (Succ c) (TCon d) ts of
            Refl -> case shiftShiftTys (LEZero :: LE Zero (Succ c)) ts of
                Refl -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero hr) of
                    Refl -> case shiftShiftTy (LEZero :: LE Zero c) hr of
                        Refl -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero r) of
                            Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                                Refl -> case algKinds sig l of
                                    Is kinds -> case algConsVal sig l of
                                        Is cs ->
                                            TyObservedCase
                                                (Is d)
                                                (Is (shiftTys (Succ c) ts))
                                                (kindWk sig c g schema ins ks)
                                                (tyWk sig c g p ins dp)
                                                (tyWk sig c g q ins dq)
                                                (traceWk sig c g p ins tr)
                                                l
                                                (kargsWk sig (Succ c) (EType k : g) ts kinds [] (InsS ins) ka)
                                                (runtimeWk sig c g r ins kr)
                                                (altsWk sig (Succ (Succ c)) (ETerm b : EType k : g) TMultMany arms cs (shiftTys Zero ts) (shiftTy Zero (shiftTy Zero hr)) (shiftTy Zero (shiftTy Zero r)) (InsS (InsS ins)) da)
tyWk sig c g (EUnpackNested schema@(TExists _ k1 (TExists _ k2 _)) p r arms) ins (TyUnpackNested (Is d) (Is ts) ks dp l ka kr@(RuntimeType _ krt) da) =
    case kindOfD sig g r krt of
        Is (KTy KClassSort hr) -> case shiftApplyTyArgs (Succ (Succ c)) (TCon d) ts of
            Refl -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero hr) of
                Refl -> case shiftShiftTy (LEZero :: LE Zero c) hr of
                    Refl -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero r) of
                        Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                            Refl -> case algKinds sig l of
                                Is kinds -> case algConsVal sig l of
                                    Is cs ->
                                        TyUnpackNested
                                            (Is d)
                                            (Is (shiftTys (Succ (Succ c)) ts))
                                            (kindWk sig c g schema ins ks)
                                            (tyWk sig c g p ins dp)
                                            l
                                            (kargsWk sig (Succ (Succ c)) (EType k2 : EType k1 : g) ts kinds [] (InsS (InsS ins)) ka)
                                            (runtimeWk sig c g r ins kr)
                                            (altsWk sig (Succ (Succ c)) (EType k2 : EType k1 : g) TMultMany arms cs ts (shiftTy Zero (shiftTy Zero hr)) (shiftTy Zero (shiftTy Zero r)) (InsS (InsS ins)) da)
tyWk sig c g (EUnpackCase schema@(TExists _ k _) p r arms) ins (TyUnpackCase (Is d) (Is ts) ks dp l ka kr@(RuntimeType _ krt) da) =
    case kindOfD sig g r krt of
        Is (KTy KClassSort hr) -> case shiftApplyTyArgs (Succ c) (TCon d) ts of
            Refl -> case shiftShiftTy (LEZero :: LE Zero c) hr of
                Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                    Refl -> case algKinds sig l of
                        Is kinds -> case algConsVal sig l of
                            Is cs ->
                                TyUnpackCase
                                    (Is d)
                                    (Is (shiftTys (Succ c) ts))
                                    (kindWk sig c g schema ins ks)
                                    (tyWk sig c g p ins dp)
                                    l
                                    (kargsWk sig (Succ c) (EType k : g) ts kinds [] (InsS ins) ka)
                                    (runtimeWk sig c g r ins kr)
                                    (altsWk sig (Succ c) (EType k : g) TMultMany arms cs ts (shiftTy Zero hr) (shiftTy Zero r) (InsS ins) da)
tyWk sig c g (EUnpackPack mp schema w payload body) ins (TyUnpackPack kpi (Is r) dp db) = case schema of
    TExists flag k b -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero r) of
        Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
            Refl ->
                TyUnpackPack
                    (kindWk sig c g mp ins kpi)
                    (Is (shiftTy c r))
                    (tyWk sig c g (EPack (TExists flag k b) w payload) ins dp)
                    (tyWk sig (Succ (Succ c)) (ETerm b : EType k : g) body (InsS (InsS ins)) db)
tyWk sig c g (ECoApp f co) ins (TyCoApp df dco) = case coArrBody (typeOfD sig g f df) of
    Is b -> case shiftInstTy Zero c LEZero (coerRepl co) b of
        Refl -> TyCoApp (tyWk sig c g f ins df) (coWk sig c g co ins dco)
tyWk sig c g (ECoAppR f co) ins (TyCoAppR df dco) = case rcoArrBody (typeOfD sig g f df) of
    Is b -> case shiftInstTy Zero c LEZero (repRepl co) b of
        Refl -> TyCoAppR (tyWk sig c g f ins df) (rcoWk sig c g co ins dco)
tyWk sig c g (ECast e co) ins (TyCast de dco kt) = case coEnds sig g co dco of
    Is2 _ t2 -> TyCast (tyWk sig c g e ins de) (coWk sig c g co ins dco) (runtimeWk sig c g t2 ins kt)
tyWk sig c g (ECastR e rco) ins (TyCastR de drco kt) = case rcoEnds sig g rco drco of
    Is2 _ t2 -> TyCastR (tyWk sig c g e ins de) (rcoWk sig c g rco ins drco) (runtimeWk sig c g t2 ins kt)
tyWk sig c g (ESubMult e sc) ins (TySubMult de dsc) =
    TySubMult (tyWk sig c g e ins de) (subMultWk sig c g sc ins dsc)
tyWk sig c g (ECon d _ ts _ xs kos es) ins (TyCon l lc ka slotsOk) = case algKinds sig l of
    Is ks -> case algConsVal sig l of
        Is cs -> case lookupVal cs lc of
            Is (MkCon slots) -> case shiftRevTys c ts of
                Refl -> case shiftApplyTyArgs c (TCon d) ts of
                    Refl ->
                        TyCon
                            l
                            lc
                            (kargsWk sig c g ts ks [] ins ka)
                            (slotsOkWk sig c g slots xs kos es (revTys ts) ins slotsOk)
tyWk sig c g (ECaseMatch e r m u) ins (TyCaseMatch de kr dm du) = TyCaseMatch (tyWk sig c g e ins de) (runtimeWk sig c g r ins kr) (tyWk sig c g m ins dm) (tyWk sig c g u ins du)
tyWk sig c g (ESolo e) ins (TySolo ka de) = case typeOfD sig g e de of
    Is a -> TySolo (kindWk sig c g a ins ka) (tyWk sig c g e ins de)
tyWk sig c g (ECaseSolo e arm) ins (TyCaseSolo mult de da kr) = case typeOfD sig g arm da of
    Is (TArr _ _ _ _ _ _ r) -> case soloArmMultShift c mult of
        Refl -> TyCaseSolo mult (tyWk sig c g e ins de) (tyWk sig c g arm ins da) (runtimeWk sig c g r ins kr)
tyWk sig c g (EIntAdd _ a b) ins (TyIntAdd da db) =
    TyIntAdd (tyWk sig c g a ins da) (tyWk sig c g b ins db)
tyWk sig c g (EPrimOp1 _ _ a) ins (TyPrimOp1 da) =
    TyPrimOp1 (tyWk sig c g a ins da)
tyWk sig c g (EPrimOp2 _ _ a b) ins (TyPrimOp2 da db) =
    TyPrimOp2 (tyWk sig c g a ins da) (tyWk sig c g b ins db)
tyWk sig c g (EUTuple rs ts es) ins (TyUTuple dues) =
    TyUTuple (utupleExprsWk sig c g rs ts es ins dues)
tyWk sig c g (ECaseUTuple e r arm) ins (TyCaseUTuple de ku kr@(RuntimeType _ krt) darm) =
    case typeOfD sig g e de of
        Is (TUnboxedTuple rs ts) -> case kindOfD sig g r krt of
            Is (KTy KClassSort hr) -> case shiftUTupleAltTy c rs ts hr r of
                Refl -> TyCaseUTuple (tyWk sig c g e ins de) (kutupleTysWk sig c g rs ts ins ku) (runtimeWk sig c g r ins kr) (tyWk sig c g arm ins darm)
tyWk sig c g (EUSum rs ts _ e) ins (TyUSum ku l de) =
    TyUSum (kutupleTysWk sig c g rs ts ins ku) (lookupShiftTy @c l) (tyWk sig c g e ins de)
tyWk sig c g (ECaseUSum e r arms) ins (TyCaseUSum de ku kr@(RuntimeType _ krt) darms) =
    case typeOfD sig g e de of
        Is (TUnboxedSum rs ts) -> case kindOfD sig g r krt of
            Is (KTy KClassSort hr) ->
                TyCaseUSum
                    (tyWk sig c g e ins de)
                    (kutupleTysWk sig c g rs ts ins ku)
                    (runtimeWk sig c g r ins kr)
                    (usumAltsWk sig c g rs ts hr r arms ins darms)
tyWk sig c g (ECaseLit e r _ arms def) ins (TyCaseLit de result valid ds df) = case typeOfD sig g e de of
    Is (TPrim p) -> case shiftShiftTy (LEZero :: LE Zero c) r of
        Refl -> TyCaseLit (tyWk sig c g e ins de) (runtimeWk sig c g r ins result) valid (litBranchesWk sig (Succ c) (ETerm (TPrim p) : g) arms (InsS ins) ds) (tyWk sig (Succ c) (ETerm (TPrim p) : g) def (InsS ins) df)
tyWk sig c g (ECase q e r alts) ins (TyCase kq de l@(LookupAlg ld _) ka kr@(RuntimeType _ krt) ok) = case conPartsKArgs ld (typeOfD sig g e de) ka of
    Is2 d ts -> case kindOfD sig g r krt of
        Is (KTy KClassSort hr) -> case algKinds sig l of
            Is ks -> case algConsVal sig l of
                Is cs -> case shiftApplyTyArgs c (TCon d) ts of
                    Refl ->
                        TyCase
                            (kindWk sig c g q ins kq)
                            (tyWk sig c g e ins de)
                            l
                            (kargsWk sig c g ts ks [] ins ka)
                            (runtimeWk sig c g r ins kr)
                            (altsWk sig c g q alts cs ts hr r ins ok)
tyWk sig c g (ECaseR q i e co r alts) ins (TyCaseR kq de ki dco l@(LookupAlg ld _) ka kr ok) = case shiftReflect c e of
    Refl -> case conPartsKArgs ld (typeOfD sig g e de) ka of
        Is2 d ts -> case algKinds sig l of
            Is ks -> case algConsVal sig l of
                Is cs -> case shiftApplyTyArgs c (TCon d) ts of
                    Refl ->
                        TyCaseR
                            (kindWk sig c g q ins kq)
                            (tyWk sig c g e ins de)
                            (kindWk sig c g i ins ki)
                            (coWk sig c g co ins dco)
                            l
                            (kargsWk sig c g ts ks [] ins ka)
                            (kindWk sig c g r ins kr)
                            (altsRWk sig c g q alts cs ts i r ins ok)
tyWk sig c g (ELet mp a e b) ins (TyLet kpi ka de db fr li) = case typeOfD sig (ETerm a : g) b db of
    Is r -> case shiftInstTy Zero c LEZero (coerRepl (CoRefl unitBody)) r of
        Refl ->
            TyLet
                (kindWk sig c g mp ins kpi)
                (kindWk sig c g a ins ka)
                (tyWk sig c g e ins de)
                (tyWk sig (Succ c) (ETerm a : g) b (InsS ins) db)
                (freshShiftTy (Succ c) fr)
                (letIndexShift c mp b li)
tyWk sig c g (EFix a e) ins (TyFix ka de) = case shiftShiftTy (LEZero :: LE Zero c) a of
    Refl -> TyFix (kindWk sig c g a ins ka) (tyWk sig (Succ c) (ETerm a : g) e (InsS ins) de)
tyWk sig c g (EAbsurd r co) ins (TyAbsurd dco ap kr) = TyAbsurd (coWk sig c g co ins dco) (apartShift @c ap) (runtimeWk sig c g r ins kr)
tyWk sig c g (ESizeOrdLam p e) ins (TySizeOrdLam isop kp (Is r) kr de) = case shiftShiftTy (LEZero :: LE Zero c) r of
    Refl ->
        TySizeOrdLam
            (isSizeOrdPredShift @c isop)
            (kindWk sig c g p ins kp)
            (Is (shiftTy c r))
            (kindWk sig c g r ins kr)
            (tyWk sig (Succ c) (ESizeOrd p : g) e (InsS ins) de)
tyWk sig c g (ESizeSubLam a b e) ins (TySizeSubLam ka kb (Is r) kr de) = case shiftShiftTy (LEZero :: LE Zero c) r of
    Refl ->
        TySizeSubLam
            (kindWk sig c g a ins ka)
            (kindWk sig c g b ins kb)
            (Is (shiftTy c r))
            (kindWk sig c g r ins kr)
            (tyWk sig (Succ c) (ESizeSub a b : g) e (InsS ins) de)
tyWk sig c g (ESizeOrdApp f ev) ins (TySizeOrdApp df dev) =
    TySizeOrdApp (tyWk sig c g f ins df) (sizeOrdWk sig c g ev ins dev)
tyWk sig c g (ESizeSubApp f sc) ins (TySizeSubApp df dsc) =
    TySizeSubApp (tyWk sig c g f ins df) (sizeSubWk sig c g sc ins dsc)
tyWk sig c g (EDelay s i f body) ins (TyDelay kmf ki kf dbody) = case kindOfD sig g f kf of
    Is (KFun mf _ _) -> case shiftSizeSortKind c s of
        Refl -> case shiftShiftTy (LEZero :: LE Zero c) i of
            Refl -> case shiftShiftTy (LEZero :: LE Zero c) f of
                Refl -> TyDelay (kindWk sig c g mf ins kmf) (kindWk sig c g i ins ki) (kindWk sig c g f ins kf) (tyWk sig c g body ins dbody)
tyWk sig c g (EForce j ev d) ins (TyForce dd kj dev) =
    TyForce (tyWk sig c g d ins dd) (kindWk sig c g j ins kj) (sizeOrdWk sig c g ev ins dev)
tyWk sig c g (ECoerceSize e sc) ins (TyCoerceSize de dsc) =
    TyCoerceSize (tyWk sig c g e ins de) (sizeSubWk sig c g sc ins dsc)
tyWk sig c g (ECloseCo tgt body) ins (TyCloseCo okTgt dbody) =
    case shiftCloseCoInftyTy c tgt of
        Refl -> case shiftCloseCoBodyTy c tgt of
            Refl -> TyCloseCo (closeCoTargetOkWk sig c g tgt ins okTgt) (tyWk sig (Succ c) (EType (kVal TSize) : g) body (InsS ins) dbody)
tyWk sig c g (ETy t) ins (TyRepIndex iri hk) =
    TyRepIndex (isRepIndexTyShift @c iri) (kindWk sig c g t ins hk)
tyWk sig c g (ETy (TFam _ args)) ins (TyIdxFamily l ka kr) = case lookupVal sig l of
    Is (MkIdxFamilyDecl ks res _ _) -> case shiftRevTys c args of
        Refl -> case shiftParamsU c (revTys args) res of
            Refl -> TyIdxFamily l (kargsWk sig c g args ks [] ins ka) (kindWk sig c g (substParams (revTys args) res) ins kr)

-- | Weakening for unboxed tuple element expressions.
utupleExprsWk ::
    forall en g' m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (rs :: List Ty) (ts :: List Ty) (es :: List Expr) ->
    Insert c en g g' ->
    UTupleExprsOkM m sig g rs ts es ->
    UTupleExprsOkM m sig g' (shiftTys c rs) (shiftTys c ts) (shiftEs c es)
utupleExprsWk _ _ _ [] [] [] _ UTupleNil = UTupleNil
utupleExprsWk sig c g (r : rs) (t : ts) (e : es) ins (UTupleCons kr kt de rest) =
    UTupleCons (kindWk sig c g r ins kr) (kindWk sig c g t ins kt) (tyWk sig c g e ins de) (utupleExprsWk sig c g rs ts es ins rest)
utupleExprsWk _ _ _ [] (_ : _) _ _ du = case du of {}
utupleExprsWk _ _ _ [] [] (_ : _) _ du = case du of {}
utupleExprsWk _ _ _ (_ : _) [] _ _ du = case du of {}
utupleExprsWk _ _ _ (_ : _) (_ : _) [] _ du = case du of {}

-- | Weakening for unboxed sum case alternatives.
usumAltsWk ::
    forall en g' m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (rs :: List Ty) (ts :: List Ty) (hr :: Ty) (r :: Ty) (arms :: List Expr) ->
    Insert c en g g' ->
    USumAltsOkM m sig g rs ts hr r arms ->
    USumAltsOkM m sig g' (shiftTys c rs) (shiftTys c ts) (shiftTy c hr) (shiftTy c r) (shiftEs c arms)
usumAltsWk _ _ _ [] [] _ _ [] _ USumAltsNil = USumAltsNil
usumAltsWk sig c g (_ : rs) (_ : ts) hr r (arm : arms) ins (USumAltsCons darm rest) =
    USumAltsCons (tyWk sig c g arm ins darm) (usumAltsWk sig c g rs ts hr r arms ins rest)
usumAltsWk _ _ _ [] (_ : _) _ _ _ _ da = case da of {}
usumAltsWk _ _ _ [] [] _ _ (_ : _) _ da = case da of {}
usumAltsWk _ _ _ (_ : _) [] _ _ _ _ da = case da of {}
usumAltsWk _ _ _ (_ : _) (_ : _) _ _ [] _ da = case da of {}

-- | 'tyWk' on the alternatives of an ordinary match.
altsWk ::
    forall en g' m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (hr :: Ty) (r :: Ty) ->
    Insert c en g g' ->
    AltsOkM m sig g q alts cs ts hr r ->
    AltsOkM m sig g' (shiftTy c q) (shiftEs c alts) cs (shiftTys c ts) (shiftTy c hr) (shiftTy c r)
altsWk _ _ _ _ [] _ _ _ _ _ AltsNil = AltsNil
altsWk sig c g q (alt : alts) (MkCon slots : cs) ts hr r ins (AltsCons sm d ds) =
    case slotMultsPis q slots (tyArgs (revTys ts)) sm of
        Is pis -> case shiftRevTys c ts of
            Refl -> case shiftTyArgs c (revTys ts) of
                Refl -> case shiftGAltTyH c slots pis (revTys ts) hr r of
                    Refl -> AltsCons (shiftSlotMultsOk c q slots (tyArgs (revTys ts)) sm) (tyWk sig c g alt ins d) (altsWk sig c g q alts cs ts hr r ins ds)
altsWk _ _ _ _ (_ : _) [] _ _ _ _ ok = case ok of {}

-- | 'tyWk' on the alternatives of a retained match.
altsRWk ::
    forall en g' d j m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (i :: Ty) (r :: Ty) ->
    Insert c en g g' ->
    AltsROkM m sig g q alts cs ts i d j r ->
    AltsROkM m sig g' (shiftTy c q) (shiftEs c alts) cs (shiftTys c ts) (shiftTy c i) d j (shiftTy c r)
altsRWk _ _ _ _ [] [] _ _ _ _ AltsRNil = AltsRNil
altsRWk sig c g q (alt : alts) (MkCon slots : cs) ts i r ins (AltsRCons fo fm d ds) =
    case fieldsMultsVal slots fo of
        Is2 mpis fs -> case fieldMultsPis q mpis (tyArgs (revTys ts)) fm of
            Is pis -> case shiftRevTys c ts of
                Refl -> case shiftTyArgs c (revTys ts) of
                    Refl -> case shiftAltTy @d @j c pis fs (tyArgs (revTys ts)) i ts r [] of
                        Refl -> AltsRCons fo (shiftFieldMultsOk c q mpis (tyArgs (revTys ts)) fm) (tyWk sig c g alt ins d) (altsRWk sig c g q alts cs ts i r ins ds)
altsRWk sig c g q (alt : alts) (MkCon slots : cs) ts i r ins (AltsRConsGadt grs sm d ds) =
    case slotMultsPis q slots (tyArgs (revTys ts)) sm of
        Is pis -> case shiftRevTys c ts of
            Refl -> case shiftTyArgs c (revTys ts) of
                Refl -> case shiftGAltRTy @d @j c slots pis (revTys ts) i ts (slotOrder slots) r [] [] [] of
                    Refl -> AltsRConsGadt grs (shiftSlotMultsOk c q slots (tyArgs (revTys ts)) sm) (tyWk sig c g alt ins d) (altsRWk sig c g q alts cs ts i r ins ds)
altsRWk _ _ _ _ (_ : _) [] _ _ _ _ ok = case ok of {}
altsRWk _ _ _ _ [] (_ : _) _ _ _ _ ok = case ok of {}

-- | Weakening on the arguments of a construction.
slotsOkWkEnv ::
    forall en g' m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) ->
    Insert c en g g' ->
    SlotsOkM m sig g slots xs kos es env ->
    SlotsOkM m sig g' slots (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) (shiftArgs c env)
slotsOkWkEnv _ _ _ [] [] [] [] _ _ SlotsNil = SlotsNil
slotsOkWkEnv sig c g (SEx k : slots) (x : xs) kos es env ins (SlotsEx kx rest) =
    case shiftParamsDK Zero c env k of
        Refl -> SlotsEx (kindWk sig c g x ins kx) (slotsOkWkEnv sig c g slots xs kos es (ArgTy x : env) ins rest)
slotsOkWkEnv sig c g (SEq _ _ (MkEqn l rt) : slots) xs (RANom k : kos) es env ins (SlotsEq dk rest) =
    case shiftParamsDTy Zero c env l of
        Refl -> case shiftParamsDTy Zero c env rt of
            Refl -> SlotsEq (coWk sig c g k ins dk) (slotsOkWkEnv sig c g slots xs kos es (ArgCo k : env) ins rest)
slotsOkWkEnv sig c g (SEqR (MkEqn l rt) : slots) xs (RARep k : kos) es env ins (SlotsEqR dk rest) =
    case shiftParamsDTy Zero c env l of
        Refl -> case shiftParamsDTy Zero c env rt of
            Refl -> SlotsEqR (rcoWk sig c g k ins dk) (slotsOkWkEnv sig c g slots xs kos es env ins rest)
slotsOkWkEnv sig c g (SField _ f : slots) xs kos (e : es) env ins (SlotsField kf de rest) =
    case shiftParamsDTy Zero c env f of
        Refl -> case shiftReflect c e of
            Refl -> SlotsField (kindWk sig c (relCtx g) (substParamsD Zero env f) (insertRel g ins) kf) (tyWk sig c g e ins de) (slotsOkWkEnv sig c g slots xs kos es (ArgTy (reflect e) : env) ins rest)
slotsOkWkEnv sig c g (SPrimField _ : slots) xs kos (e : es) env ins (SlotsPrim de rest) =
    SlotsPrim (tyWk sig c g e ins de) (slotsOkWkEnv sig c g slots xs kos es env ins rest)
slotsOkWkEnv sig c g (SSizeOrd rel s l rt : slots) xs (RASizeOrd ev : kos) es env ins (SlotsSizeOrd dev rest) =
    case shiftSizeOrdPred c rel s (substParamsD Zero env l) (substParamsD Zero env rt) of
        Refl -> case shiftParamsDTy Zero c env l of
            Refl -> case shiftParamsDTy Zero c env rt of
                Refl -> SlotsSizeOrd (sizeOrdWk sig c g ev ins dev) (slotsOkWkEnv sig c g slots xs kos es env ins rest)

-- | 'slotsOkWkEnv' at an environment of type entries.
slotsOkWk ::
    forall en g' m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Ty) ->
    Insert c en g g' ->
    SlotsOkM m sig g slots xs kos es (tyArgs env) ->
    SlotsOkM m sig g' slots (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) (tyArgs (shiftTys c env))
slotsOkWk sig c g slots xs kos es env ins ok = case shiftTyArgs c env of
    Refl -> slotsOkWkEnv sig c g slots xs kos es (tyArgs env) ins ok

-- | A shift preserves an algebraic application head.
rigidHeadShift :: forall (c :: Nat) f. RigidHead f -> RigidHead (shiftTy c f)
rigidHeadShift RigidCon = RigidCon
rigidHeadShift (RigidApp h) = RigidApp (rigidHeadShift @c h)

-- | A shift keeps the outer head tag of a type.
tyHeadShift :: forall (c :: Nat) t h. TyHead t h -> TyHead (shiftTy c t) h
tyHeadShift THArr = THArr
tyHeadShift THAll = THAll
tyHeadShift THPi = THPi
tyHeadShift THCoArr = THCoArr
tyHeadShift THCoArrR = THCoArrR
tyHeadShift THCon = THCon
tyHeadShift THPrim = THPrim
tyHeadShift THPro = THPro
tyHeadShift (THApp h) = THApp (rigidHeadShift @c h)
tyHeadShift THExists = THExists
tyHeadShift THMatchability = THMatchability
tyHeadShift THMultiplicity = THMultiplicity
tyHeadShift THMultOne = THMultOne
tyHeadShift THMultMany = THMultMany
tyHeadShift THMultMul = THMultMul
tyHeadShift THSize = THSize
tyHeadShift THExtSize = THExtSize
tyHeadShift THSize0 = THSize0
tyHeadShift THSizeUp = THSizeUp
tyHeadShift THSizeFin = THSizeFin
tyHeadShift THSizeInfty = THSizeInfty
tyHeadShift THSizeLtFin = THSizeLtFin
tyHeadShift THSizeLtExt = THSizeLtExt
tyHeadShift THSizeLeFin = THSizeLeFin
tyHeadShift THSizeLeExt = THSizeLeExt
tyHeadShift THSizeSub = THSizeSub
tyHeadShift THDelayedFin = THDelayedFin
tyHeadShift THDelayedExt = THDelayedExt
tyHeadShift THSizeArr = THSizeArr
tyHeadShift THSort = THSort
tyHeadShift THTypeHeadType = THTypeHeadType
tyHeadShift THTypeHeadConstraint = THTypeHeadConstraint
tyHeadShift THLevity = THLevity
tyHeadShift THLevLifted = THLevLifted
tyHeadShift THLevUnlifted = THLevUnlifted
tyHeadShift THRuntimeRep = THRuntimeRep
tyHeadShift THRepBoxed = THRepBoxed
tyHeadShift THRepScalar = THRepScalar
tyHeadShift THRepTuple = THRepTuple
tyHeadShift THRepSum = THRepSum
tyHeadShift THStatePrim = THStatePrim
tyHeadShift THUTuple = THUTuple
tyHeadShift THUSum = THUSum

-- | A shift keeps two types with different heads apart.
apartShift :: forall (c :: Nat) t1 t2. Apart t1 t2 -> Apart (shiftTy c t1) (shiftTy c t2)
apartShift (ApartLit same order) = ApartLit same order
apartShift (ApartMatch n) = ApartMatch n
apartShift (ApartScalarRep n) = ApartScalarRep n
apartShift (ApartArrMatch n) = ApartArrMatch n
apartShift (ApartArrMode n) = ApartArrMode n
apartShift (ApartAllMode n) = ApartAllMode n
apartShift (ApartPiMode n) = ApartPiMode n
apartShift (ApartPro n) = ApartPro n
apartShift (ApartCon n) = ApartCon n
apartShift (ApartHead h1 h2 n) = ApartHead (tyHeadShift @c h1) (tyHeadShift @c h2) n

-- | Shifting an empty field-multiplicity list is empty for every telescope.
shiftSlotPisNil :: foreach (c :: Nat) (slots :: List Slot) -> shiftSlotPis c slots [] :~: []
shiftSlotPisNil _ [] = Refl
shiftSlotPisNil c (SEx _ : slots) = shiftSlotPisNil (Succ c) slots
shiftSlotPisNil c (SEq _ _ _ : slots) = shiftSlotPisNil (Succ c) slots
shiftSlotPisNil c (SEqR _ : slots) = shiftSlotPisNil (Succ c) slots
shiftSlotPisNil c (SPrimField _ : slots) = shiftSlotPisNil c slots
shiftSlotPisNil c (SSizeOrd _ _ _ _ : slots) = shiftSlotPisNil c slots
shiftSlotPisNil _ (SField _ _ : _) = Refl

-- | A shift moves into the type of an alternative of an ordinary match.
shiftGAltTyEnv ::
    foreach (c :: Nat) (slots :: List Slot) (pis :: List Ty) (env :: List Arg) (r :: Ty) ->
    shiftTy c (galtTy slots pis env r) :~: galtTy slots (shiftSlotPis c slots pis) (shiftArgs c env) (shiftTy c r)
shiftGAltTyEnv _ [] _ _ _ = Refl
shiftGAltTyEnv c (SEx k : slots) pis env r =
    case shiftGAltTyEnv (Succ c) slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r) of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                Refl -> case shiftParamsDK Zero c env k of
                    Refl -> Refl
shiftGAltTyEnv c (SEq k1 k2 (MkEqn l rt) : slots) pis env r =
    case shiftGAltTyEnv (Succ c) slots pis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero r) of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                Refl -> case shiftParamsDK Zero c env k1 of
                    Refl -> case shiftParamsDK Zero c env k2 of
                        Refl -> case shiftParamsDTy Zero c env l of
                            Refl -> case shiftParamsDTy Zero c env rt of
                                Refl -> Refl
shiftGAltTyEnv c (SEqR (MkEqn l rt) : slots) pis env r =
    case shiftGAltTyEnv (Succ c) slots pis (shiftArgs Zero env) (shiftTy Zero r) of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                Refl -> case shiftParamsDTy Zero c env l of
                    Refl -> case shiftParamsDTy Zero c env rt of
                        Refl -> Refl
shiftGAltTyEnv c (SPrimField p : slots) pis env r = case shiftPrimRepTy c p of
    Refl -> case shiftGAltTyEnv c slots pis env r of Refl -> Refl
shiftGAltTyEnv c (SSizeOrd rel s l rt : slots) pis env r =
    case shiftSizeOrdPred c rel s (substParamsD Zero env l) (substParamsD Zero env rt) of
        Refl -> case shiftParamsDTy Zero c env l of
            Refl -> case shiftParamsDTy Zero c env rt of
                Refl -> case shiftGAltTyEnv c slots pis env r of
                    Refl -> Refl
shiftGAltTyEnv c (SField _ f : slots) (altPi : pis) env r =
    case shiftRetFun c ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)) of
        Refl ->
            case shiftGAltTyEnv (Succ c) slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r) of
                Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
                    Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                        Refl -> case shiftParamsDTy Zero c env f of
                            Refl -> Refl
shiftGAltTyEnv c (SField _ f : slots) [] env r =
    case shiftSlotPisNil (Succ c) slots of
        Refl -> case shiftRetFun c ModeP Required TMultMany (substParamsD Zero env f) (galtTy slots [] (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)) of
            Refl ->
                case shiftGAltTyEnv (Succ c) slots [] (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r) of
                    Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
                        Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                            Refl -> case shiftParamsDTy Zero c env f of
                                Refl -> Refl

-- | 'shiftGAltTyEnv' at an environment of type entries.
shiftGAltTy ::
    foreach (c :: Nat) (slots :: List Slot) (pis :: List Ty) (env :: List Ty) (r :: Ty) ->
    shiftTy c (galtTy slots pis (tyArgs env) r) :~: galtTy slots (shiftSlotPis c slots pis) (tyArgs (shiftTys c env)) (shiftTy c r)
shiftGAltTy c slots pis env r =
    case eqTy
        (shiftTy c (galtTy slots pis (tyArgs env) r))
        (galtTy slots (shiftSlotPis c slots pis) (tyArgs (shiftTys c env)) (shiftTy c r)) of
        Just Refl -> Refl
        Nothing -> case shiftTyArgs c env of
            Refl -> shiftGAltTyEnv c slots pis (tyArgs env) r

-- | Shifting commutes with 'galtTyHead'.
shiftGAltTyHead :: foreach (c :: Nat) (slots :: List Slot) (hr :: Ty) -> shiftTy c (galtTyHead slots hr) :~: galtTyHead slots (shiftTy c hr)
shiftGAltTyHead _ [] _ = Refl
shiftGAltTyHead _ (_ : _) _ = Refl

-- | A shift moves into the representation-polymorphic type of an alternative of an ordinary match.
shiftGAltTyHEnv ::
    foreach (c :: Nat) (slots :: List Slot) (pis :: List Ty) (env :: List Arg) (hr :: Ty) (r :: Ty) ->
    shiftTy c (galtTyH slots pis env hr r) :~: galtTyH slots (shiftSlotPis c slots pis) (shiftArgs c env) (shiftTy c hr) (shiftTy c r)
shiftGAltTyHEnv _ [] _ _ _ _ = Refl
shiftGAltTyHEnv c (SEx k : slots) pis env hr r =
    case shiftGAltTyHEnv (Succ c) slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero hr) (shiftTy Zero r) of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> case shiftShiftTy (LEZero :: LE Zero c) hr of
                Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                    Refl -> case shiftParamsDK Zero c env k of
                        Refl -> Refl
shiftGAltTyHEnv c (SEq k1 k2 (MkEqn l rt) : slots) pis env hr r =
    case shiftGAltTyHEnv (Succ c) slots pis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero hr) (shiftTy Zero r) of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> case shiftShiftTy (LEZero :: LE Zero c) hr of
                Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                    Refl -> case shiftParamsDK Zero c env k1 of
                        Refl -> case shiftParamsDK Zero c env k2 of
                            Refl -> case shiftParamsDTy Zero c env l of
                                Refl -> case shiftParamsDTy Zero c env rt of
                                    Refl -> Refl
shiftGAltTyHEnv c (SEqR (MkEqn l rt) : slots) pis env hr r =
    case shiftGAltTyHEnv (Succ c) slots pis (shiftArgs Zero env) (shiftTy Zero hr) (shiftTy Zero r) of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> case shiftShiftTy (LEZero :: LE Zero c) hr of
                Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                    Refl -> case shiftParamsDTy Zero c env l of
                        Refl -> case shiftParamsDTy Zero c env rt of
                            Refl -> Refl
shiftGAltTyHEnv c (SPrimField p : slots) pis env hr r =
    case shiftPrimRepTy c p of
        Refl -> case shiftGAltTyHead c slots hr of
            Refl -> case shiftGAltTyHEnv c slots pis env hr r of Refl -> Refl
shiftGAltTyHEnv c (SSizeOrd rel s l rt : slots) pis env hr r =
    case shiftSizeOrdPred c rel s (substParamsD Zero env l) (substParamsD Zero env rt) of
        Refl -> case shiftParamsDTy Zero c env l of
            Refl -> case shiftParamsDTy Zero c env rt of
                Refl -> case shiftGAltTyHEnv c slots pis env hr r of
                    Refl -> Refl
shiftGAltTyHEnv c (SField _ f : slots) (altPi : pis) env hr r =
    case shiftGAltTyHead c slots hr of
        Refl -> case shiftRetFunH c ModeP Required altPi (galtTyHead slots hr) (substParamsD Zero env f) (galtTyH slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero hr) (shiftTy Zero r)) of
            Refl ->
                case shiftGAltTyHEnv (Succ c) slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero hr) (shiftTy Zero r) of
                    Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
                        Refl -> case shiftShiftTy (LEZero :: LE Zero c) hr of
                            Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                                Refl -> case shiftParamsDTy Zero c env f of
                                    Refl -> Refl
shiftGAltTyHEnv c (SField _ f : slots) [] env hr r =
    case shiftSlotPisNil (Succ c) slots of
        Refl -> case shiftGAltTyHead c slots hr of
            Refl -> case shiftRetFunH c ModeP Required TMultMany (galtTyHead slots hr) (substParamsD Zero env f) (galtTyH slots [] (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero hr) (shiftTy Zero r)) of
                Refl ->
                    case shiftGAltTyHEnv (Succ c) slots [] (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero hr) (shiftTy Zero r) of
                        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
                            Refl -> case shiftShiftTy (LEZero :: LE Zero c) hr of
                                Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                                    Refl -> case shiftParamsDTy Zero c env f of
                                        Refl -> Refl

-- | 'shiftGAltTyHEnv' at an environment of type entries.
shiftGAltTyH ::
    foreach (c :: Nat) (slots :: List Slot) (pis :: List Ty) (env :: List Ty) (hr :: Ty) (r :: Ty) ->
    shiftTy c (galtTyH slots pis (tyArgs env) hr r) :~: galtTyH slots (shiftSlotPis c slots pis) (tyArgs (shiftTys c env)) (shiftTy c hr) (shiftTy c r)
shiftGAltTyH c slots pis env hr r = case shiftTyArgs c env of
    Refl -> shiftGAltTyHEnv c slots pis (tyArgs env) hr r

-- | A shift moves into the type of an alternative of a GADT retained match.
shiftGAltRTyEnv ::
    forall d j.
    foreach (c :: Nat) (slots :: List Slot) (pis :: List Ty) (env :: List Arg) (i :: Ty) (ts :: List Ty) (ord :: List SlotTag) (r :: Ty) (accXs :: List Ty) (accKos :: List RArg) (accEs :: List Expr) ->
    shiftTy c (galtRTy slots pis env i d j ts ord r accXs accKos accEs)
        :~: galtRTy slots (shiftSlotPis c slots pis) (shiftArgs c env) (shiftTy c i) d j (shiftTys c ts) ord (shiftTy c r) (shiftTys c accXs) (shiftRArgs c accKos) (shiftEs c accEs)
shiftGAltRTyEnv c [] _ _ _ ts ord r accXs accKos accEs =
    case shiftShiftTy (LEZero :: LE Zero c) r of
        Refl -> case shiftTConAppE @d c ts of
            Refl -> case shiftReflectCon @d @j c ts ord (revTys accXs) (revRArgs accKos) (revEs accEs) of
                Refl -> case shiftRevTys c accXs of
                    Refl -> case shiftRevRArgs c accKos of
                        Refl -> case shiftRevEs c accEs of
                            Refl -> Refl
shiftGAltRTyEnv c (SEx k : slots) pis env i ts ord r accXs accKos accEs =
    case shiftGAltRTyEnv @d @j (Succ c) slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero i) (shiftTys Zero ts) ord (shiftTy Zero r) (TVar Zero : shiftTys Zero accXs) (shiftRArgs Zero accKos) (shiftEs Zero accEs) of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> case shiftShiftTy (LEZero :: LE Zero c) i of
                Refl -> case shiftShiftTys (LEZero :: LE Zero c) ts of
                    Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                        Refl -> case shiftShiftTys (LEZero :: LE Zero c) accXs of
                            Refl -> case shiftShiftRArgs (LEZero :: LE Zero c) accKos of
                                Refl -> case shiftShiftEs (LEZero :: LE Zero c) accEs of
                                    Refl -> case shiftParamsDK Zero c env k of
                                        Refl -> Refl
shiftGAltRTyEnv c (SEq k1 k2 (MkEqn l rt) : slots) pis env i ts ord r accXs accKos accEs =
    case shiftGAltRTyEnv @d @j (Succ c) slots pis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero i) (shiftTys Zero ts) ord (shiftTy Zero r) (shiftTys Zero accXs) (RANom (CoVar Zero) : shiftRArgs Zero accKos) (shiftEs Zero accEs) of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> case shiftShiftTy (LEZero :: LE Zero c) i of
                Refl -> case shiftShiftTys (LEZero :: LE Zero c) ts of
                    Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                        Refl -> case shiftShiftTys (LEZero :: LE Zero c) accXs of
                            Refl -> case shiftShiftRArgs (LEZero :: LE Zero c) accKos of
                                Refl -> case shiftShiftEs (LEZero :: LE Zero c) accEs of
                                    Refl -> case shiftParamsDK Zero c env k1 of
                                        Refl -> case shiftParamsDK Zero c env k2 of
                                            Refl -> case shiftParamsDTy Zero c env l of
                                                Refl -> case shiftParamsDTy Zero c env rt of
                                                    Refl -> Refl
shiftGAltRTyEnv c (SEqR (MkEqn l rt) : slots) pis env i ts ord r accXs accKos accEs =
    case shiftGAltRTyEnv @d @j (Succ c) slots pis (shiftArgs Zero env) (shiftTy Zero i) (shiftTys Zero ts) ord (shiftTy Zero r) (shiftTys Zero accXs) (RARep (RCoVar Zero) : shiftRArgs Zero accKos) (shiftEs Zero accEs) of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> case shiftShiftTy (LEZero :: LE Zero c) i of
                Refl -> case shiftShiftTys (LEZero :: LE Zero c) ts of
                    Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                        Refl -> case shiftShiftTys (LEZero :: LE Zero c) accXs of
                            Refl -> case shiftShiftRArgs (LEZero :: LE Zero c) accKos of
                                Refl -> case shiftShiftEs (LEZero :: LE Zero c) accEs of
                                    Refl -> case shiftParamsDTy Zero c env l of
                                        Refl -> case shiftParamsDTy Zero c env rt of
                                            Refl -> Refl
shiftGAltRTyEnv _ (SPrimField _ : _) _ _ _ _ _ _ _ _ _ = Refl
shiftGAltRTyEnv _ (SSizeOrd _ _ _ _ : _) _ _ _ _ _ _ _ _ _ = Refl
shiftGAltRTyEnv c (SField _ f : slots) (_ : pis) env i ts ord r accXs accKos accEs =
    case shiftGAltRTyEnv @d @j (Succ c) slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero i) (shiftTys Zero ts) ord (shiftTy Zero r) (shiftTys Zero accXs) (shiftRArgs Zero accKos) (EVar Zero : shiftEs Zero accEs) of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> case shiftShiftTy (LEZero :: LE Zero c) i of
                Refl -> case shiftShiftTys (LEZero :: LE Zero c) ts of
                    Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                        Refl -> case shiftShiftTys (LEZero :: LE Zero c) accXs of
                            Refl -> case shiftShiftRArgs (LEZero :: LE Zero c) accKos of
                                Refl -> case shiftShiftEs (LEZero :: LE Zero c) accEs of
                                    Refl -> case shiftParamsDTy Zero c env f of
                                        Refl -> Refl
shiftGAltRTyEnv c (SField _ f : slots) [] env i ts ord r accXs accKos accEs =
    case shiftSlotPisNil (Succ c) slots of
        Refl ->
            case shiftGAltRTyEnv @d @j (Succ c) slots [] (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero i) (shiftTys Zero ts) ord (shiftTy Zero r) (shiftTys Zero accXs) (shiftRArgs Zero accKos) (EVar Zero : shiftEs Zero accEs) of
                Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
                    Refl -> case shiftShiftTy (LEZero :: LE Zero c) i of
                        Refl -> case shiftShiftTys (LEZero :: LE Zero c) ts of
                            Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                                Refl -> case shiftShiftTys (LEZero :: LE Zero c) accXs of
                                    Refl -> case shiftShiftRArgs (LEZero :: LE Zero c) accKos of
                                        Refl -> case shiftShiftEs (LEZero :: LE Zero c) accEs of
                                            Refl -> case shiftParamsDTy Zero c env f of
                                                Refl -> Refl

-- | 'shiftGAltRTyEnv' at an environment of type entries.
shiftGAltRTy ::
    forall d j.
    foreach (c :: Nat) (slots :: List Slot) (pis :: List Ty) (env :: List Ty) (i :: Ty) (ts :: List Ty) (ord :: List SlotTag) (r :: Ty) (accXs :: List Ty) (accKos :: List RArg) (accEs :: List Expr) ->
    shiftTy c (galtRTy slots pis (tyArgs env) i d j ts ord r accXs accKos accEs)
        :~: galtRTy slots (shiftSlotPis c slots pis) (tyArgs (shiftTys c env)) (shiftTy c i) d j (shiftTys c ts) ord (shiftTy c r) (shiftTys c accXs) (shiftRArgs c accKos) (shiftEs c accEs)
shiftGAltRTy c slots pis env i ts ord r accXs accKos accEs = case shiftTyArgs c env of
    Refl -> shiftGAltRTyEnv @d @j c slots pis (tyArgs env) i ts ord r accXs accKos accEs

-- | Weaken a runtime result type.
runtimeWk :: foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (t :: Ty) -> Insert c en g g' -> RuntimeType sig g h t -> RuntimeType sig g' (shiftTy c h) (shiftTy c t)
runtimeWk sig c g t i (RuntimeType kr d) = case kindOfD sig g t d of
    Is (KTy KClassSort (TTypeHead _ rep)) -> RuntimeType (kindWk sig c g rep i kr) (kindWk sig c g t i d)

-- | Weaken a wrapped runtime result type.
someRuntimeWk :: foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (t :: Ty) -> Insert c en g g' -> SomeRuntimeType sig g t -> SomeRuntimeType sig g' (shiftTy c t)
someRuntimeWk sig c g t i (SomeRuntimeType rt) = SomeRuntimeType (runtimeWk sig c g t i rt)

-- | Weaken each literal branch at the same depth.
litBranchesWk :: foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (es :: List Expr) -> Insert c en g g' -> LitBranchesM m sig g ks es t -> LitBranchesM m sig g' ks (shiftEs c es) (shiftTy c t)
litBranchesWk _ _ _ [] _ LBNil = LBNil
litBranchesWk sig c g (e : es) ins (LBCons de ds) = LBCons (tyWk sig c g e ins de) (litBranchesWk sig c g es ins ds)

-- | Weakening preserves values.
valueWk ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (v :: Expr) ->
    Insert c en g g' ->
    Value sig g v ->
    Value sig g' (shiftE c v)
valueWk sig c g v ins val = case val of
    VMatch -> VMatch
    VMultOne -> VMultOne
    VMultMany -> VMultMany
    VMultMul -> VMultMul
    VSize0 -> VSize0
    VSizeUp -> VSizeUp
    VSizeMax -> VSizeMax
    VSizeFin -> VSizeFin
    VSizeInfty -> VSizeInfty
    VLam -> VLam
    VLamR -> VLamR
    VTLam -> VTLam
    VCoLam -> VCoLam
    VCoLamR -> VCoLamR
    VSizeOrdLam -> VSizeOrdLam
    VSizeSubLam -> VSizeSubLam
    VDelay -> VDelay
    VCoerceSize eq vp -> case v of
        ECoerceSize body sc -> case isAtomSizeSubShift c sc of
            Refl -> VCoerceSize eq (valueWk sig c g body ins vp)
    VCloseCo icv vp -> case v of
        ECloseCo _ body -> VCloseCo (shiftIsCloseCoVal c icv) (valueWk sig (Succ c) (EType (kVal TSize) : g) body (InsS ins) vp)
    VCon ready -> case v of ECon _ _ _ _ _ _ es -> VCon (readyShift c es ready)
    VLit -> VLit
    VSolo -> VSolo
    VUTuple -> VUTuple
    VUSum -> VUSum
    VPack vp -> case v of
        EPack _ _ payload -> VPack (valueWk sig c g payload ins vp)
    VSubMult eq vp -> case v of
        ESubMult body sc -> case isAtomSubMultShift c sc of
            Refl -> VSubMult eq (valueWk sig c g body ins vp)
    VCastR crv -> case v of
        ECastR body rco -> VCastR (castRValWk sig c g body rco ins crv)

-- | Weakening preserves delayed values.
delayValWk ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (v :: Expr) ->
    Insert c en g g' ->
    DelayValue sig g v ->
    DelayValue sig g' (shiftE c v)
delayValWk _ _ _ _ _ DVDelay = DVDelay
delayValWk sig c g (ECoerceSize v _) ins (DVCoerceDelay vp) = DVCoerceDelay (valueWk sig c g v ins vp)
delayValWk sig c g (ECloseCo _ body) ins (DVCloseCoDelay vp) =
    DVCloseCoDelay (valueWk sig (Succ c) (EType (kVal TSize) : g) body (InsS ins) vp)

-- | Weakening preserves representational-cast values.
castRValWk ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (v :: Expr) (rco :: RCo) ->
    Insert c en g g' ->
    CastRValue sig g v rco ->
    CastRValue sig g' (shiftE c v) (shiftRCo c rco)
castRValWk _ _ _ _ _ _ CRVMatch = CRVMatch
castRValWk _ _ _ _ _ _ CRVMultOne = CRVMultOne
castRValWk _ _ _ _ _ _ CRVMultMany = CRVMultMany
castRValWk _ _ _ _ _ _ CRVMultMul = CRVMultMul
castRValWk _ _ _ _ _ _ CRVSize0 = CRVSize0
castRValWk _ _ _ _ _ _ CRVSizeUp = CRVSizeUp
castRValWk _ _ _ _ _ _ CRVSizeMax = CRVSizeMax
castRValWk _ _ _ _ _ _ CRVSizeFin = CRVSizeFin
castRValWk _ _ _ _ _ _ CRVSizeInfty = CRVSizeInfty
castRValWk _ _ _ _ _ _ CRVSolo = CRVSolo
castRValWk _ _ _ _ _ _ CRVUTuple = CRVUTuple
castRValWk _ _ _ _ _ _ CRVUSum = CRVUSum
castRValWk _ _ _ _ _ _ CRVLit = CRVLit
castRValWk _ c _ _ _ _ (CRVLam lv) = CRVLam (lamShift c lv)
castRValWk sig c g v _ ins (CRVPack vp) = case v of
    EPack _ _ payload -> CRVPack (valueWk sig c g payload ins vp)
castRValWk sig c g v _ ins (CRVSubMult eq vp) = case v of
    ESubMult body sc -> case isAtomSubMultShift c sc of
        Refl -> CRVSubMult eq (valueWk sig c g body ins vp)
castRValWk _ _ _ _ _ _ CRVDelay = CRVDelay
castRValWk sig c g v _ ins (CRVCoerceSize eq vp) = case v of
    ECoerceSize body sc -> case isAtomSizeSubShift c sc of
        Refl -> CRVCoerceSize eq (valueWk sig c g body ins vp)
castRValWk sig c g v _ ins (CRVCloseCo icv vp) = case v of
    ECloseCo _ body -> CRVCloseCo (shiftIsCloseCoVal c icv) (valueWk sig (Succ c) (EType (kVal TSize) : g) body (InsS ins) vp)
castRValWk sig c g (ECon _ _ _ _ _ _ es) rco ins (CRVNew ready neq drco eq) =
    case rcoEnds sig g rco drco of
        Is2 _ u -> case shiftTConSpine c u eq of
            Refl -> CRVNew (readyShift c es ready) neq (rcoWk sig c g rco ins drco) Refl
castRValWk sig c g (ECon _ _ _ _ _ _ es) rco ins (CRVCast ready drco eq) =
    case rcoEnds sig g rco drco of
        Is2 _ u -> case shiftTConSpineCast c u eq of
            Refl -> CRVCast (readyShift c es ready) (rcoWk sig c g rco ins drco) Refl

-- | Weakening preserves package witness observations.
witnessWk ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (p :: Expr) (schema :: Ty) ->
    Insert c en g g' ->
    PackedWitness sig g p schema w ->
    PackedWitness sig g' (shiftE c p) (shiftTy c schema) (shiftTy c w)
witnessWk sig c g (EPack _ _ e) _ ins (BareWitness v) = BareWitness (valueWk sig c g e ins v)
witnessWk sig c g (ECastR pkg@(EPack (TExists _ k1 _) w e) co) (TExists _ k _) ins (CastWitness v tags) =
    case shiftPackWitness c k w (RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k TMatchability) pkg co) of
        Refl -> CastWitness (valueWk sig c g e ins v) (shiftSameKindTag c k1 k tags)

-- | Weakening preserves strict-field steps.
fieldWk ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (xs :: List Expr) ->
    Insert c en g g' ->
    FieldStep ELit (PrimFieldReduction sig g) ord xs ys ->
    FieldStep ELit (PrimFieldReduction sig g') ord (shiftEs c xs) (shiftEs c ys)
fieldWk sig c g (e : _) ins (FieldHere (FieldReduces st)) = FieldHere (FieldReduces (stepWk sig c g e ins st))
fieldWk sig c g (ECastR (ELit _) rco : _) ins (FieldHere (FieldDropsCast d)) = FieldHere (FieldDropsCast (rcoWk sig c g rco ins d))
fieldWk sig c g (ELit _ : xs) ins (FieldPastPrim st) = FieldPastPrim (fieldWk sig c g xs ins st)
fieldWk sig c g (_ : xs) ins (FieldPastLazy t st) = FieldPastLazy t (fieldWk sig c g xs ins st)
fieldWk sig c g xs ins (FieldPastErased t st) = FieldPastErased t (fieldWk sig c g xs ins st)

-- | Weakening preserves contextual steps.
stepWk ::
    forall en g' e'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (e :: Expr) ->
    Insert c en g g' ->
    Step sig g e e' ->
    Step sig g' (shiftE c e) (shiftE c e')
stepWk sig c g e ins st = case st of
    SConField s -> case e of ECon _ _ _ _ _ _ es -> SConField (fieldWk sig c g es ins s)
    SBeta -> case e of
        EApp (ELam _ _ _ b) a -> case shiftInstE Zero c LEZero (termRepl a) b of
            Refl -> case shiftCohRepl c (CoRefl unitBody) a of
                Refl -> SBeta
    SBetaR -> case e of
        EApp (ELamR _ _ _ _ b) a -> case shiftInstE Zero c LEZero (termRepl a) b of
            Refl -> case shiftCohRepl c (CoRefl unitBody) a of
                Refl -> SBetaR
    STBeta -> case e of
        ETApp (ETLam _ _ b) t -> case shiftInstE Zero c LEZero (typeRepl t) b of
            Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t) of
                Refl -> case shiftUnreflect c t of
                    Refl -> STBeta
    SCoBeta -> case e of
        ECoApp (ECoLam _ _ b) co -> case shiftInstE Zero c LEZero (coerRepl co) b of
            Refl -> SCoBeta
    SCoBetaR -> case e of
        ECoAppR (ECoLamR _ _ b) co -> case shiftInstE Zero c LEZero (repRepl co) b of
            Refl -> SCoBetaR
    SAppL st' -> case e of EApp f _ -> SAppL (stepWk sig c g f ins st')
    STAppL st' -> case e of ETApp e0 _ -> STAppL (stepWk sig c g e0 ins st')
    SCoAppL st' -> case e of ECoApp f _ -> SCoAppL (stepWk sig c g f ins st')
    SCoAppLR st' -> case e of ECoAppR f _ -> SCoAppLR (stepWk sig c g f ins st')
    SObservedScrut s -> case e of EObservedCase _ _ q _ _ -> SObservedScrut (stepWk sig c g q ins s)
    SObservedFieldScrut s -> case e of EObservedField _ q _ -> SObservedFieldScrut (stepWk sig c g q ins s)
    SObservedPack v -> case e of
        EObservedCase schema orig cur@(EPack _ w field) _ arms -> case shiftObservedArms c w (EObservedField schema orig cur) arms of
            Refl -> SObservedPack (valueWk sig c g field ins v)
    SObservedFieldPack v -> case e of EObservedField _ (EPack _ _ field) _ -> SObservedFieldPack (valueWk sig c g field ins v)
    SObservedCast v tags -> case e of
        EObservedCase schema@(TExists _ k2 b2) orig cur@(ECastR pkg@(EPack (TExists _ k1 b1) w field) co) _ arms ->
            let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
                w2 = adjustPackWitness k2 w marker
             in case shiftWitnessInst c w b1 of
                    Refl -> case shiftPackInst c k2 w marker b2 of
                        Refl -> case shiftPackWitness c k2 w marker of
                            Refl -> case shiftObservedArms c w2 (EObservedField schema orig cur) arms of
                                Refl -> SObservedCast (valueWk sig c g field ins v) (shiftSameKindTag c k1 k2 tags)
    SObservedFieldCast v tags -> case e of
        EObservedField (TExists _ k2 b2) (ECastR pkg@(EPack (TExists _ k1 b1) w field) co) _ ->
            let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
             in case shiftWitnessInst c w b1 of
                    Refl -> case shiftPackInst c k2 w marker b2 of
                        Refl -> SObservedFieldCast (valueWk sig c g field ins v) (shiftSameKindTag c k1 k2 tags)
    SNestedScrut sp -> case e of EUnpackNested _ p _ _ -> SNestedScrut (stepWk sig c g p ins sp)
    SNestedPack v -> case e of
        EUnpackNested (TExists _ _ inner) (EPack _ w field) _ arms -> case shiftWitnessInst c w inner of
            Refl -> case shiftNestedArms c w arms of
                Refl -> SNestedPack (valueWk sig c g field ins v)
    SNestedCast v tags -> case e of
        EUnpackNested (TExists _ k2 b2) (ECastR pkg@(EPack (TExists _ k1 b1) w field) co) _ arms ->
            let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
             in case shiftWitnessInst c w b1 of
                    Refl -> case shiftPackInst c k2 w marker b2 of
                        Refl -> case shiftNestedPackArms c k2 w marker arms of
                            Refl -> SNestedCast (valueWk sig c g field ins v) (shiftSameKindTag c k1 k2 tags)
    SOpenCaseScrut sp -> case e of EUnpackCase _ p _ _ -> SOpenCaseScrut (stepWk sig c g p ins sp)
    SOpenCasePack v -> case e of
        EUnpackCase _ (EPack _ w field) _ arms -> case shiftWitnessArms c w arms of
            Refl -> SOpenCasePack (valueWk sig c g field ins v)
    SOpenCaseCast v tags -> case e of
        EUnpackCase (TExists _ k2 b2) (ECastR pkg@(EPack (TExists _ k1 b1) w field) co) _ arms ->
            let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
             in case shiftWitnessInst c w b1 of
                    Refl -> case shiftPackInst c k2 w marker b2 of
                        Refl -> case shiftPackArms c k2 w marker arms of
                            Refl -> SOpenCaseCast (valueWk sig c g field ins v) (shiftSameKindTag c k1 k2 tags)
    SUnpack trk -> case e of
        EUnpack _ t@(TExists _ _ _) original _ b ->
            let w = THidden original; p = EPrivateField t original original
             in case shiftInstE Zero c LEZero (termRepl p) (substE (Succ Zero) (shiftRepl Zero (typeRepl w)) b) of
                    Refl -> case shiftCohRepl c (CoRefl unitBody) p of
                        Refl -> case shiftInstE (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (typeRepl w)) b of
                            Refl -> case shiftShiftRepl (LEZero :: LE Zero c) (typeRepl w) of
                                Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect w) of
                                    Refl -> case shiftUnreflect c w of
                                        Refl -> SUnpack (shiftKindTRK @c trk)
    SSuspendScrut sp -> case e of EPrivateField _ _ cur -> SSuspendScrut (stepWk sig c g cur ins sp)
    SSuspendPack trk v -> case e of
        EPrivateField (TExists _ _ b) orig (EPack _ w field) -> case shiftWitnessInst c w b of
            Refl -> case shiftWitnessInst c (THidden orig) b of
                Refl -> SSuspendPack (shiftKindTRK @c trk) (valueWk sig c g field ins v)
    SSuspendCast trk v tags -> case e of
        EPrivateField (TExists _ k b) orig (ECastR pkg@(EPack (TExists _ k1 b1) w field) co) ->
            let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k TMatchability) pkg co
             in case shiftWitnessInst c w b1 of
                    Refl -> case shiftPackInst c k w marker b of
                        Refl -> case shiftWitnessInst c (THidden orig) b of
                            Refl -> SSuspendCast (shiftKindTRK @c trk) (valueWk sig c g field ins v) (shiftSameKindTag c k1 k tags)
    SUnpackPack -> case e of
        EUnpackPack _ _ w p b -> case shiftInstE Zero c LEZero (termRepl p) (substE (Succ Zero) (shiftRepl Zero (typeRepl w)) b) of
            Refl -> case shiftCohRepl c (CoRefl unitBody) p of
                Refl -> case shiftInstE (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (typeRepl w)) b of
                    Refl -> case shiftShiftRepl (LEZero :: LE Zero c) (typeRepl w) of
                        Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect w) of
                            Refl -> case shiftUnreflect c w of
                                Refl -> SUnpackPack
    SPackCong st' -> case e of EPack _ _ payload -> SPackCong (stepWk sig c g payload ins st')
    SSubMultRefl -> SSubMultRefl
    SSubMultTrans -> SSubMultTrans
    SSubMultCong eq st' -> case e of
        ESubMult e0 sc -> case isAtomSubMultShift c sc of
            Refl -> SSubMultCong eq (stepWk sig c g e0 ins st')
    SSubMultAppOne vp -> case e of
        EApp (ESubMult v _) _ -> SSubMultAppOne (valueWk sig c g v ins vp)
    SSubMultAppArr vp -> case e of
        EApp (ESubMult v _) _ -> SSubMultAppArr (valueWk sig c g v ins vp)
    SSubMultTApp vp -> case e of
        ETApp (ESubMult v (SMCoAll _ _ _ sc)) t -> case shiftInstSubMultCo Zero c LEZero (typeRepl t) sc of
            Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t) of
                Refl -> case shiftUnreflect c t of
                    Refl -> SSubMultTApp (valueWk sig c g v ins vp)
    SSubMultAppPi vp -> case e of
        EApp (ESubMult v (SMCoPi _ _ _ _ sc)) a -> case shiftInstSubMultCo Zero c LEZero (termRepl a) sc of
            Refl -> case shiftCohRepl c (CoRefl unitBody) a of
                Refl -> SSubMultAppPi (valueWk sig c g v ins vp)
    SCastMatch -> SCastMatch
    SCastMultOne -> SCastMultOne
    SCastMultMany -> SCastMultMany
    SCastMultMul -> SCastMultMul
    SCastSize0 -> SCastSize0
    SCastSizeUp -> SCastSizeUp
    SCastSizeMax -> SCastSizeMax
    SCastSizeFin -> SCastSizeFin
    SCastSizeInfty -> SCastSizeInfty
    SCastLit -> SCastLit
    SCastPack vp -> case e of ECast (EPack _ _ payload) _ -> SCastPack (valueWk sig c g payload ins vp)
    SCastSubMult eq vp -> case e of
        ECast (ESubMult v sc) _ -> case isAtomSubMultShift c sc of
            Refl -> SCastSubMult eq (valueWk sig c g v ins vp)
    SCastDelay -> SCastDelay
    SCastCoerceSize eq vp -> case e of
        ECast (ECoerceSize v sc) _ -> case isAtomSizeSubShift c sc of
            Refl -> SCastCoerceSize eq (valueWk sig c g v ins vp)
    SCastCloseCo icv vp -> case e of
        ECast (ECloseCo _ body) _ -> SCastCloseCo (shiftIsCloseCoVal c icv) (valueWk sig (Succ c) (EType (kVal TSize) : g) body (InsS ins) vp)
    SCastCong eq st' -> case e of
        ECast e0 _ -> case isCastShift c e0 of
            Refl -> SCastCong eq (stepWk sig c g e0 ins st')
    SCastLam lv -> SCastLam (lamShift c lv)
    SCastCon ready dco eq -> case e of
        ECast (ECon _ _ _ _ _ _ es) co -> case coEnds sig g co dco of
            Is2 _ u -> case shiftTConSpineCast c u eq of
                Refl -> SCastCon (readyShift c es ready) (coWk sig c g co ins dco) Refl
    SCastTrans -> SCastTrans
    SCastNomR -> SCastNomR
    SPush ld lc ready dco eq -> case e of
        ECast (ECon _ _ _ _ xs kos es) co -> case algKinds sig ld of
            Is ks -> case algConsVal sig ld of
                Is cs -> case lookupVal cs lc of
                    Is (MkCon slots) -> case coEnds sig g co dco of
                        Is2 _ u -> case shiftTConSpine c u eq of
                            Refl -> case shiftParamsU c [] (conPushTy ks slots) of
                                Refl ->
                                    let seed = CoRefl (substParams [] (conPushTy ks slots))
                                        c0 = kpushParams ks co seed Zero
                                     in case shiftKPushParams c ks co seed Zero of
                                            Refl -> case shiftKPushXs c slots c0 xs kos es of
                                                Refl -> case shiftKPushKos c slots c0 xs kos es of
                                                    Refl -> case shiftKPushEs c slots c0 xs kos es of
                                                        Refl -> SPush ld lc (readyShift c es ready) (coWk sig c g co ins dco) Refl
    SCastRCong eq st' -> case e of
        ECastR e0 _ -> case isCastShift c e0 of
            Refl -> SCastRCong eq (stepWk sig c g e0 ins st')
    SCastRNom -> SCastRNom
    SCastRTrans -> SCastRTrans
    SPushRCon ready drco eq -> case e of
        ECastR (ECon _ j _ ord xs kos es) rco -> case rcoEnds sig g rco drco of
            Is2 _ u -> case shiftTConSpine c u eq of
                Refl -> case shiftPushXsOrdR c ord j rco xs Zero xs kos es of
                    Refl -> case shiftPushEsOrdR c ord j rco xs Zero kos es kos es of
                        Refl -> case shiftPushKosOrdR c ord j rco xs Zero kos es kos es of
                            Refl -> SPushRCon (readyShift c es ready) (rcoWk sig c g rco ins drco) Refl
    SPushRApp -> SPushRApp
    SPushRAppR -> SPushRAppR
    SPushRAppSM fsm vp -> case e of
        EApp (ECastR (ESubMult v _) _) _ -> SPushRAppSM (funSubMultShift c fsm) (valueWk sig c g v ins vp)
    SPushRAppCS vp -> case e of
        EApp (ECastR (ECoerceSize v _) _) _ -> SPushRAppCS (valueWk sig c g v ins vp)
    SPushRAppCloseCo vp -> case e of
        EApp (ECastR (ECloseCo _ body) _) _ -> SPushRAppCloseCo (valueWk sig (Succ c) (EType (kVal TSize) : g) body (InsS ins) vp)
    SPushRTAppK drco -> case e of
        ETApp (ECastR _ rco) t -> case shiftUnreflect c t of
            Refl -> SPushRTAppK (rcoWk sig c g rco ins drco)
    SPushRTAppArr shk drco -> case e of ETApp (ECastR _ rco) _ -> SPushRTAppArr (shiftSameHigherKind @c shk) (rcoWk sig c g rco ins drco)
    SPushRTAppKSM vp drco -> case e of
        ETApp (ECastR (ESubMult v _) rco) t -> case shiftUnreflect c t of
            Refl -> SPushRTAppKSM (valueWk sig c g v ins vp) (rcoWk sig c g rco ins drco)
    SPushRTAppArrSM vp shk drco -> case e of
        ETApp (ECastR (ESubMult v _) rco) _ -> SPushRTAppArrSM (valueWk sig c g v ins vp) (shiftSameHigherKind @c shk) (rcoWk sig c g rco ins drco)
    SPushRCoApp -> SPushRCoApp
    SPushRCoAppR -> SPushRCoAppR
    SCaseMatchScrut st' -> case e of ECaseMatch scrut _ _ _ -> SCaseMatchScrut (stepWk sig c g scrut ins st')
    SCaseMatchM -> SCaseMatchM
    SCaseMatchU -> SCaseMatchU
    SCaseMatchCastM -> SCaseMatchCastM
    SCaseMatchCastU -> SCaseMatchCastU
    SCastSolo -> SCastSolo
    SCastUTuple -> SCastUTuple
    SCastUSum -> SCastUSum
    SCaseSolo -> SCaseSolo
    SCaseSoloScrut s -> case e of
        ECaseSolo producer _ -> SCaseSoloScrut (stepWk sig c g producer ins s)
    SCaseSoloCast d -> case e of
        ECaseSolo (ECastR (ESolo _) r) _ -> SCaseSoloCast (rcoWk sig c g r ins d)
    SIntAddLeft (FieldReduces s) -> case e of
        EIntAdd _ a _ -> SIntAddLeft (FieldReduces (stepWk sig c g a ins s))
    SIntAddLeft (FieldDropsCast d) -> case e of
        EIntAdd _ (ECastR (ELit _) r) _ -> SIntAddLeft (FieldDropsCast (rcoWk sig c g r ins d))
    SIntAddRight (FieldReduces s) -> case e of
        EIntAdd _ _ b -> SIntAddRight (FieldReduces (stepWk sig c g b ins s))
    SIntAddRight (FieldDropsCast d) -> case e of
        EIntAdd _ _ (ECastR (ELit _) r) -> SIntAddRight (FieldDropsCast (rcoWk sig c g r ins d))
    SIntAddValues -> case e of EIntAdd _ (ELit (LInt _)) (ELit (LInt _)) -> SIntAddValues
    SPrimOp1Arg (FieldReduces s) -> case e of
        EPrimOp1 _ _ a -> SPrimOp1Arg (FieldReduces (stepWk sig c g a ins s))
    SPrimOp1Arg (FieldDropsCast d) -> case e of
        EPrimOp1 _ _ (ECastR (ELit _) r) -> SPrimOp1Arg (FieldDropsCast (rcoWk sig c g r ins d))
    SPrimOp1Val eq -> SPrimOp1Val eq
    SPrimOp2Left (FieldReduces s) -> case e of
        EPrimOp2 _ _ a _ -> SPrimOp2Left (FieldReduces (stepWk sig c g a ins s))
    SPrimOp2Left (FieldDropsCast d) -> case e of
        EPrimOp2 _ _ (ECastR (ELit _) r) _ -> SPrimOp2Left (FieldDropsCast (rcoWk sig c g r ins d))
    SPrimOp2Right (FieldReduces s) -> case e of
        EPrimOp2 _ _ _ b -> SPrimOp2Right (FieldReduces (stepWk sig c g b ins s))
    SPrimOp2Right (FieldDropsCast d) -> case e of
        EPrimOp2 _ _ _ (ECastR (ELit _) r) -> SPrimOp2Right (FieldDropsCast (rcoWk sig c g r ins d))
    SPrimOp2Val eq -> SPrimOp2Val eq
    SCaseUTupleScrut s -> case e of
        ECaseUTuple scrut _ _ -> SCaseUTupleScrut (stepWk sig c g scrut ins s)
    SCaseUTuple -> case e of
        ECaseUTuple (EUTuple _ _ es) _ arm -> case shiftApplyArgs c arm es of
            Refl -> SCaseUTuple
    SCaseUTupleCast d sl -> case e of
        ECaseUTuple (ECastR (EUTuple _ _ es) rco) _ arm -> case shiftApplyArgs c arm (castUTupleElems Zero rco es) of
            Refl -> case shiftCastUTupleElems c Zero rco es of
                Refl -> SCaseUTupleCast (rcoWk sig c g rco ins d) (sameLenTysShift c sl)
    SCaseUSumScrut s -> case e of
        ECaseUSum scrut _ _ -> SCaseUSumScrut (stepWk sig c g scrut ins s)
    SCaseUSum l -> SCaseUSum (lookupShiftE c l)
    SCaseUSumCast d l -> case e of
        ECaseUSum (ECastR (EUSum _ _ _ _) rco) _ _ -> SCaseUSumCast (rcoWk sig c g rco ins d) (lookupShiftE c l)
    SCaseLitScrut st' -> case e of ECaseLit a _ _ _ _ -> SCaseLitScrut (stepWk sig c g a ins st')
    SLitCase -> case e of
        ECaseLit (ELit l) _ keys arms def -> case shiftInstE Zero c LEZero (termRepl (ELit l)) (branchAt (findLit l keys) arms def) of
            Refl -> case shiftBranchAt (Succ c) (findLit l keys) arms def of
                Refl -> SLitCase
    SLitCaseCast drco -> case e of
        ECaseLit (ECastR (ELit l) rco) _ keys arms def -> case shiftInstE Zero c LEZero (termRepl (ELit l)) (branchAt (findLit l keys) arms def) of
            Refl -> case shiftBranchAt (Succ c) (findLit l keys) arms def of
                Refl -> SLitCaseCast (rcoWk sig c g rco ins drco)
    SCaseScrut st' -> case e of ECase _ e0 _ _ -> SCaseScrut (stepWk sig c g e0 ins st')
    SCase ready l -> case e of
        ECase _ (ECon _ _ _ ord xs kos es) _ alts -> case lookupVal alts l of
            Is alt -> case shiftApplyOrd c ord alt xs kos es of
                Refl -> SCase (readyShift c es ready) (lookupShiftE c l)
    SCaseRScrut st' -> case e of ECaseR _ _ e0 _ _ _ -> SCaseRScrut (stepWk sig c g e0 ins st')
    SCaseR ready l -> case e of
        ECaseR _ _ (ECon _ _ _ ord xs kos es) _ _ alts -> case lookupVal alts l of
            Is alt -> case shiftApplyOrd c ord alt xs kos es of
                Refl -> SCaseR (readyShift c es ready) (lookupShiftE c l)
    SLet -> case e of
        ELet _ _ a b -> case shiftInstE Zero c LEZero (termRepl a) b of
            Refl -> case shiftCohRepl c (CoRefl unitBody) a of
                Refl -> SLet
    SFix -> case e of
        EFix t e0 -> case shiftInstE Zero c LEZero (termRepl (EFix t e0)) e0 of
            Refl -> SFix
    SSizeOrdBeta -> case e of
        ESizeOrdApp (ESizeOrdLam _ b) ev -> case shiftInstE Zero c LEZero (sizeOrdRepl ev) b of
            Refl -> SSizeOrdBeta
    SSizeSubBeta -> case e of
        ESizeSubApp (ESizeSubLam _ _ b) sc -> case shiftInstE Zero c LEZero (sizeSubRepl sc) b of
            Refl -> SSizeSubBeta
    SSizeOrdAppL st' -> case e of ESizeOrdApp f _ -> SSizeOrdAppL (stepWk sig c g f ins st')
    SSizeSubAppL st' -> case e of ESizeSubApp f _ -> SSizeSubAppL (stepWk sig c g f ins st')
    SForceCong st' -> case e of EForce _ _ d -> SForceCong (stepWk sig c g d ins st')
    SForceBeta -> SForceBeta
    SForceSubDelay vp -> case e of
        EForce j ev (ECoerceSize v (SubDelay _ _ _ _ _ _ pw)) ->
            case shiftInstSizeSubDelay c pw j ev of
                Refl -> SForceSubDelay (valueWk sig c g v ins vp)
    SCoerceSizeRefl -> SCoerceSizeRefl
    SCoerceSizeTrans -> SCoerceSizeTrans
    SCoerceSizeCast -> SCoerceSizeCast
    SCoerceSizeCong eq st' -> case e of
        ECoerceSize e0 sc -> case needsEvalSizeSubShift c sc of
            Refl -> SCoerceSizeCong eq (stepWk sig c g e0 ins st')
    SCoerceSizeConCov ready ld lc -> case e of
        ECoerceSize (ECon _ _ tsA _ xs kos es) (SubCov _ _ pre post i j ev) -> case lookupVal sig ld of
            Is (MkDecl _ cs) -> case lookupVal cs lc of
                Is (MkCon slots) ->
                    let tsB = appendTys pre (j : post)
                     in case lenTysShift c post of
                            Refl -> case shiftAppendTys c pre (i : post) of
                                Refl -> case shiftAppendTys c pre (j : post) of
                                    Refl -> case shiftRevTys c tsA of
                                        Refl -> case shiftRevTys c tsB of
                                            Refl -> case shiftTyArgs c (revTys tsA) of
                                                Refl -> case shiftTyArgs c (revTys tsB) of
                                                    Refl -> case shiftPushSizeSubKos c VarCov (lenTys post) (tyArgs (revTys tsA)) (tyArgs (revTys tsB)) ev slots xs kos es of
                                                        Refl -> case shiftPushSizeSubEs c sig VarCov (lenTys post) (tyArgs (revTys tsA)) (tyArgs (revTys tsB)) ev slots xs kos es of
                                                            Refl -> SCoerceSizeConCov (readyShift c es ready) ld lc
    SCoerceSizeConContra ready ld lc -> case e of
        ECoerceSize (ECon _ _ tsA _ xs kos es) (SubContra _ _ pre post i j ev) -> case lookupVal sig ld of
            Is (MkCoDecl _ cs) -> case lookupVal cs lc of
                Is (MkCon slots) ->
                    let tsB = appendTys pre (j : post)
                     in case lenTysShift c post of
                            Refl -> case shiftAppendTys c pre (i : post) of
                                Refl -> case shiftAppendTys c pre (j : post) of
                                    Refl -> case shiftRevTys c tsA of
                                        Refl -> case shiftRevTys c tsB of
                                            Refl -> case shiftTyArgs c (revTys tsA) of
                                                Refl -> case shiftTyArgs c (revTys tsB) of
                                                    Refl -> case shiftPushSizeSubKos c VarContra (lenTys post) (tyArgs (revTys tsA)) (tyArgs (revTys tsB)) ev slots xs kos es of
                                                        Refl -> case shiftPushSizeSubEs c sig VarContra (lenTys post) (tyArgs (revTys tsA)) (tyArgs (revTys tsB)) ev slots xs kos es of
                                                            Refl -> SCoerceSizeConContra (readyShift c es ready) ld lc
    SCoerceSizeAppFun vp -> case e of
        EApp (ECoerceSize v _) _ -> SCoerceSizeAppFun (valueWk sig c g v ins vp)
    SCloseCoCong st' -> case e of
        ECloseCo _ body -> SCloseCoCong (stepWk sig (Succ c) (EType (kVal TSize) : g) body (InsS ins) st')
    SCloseCoCon ready lp pma -> case e of
        ECloseCo (CCTCon _ pre post plans) (ECon _ _ _ ord xs kos es) -> case lookupVal plans lp of
            Is plan -> case shiftAppendTys c pre (TSizeInfty : post) of
                Refl -> case shiftPushCloseCoXs c plan ord xs of
                    Refl -> case shiftPushCloseCoKos c plan ord kos of
                        Refl -> case shiftPushCloseCoEs c plan ord es of
                            Refl -> case planMatchesArgsShift c (Succ c) plan ord xs kos es of
                                Refl -> SCloseCoCon (readyShift (Succ c) es ready) (lookupShiftCloseCoPlans c lp) pma
    SForceCloseCo vp -> case e of
        EForce j _ (ECloseCo _ body) -> case shiftInstE Zero c LEZero (typeRepl (TSizeUp j)) body of
            Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect (TSizeUp j)) of
                Refl -> case shiftUnreflect c (TSizeUp j) of
                    Refl -> SForceCloseCo (valueWk sig (Succ c) (EType (kVal TSize) : g) body (InsS ins) vp)
    SAppCloseCo vp -> case e of
        EApp (ECloseCo _ body) arg -> case shiftShiftE (LEZero :: LE Zero c) arg of
            Refl -> SAppCloseCo (valueWk sig (Succ c) (EType (kVal TSize) : g) body (InsS ins) vp)
    SPushRSizeOrdAppLt drco -> case e of
        ESizeOrdApp (ECastR _ rco) _ -> SPushRSizeOrdAppLt (rcoWk sig c g rco ins drco)
    SPushRSizeOrdAppLe drco -> case e of
        ESizeOrdApp (ECastR _ rco) _ -> SPushRSizeOrdAppLe (rcoWk sig c g rco ins drco)
    SPushRSizeSubApp drco -> case e of
        ESizeSubApp (ECastR _ rco) _ -> SPushRSizeSubApp (rcoWk sig c g rco ins drco)
    SPushRForce dv drco -> case e of
        EForce _ _ (ECastR v rco) -> SPushRForce (delayValWk sig c g v ins dv) (rcoWk sig c g rco ins drco)

-- | Weakening preserves multi-step traces.
traceWk ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (p :: Expr) ->
    Insert c en g g' ->
    StepsTo sig g p q ->
    StepsTo sig g' (shiftE c p) (shiftE c q)
traceWk _ _ _ _ _ StarRefl = StarRefl
traceWk sig c g p ins (StarStep s rest) = case stepTarget sig g p s of
    Is q -> StarStep (stepWk sig c g p ins s) (traceWk sig c g q ins rest)

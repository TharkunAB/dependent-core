{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The step relation of the second kernel is stable under shift and under
coherent substitution (Note [Coherent replacements] in
"DHCore.Dep.Syntax"). The coercion of a retained match contains 'CoStep',
and the alternative that gets it moves it under binders, so the typing
lemmas need this stability.
-}
module DHCore.Dep.StepLemmas (
    shiftReflect (..),
    shiftReflectCon (..),
    substReflect (..),
    substReflectCon (..),
    allTagTmLenShift (..),
    allTagTmLenSubst (..),
    shiftCohRepl (..),
    shiftCohEvidence (..),
    substCohRepl (..),
    shiftUnreflect (..),
    shiftUnreflects (..),
    substUnreflect (..),
    substUnreflects (..),
    shiftCanonTm (..),
    shiftCall (..),
    shiftCallE (..),
    substCall (..),
    substCallE (..),
    substCanonTm (..),
    shiftApplyArgs (..),
    substApplyArgs (..),
    shiftApplyTyArgs (..),
    substApplyTyArgs (..),
    shiftTConSpineAcc (..),
    substTConSpineAcc (..),
    shiftTConSpine (..),
    substTConSpine (..),
    shiftTConSpineCast (..),
    substTConSpineCast (..),
    shiftApplyOrd (..),
    substApplyOrd (..),
    shiftKPushParams (..),
    substKPushParams (..),
    shiftKPushXs (..),
    substKPushXs (..),
    shiftKPushKos (..),
    substKPushKos (..),
    shiftKPushEs (..),
    substKPushEs (..),
    shiftPushXsOrdR (..),
    substPushXsOrdR (..),
    shiftPushEsOrdR (..),
    substPushEsOrdR (..),
    shiftPushKosOrdR (..),
    substPushKosOrdR (..),
    applyOrdSlotOrder (..),
    applySlotsFields (..),
    pushXsOrdRSlotOrder (..),
    pushKosOrdRSlotOrder (..),
    pushEsOrdRSlotOrder (..),
    shiftRevAppendTys (..),
    shiftRevTys (..),
    substRevAppendTys (..),
    substRevTys (..),
    shiftRevAppendRArgs (..),
    shiftRevRArgs (..),
    substRevAppendRArgs (..),
    substRevRArgs (..),
    shiftRevAppendEs (..),
    shiftRevEs (..),
    substRevAppendEs (..),
    substRevEs (..),
    shiftInstSlotAt (..),
    substInstSlotAt (..),
    shiftAllDRight (..),
    substAllDRight (..),
    shiftKFunRight (..),
    substKFunRight (..),
    shiftKCoFunRight (..),
    substKCoFunRight (..),
    shiftPiDRight (..),
    shiftPiDRightR (..),
    shiftCoArrRight (..),
    substPiDRight (..),
    substPiDRightR (..),
    substCoArrRight (..),
    shiftLamBody (..),
    substLamBody (..),
    shiftTLamBody (..),
    substTLamBody (..),
    shiftCoLamBody (..),
    substCoLamBody (..),
    shiftFixBody (..),
    substFixBody (..),
    lookupShiftE (..),
    lookupSubstE (..),
    lookupShiftTy (..),
    lookupSubstTy (..),
    shiftUTupleAltTy (..),
    substUTupleAltTy (..),
    shiftCastUTupleElems (..),
    substCastUTupleElems (..),
    shiftParamsKindU (..),
    shiftParamsU (..),
    shiftParamsListU (..),
    substParamsKindU (..),
    substParamsU (..),
    substParamsListU (..),
    lamShift (..),
    lamSubst (..),
    funSubMultShift (..),
    funSubMultSubst (..),
    shiftSlotMultsOk (..),
    substSlotMultsOk (..),
    shiftFieldMultsOk (..),
    substFieldMultsOk (..),
    readyShift (..),
    readySubst (..),
    shiftBranchAt (..),
    substBranchAt (..),
    shiftPackWitness (..),
    substPackWitness (..),
    shiftWitnessInst (..),
    substWitnessInst (..),
    shiftPackInst (..),
    substPackInst (..),
    shiftWitnessArms (..),
    substWitnessArms (..),
    shiftPackArms (..),
    substPackArms (..),
    shiftNestedArms (..),
    substNestedArms (..),
    shiftNestedPackArms (..),
    substNestedPackArms (..),
    shiftObservedArms (..),
    substObservedArms (..),
    shiftInstSizeSubDelay (..),
    substInstSizeSubDelay (..),
    lenTysShift (..),
    lenTysSubst (..),
    shiftDummyArgs (..),
    substDummyArgs (..),
    shiftLiftSizeMonoEv (..),
    substLiftSizeMonoEv (..),
    shiftPushSizeSubOrd (..),
    substPushSizeSubOrd (..),
    shiftPushSizeSubTy (..),
    substPushSizeSubTy (..),
    shiftPushSizeSubKos (..),
    substPushSizeSubKos (..),
    shiftPushSizeSubEs (..),
    substPushSizeSubEs (..),
    shiftPushCloseCoXs (..),
    substPushCloseCoXs (..),
    shiftPushCloseCoKos (..),
    substPushCloseCoKos (..),
    shiftPushCloseCoEs (..),
    substPushCloseCoEs (..),
    lookupShiftCloseCoPlans (..),
    lookupSubstCloseCoPlans (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Ends
import DHCore.Dep.Fresh (freshFlagTy (..))
import DHCore.Dep.Lemmas
import DHCore.Dep.Params (
    shiftParamsDK (..),
    shiftParamsDTy (..),
    shiftParamsDTys (..),
    shiftParamsKindU (..),
    shiftParamsListU (..),
    shiftParamsU (..),
    shiftShiftArgs (..),
    shiftSubstArgs (..),
    shiftTyArgs (..),
    shiftUR (..),
    shiftUnreflect (..),
    shiftUnreflects (..),
    substParamsDUK (..),
    substParamsDUTy (..),
    substParamsDUTys (..),
    substParamsKindU (..),
    substParamsListU (..),
    substParamsU (..),
    substTyArgs (..),
    substUnreflect (..),
    substUnreflects (..),
 )
import DHCore.Dep.PrimCase (branchAt (..))
import DHCore.Dep.Reflect (allTagTmLenShift (..), shiftCohEvidence (..), shiftCohRepl (..), shiftReflect (..), shiftReflectCon (..))
import DHCore.Dep.Sig
import DHCore.Dep.Step (FunSubMult (..), LamValue (..))
import DHCore.Dep.StrictFields
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (FieldMultsOk (..), SlotMultsOk (..), SlotsOk, SlotsOkM (..))
import DHCore.Type (thick)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- | A coherent substitution moves into the type form of an expression.
See Note [Coherent replacements] in "DHCore.Dep.Syntax".
-}
substReflect ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (e :: Expr) ->
    substTy c (cohEvidence k0 e0) (reflect e) :~: reflect (substE c (cohEvidence k0 e0) e)
substReflect _ _ _ (EMatch _) = Refl
substReflect _ _ _ EMultOne = Refl
substReflect _ _ _ EMultMany = Refl
substReflect c k0 e0 (EMultMul p q) = case substReflect c k0 e0 p of
    Refl -> case substReflect c k0 e0 q of
        Refl -> Refl
substReflect _ _ _ ESize0 = Refl
substReflect c k0 e0 (ESizeUp i) = case substReflect c k0 e0 i of
    Refl -> Refl
substReflect c k0 e0 (ESizeMax i j) = case substReflect c k0 e0 i of
    Refl -> case substReflect c k0 e0 j of
        Refl -> Refl
substReflect c k0 e0 (ESizeFin i) = case substReflect c k0 e0 i of
    Refl -> Refl
substReflect _ _ _ ESizeInfty = Refl
substReflect c k0 e0 (EVar x) = reflectVar k0 e0 (thick c x)
substReflect c k0 e0 (ECon d i ts ord xs kos es) = substReflectCon @d @i c k0 e0 ts ord xs kos es
substReflect _ _ _ (ELam _ _ _ _) = Refl
substReflect _ _ _ (ELit _) = Refl
substReflect _ _ _ (ESolo _) = Refl
substReflect _ _ _ (ECaseSolo _ _) = Refl
substReflect _ _ _ (ELamR _ _ _ _ _) = Refl
substReflect _ _ _ (EApp _ _) = Refl
substReflect _ _ _ (ETLam _ _ _) = Refl
substReflect _ _ _ (ETApp _ _) = Refl
substReflect _ _ _ (ECoLam _ _ _) = Refl
substReflect _ _ _ (ECoLamR _ _ _) = Refl
substReflect _ _ _ (ECoApp _ _) = Refl
substReflect _ _ _ (ECoAppR _ _) = Refl
substReflect _ _ _ (EPack _ _ _) = Refl
substReflect _ _ _ (EUnpack _ _ _ _ _) = Refl
substReflect _ _ _ (EPrivateField _ _ _) = Refl
substReflect _ _ _ (EObservedCase _ _ _ _ _) = Refl
substReflect _ _ _ (EObservedField _ _ _) = Refl
substReflect _ _ _ (EUnpackNested _ _ _ _) = Refl
substReflect _ _ _ (EUnpackCase _ _ _ _) = Refl
substReflect _ _ _ (EUnpackPack _ _ _ _ _) = Refl
substReflect _ _ _ (ECast _ _) = Refl
substReflect _ _ _ (ECastR _ _) = Refl
substReflect _ _ _ (ESubMult _ _) = Refl
substReflect _ _ _ (ESizeOrdLam _ _) = Refl
substReflect _ _ _ (ESizeSubLam _ _ _) = Refl
substReflect _ _ _ (ESizeOrdApp _ _) = Refl
substReflect _ _ _ (ESizeSubApp _ _) = Refl
substReflect _ _ _ (EDelay _ _ _ _) = Refl
substReflect _ _ _ (EForce _ _ _) = Refl
substReflect _ _ _ (ECoerceSize _ _) = Refl
substReflect _ _ _ (ECloseCo _ _) = Refl
substReflect _ _ _ (ECaseMatch _ _ _ _) = Refl
substReflect _ _ _ (EIntAdd _ _ _) = Refl
substReflect _ _ _ (EPrimOp1 _ _ _) = Refl
substReflect _ _ _ (EPrimOp2 _ _ _ _) = Refl
substReflect _ _ _ (EUTuple _ _ _) = Refl
substReflect _ _ _ (ECaseUTuple _ _ _) = Refl
substReflect _ _ _ (EUSum _ _ _ _) = Refl
substReflect _ _ _ (ECaseUSum _ _ _) = Refl
substReflect _ _ _ (ECaseLit _ _ _ _ _) = Refl
substReflect _ _ _ (ECase _ _ _ _) = Refl
substReflect _ _ _ (ECaseR _ _ _ _ _ _) = Refl
substReflect _ _ _ (ELet _ _ _ _) = Refl
substReflect _ _ _ (EFix _ _) = Refl
substReflect _ _ _ (ETy _) = Refl
substReflect _ _ _ (EAbsurd _ _) = Refl

-- | The variable case of 'substReflect'.
reflectVar ::
    foreach (k0 :: RArg) (e0 :: Expr) (m :: Maybe Nat) ->
    substVar (cohEvidence k0 e0) m :~: reflect (substEVar (cohEvidence k0 e0) m)
reflectVar _ _ Nothing = Refl
reflectVar _ _ (Just _) = Refl

-- | A substitution keeps the tag check for vanilla constructors.
allTagTmLenSubst ::
    foreach (c :: Nat) (s :: Repl) (ord :: List SlotTag) (es :: List Expr) ->
    allTagTmLen ord (substEs c s es) :~: allTagTmLen ord es
allTagTmLenSubst _ _ [] [] = Refl
allTagTmLenSubst _ _ [] (_ : _) = Refl
allTagTmLenSubst _ _ (TagTy : _) _ = Refl
allTagTmLenSubst _ _ (TagTyK : _) _ = Refl
allTagTmLenSubst _ _ (TagTyArr : _) _ = Refl
allTagTmLenSubst _ _ (TagCo : _) _ = Refl
allTagTmLenSubst _ _ (TagPrim : _) _ = Refl
allTagTmLenSubst _ _ (TagTm : _) [] = Refl
allTagTmLenSubst c s (TagTm : ord) (_ : es) = allTagTmLenSubst c s ord es

-- | 'substReflect' on a list of expressions.
substReflects ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (es :: List Expr) ->
    substTys c (cohEvidence k0 e0) (reflects es) :~: reflects (substEs c (cohEvidence k0 e0) es)
substReflects _ _ _ [] = Refl
substReflects c k0 e0 (e : es) = case substReflect c k0 e0 e of
    Refl -> case substReflects c k0 e0 es of
        Refl -> Refl

-- | 'substReflect' on the dispatch of 'reflectCon'.
substReflectConFlag ::
    forall d i.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (b :: Bool) (ts :: List Ty) (ord :: List SlotTag) (es :: List Expr) ->
    substTy c (cohEvidence k0 e0) (reflectConFlag b d i ts ord es)
        :~: reflectConFlag b d i (substTys c (cohEvidence k0 e0) ts) ord (substEs c (cohEvidence k0 e0) es)
substReflectConFlag c k0 e0 True _ _ es = case substReflects c k0 e0 es of
    Refl -> Refl
substReflectConFlag _ _ _ False _ _ _ = Refl

-- | 'substReflect' for a constructor.
substReflectCon ::
    forall d i.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    substTy c (cohEvidence k0 e0) (reflectCon d i ts ord xs kos es)
        :~: reflectCon
                d
                i
                (substTys c (cohEvidence k0 e0) ts)
                ord
                (substTys c (cohEvidence k0 e0) xs)
                (substRArgs c (cohEvidence k0 e0) kos)
                (substEs c (cohEvidence k0 e0) es)
substReflectCon c k0 e0 ts ord [] [] es = case allTagTmLenSubst c (cohEvidence k0 e0) ord es of
    Refl -> substReflectConFlag @d @i c k0 e0 (allTagTmLen ord es) ts ord es
substReflectCon _ _ _ _ _ (_ : _) _ _ = Refl
substReflectCon _ _ _ _ _ [] (_ : _) _ = Refl

-- | A coherent substitution keeps coherent replacements coherent.
substCohRepl ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (k :: Co) (e :: Expr) ->
    substRepl c (cohEvidence k0 e0) (cohRepl k e)
        :~: cohRepl (substCo c (cohEvidence k0 e0) k) (substE c (cohEvidence k0 e0) e)
substCohRepl c k0 e0 _ e = case substReflect c k0 e0 e of
    Refl -> Refl

-- | A shift keeps the canonical form of a 'TTm'.
shiftCanonTm :: foreach (c :: Nat) (e :: Expr) -> reflect e :~: TTm e -> reflect (shiftE c e) :~: TTm (shiftE c e)
shiftCanonTm c e eq = case shiftReflect c e of
    Refl -> case eq of
        Refl -> Refl

-- | A coherent substitution keeps the canonical form of a 'TTm'.
substCanonTm ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (e :: Expr) ->
    reflect e :~: TTm e ->
    reflect (substE c (cohEvidence k0 e0) e) :~: TTm (substE c (cohEvidence k0 e0) e)
substCanonTm c k0 e0 e eq = case substReflect c k0 e0 e of
    Refl -> case eq of
        Refl -> Refl

-- | A shift moves into an application to many arguments.
shiftApplyArgs ::
    foreach (c :: Nat) (f :: Expr) (es :: List Expr) ->
    shiftE c (applyArgs f es) :~: applyArgs (shiftE c f) (shiftEs c es)
shiftApplyArgs _ _ [] = Refl
shiftApplyArgs c f (e : es) = case shiftApplyArgs c (EApp f e) es of
    Refl -> Refl

-- | A substitution moves into an application to many arguments.
substApplyArgs ::
    foreach (c :: Nat) (s :: Repl) (f :: Expr) (es :: List Expr) ->
    substE c s (applyArgs f es) :~: applyArgs (substE c s f) (substEs c s es)
substApplyArgs _ _ _ [] = Refl
substApplyArgs c s f (e : es) = case substApplyArgs c s (EApp f e) es of
    Refl -> Refl

-- | A shift moves into 'tConSpineAcc' when it finds a constructor spine.
shiftTConSpineAcc ::
    foreach (c :: Nat) (u :: Ty) (acc :: List Ty) ->
    tConSpineAcc u acc :~: IsConSpine d ts ->
    tConSpineAcc (shiftTy c u) (shiftTys c acc) :~: IsConSpine d (shiftTys c ts)
shiftTConSpineAcc _ (TCon _) _ Refl = Refl
shiftTConSpineAcc c (TApp f a) acc eq = shiftTConSpineAcc c f (a : acc) eq
shiftTConSpineAcc _ (TVar _) _ eq = case eq of {}
shiftTConSpineAcc _ TMatchability _ eq = case eq of {}
shiftTConSpineAcc _ TMultiplicity _ eq = case eq of {}
shiftTConSpineAcc _ TMultOne _ eq = case eq of {}
shiftTConSpineAcc _ TMultMany _ eq = case eq of {}
shiftTConSpineAcc _ (TMultMul _ _) _ eq = case eq of {}
shiftTConSpineAcc _ TSize _ eq = case eq of {}
shiftTConSpineAcc _ TExtSize _ eq = case eq of {}
shiftTConSpineAcc _ TSize0 _ eq = case eq of {}
shiftTConSpineAcc _ (TSizeUp _) _ eq = case eq of {}
shiftTConSpineAcc _ (TSizeMax _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TSizeFin _) _ eq = case eq of {}
shiftTConSpineAcc _ TSizeInfty _ eq = case eq of {}
shiftTConSpineAcc _ (TSizeLt _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TSizeLe _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TSizeSub _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TDelayed _ _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TSizeArr _ _) _ eq = case eq of {}
shiftTConSpineAcc _ TSort _ eq = case eq of {}
shiftTConSpineAcc _ (TTypeHead _ _) _ eq = case eq of {}
shiftTConSpineAcc _ TLevity _ eq = case eq of {}
shiftTConSpineAcc _ (TLevVal _) _ eq = case eq of {}
shiftTConSpineAcc _ TRuntimeRep _ eq = case eq of {}
shiftTConSpineAcc _ (TRepBoxed _) _ eq = case eq of {}
shiftTConSpineAcc _ (TRepScalar _) _ eq = case eq of {}
shiftTConSpineAcc _ (TRepTuple _) _ eq = case eq of {}
shiftTConSpineAcc _ (TRepSum _) _ eq = case eq of {}
shiftTConSpineAcc _ (TStatePrim _) _ eq = case eq of {}
shiftTConSpineAcc _ (TUnboxedTuple _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TUnboxedSum _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TPrim _) _ eq = case eq of {}
shiftTConSpineAcc _ (TSolo _) _ eq = case eq of {}
shiftTConSpineAcc _ (THidden _) _ eq = case eq of {}
shiftTConSpineAcc _ (TFam _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TExists _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TArr _ _ _ _ _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TAll _ _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TPi _ _ _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TCoArr _ _ _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TCoArrR _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TCast _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TCApp _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TPro _ _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TTm _) _ eq = case eq of {}

-- | A substitution moves into 'tConSpineAcc' when it finds a constructor spine.
substTConSpineAcc ::
    foreach (c :: Nat) (s :: Repl) (u :: Ty) (acc :: List Ty) ->
    tConSpineAcc u acc :~: IsConSpine d ts ->
    tConSpineAcc (substTy c s u) (substTys c s acc) :~: IsConSpine d (substTys c s ts)
substTConSpineAcc _ _ (TCon _) _ Refl = Refl
substTConSpineAcc c s (TApp f a) acc eq = substTConSpineAcc c s f (a : acc) eq
substTConSpineAcc _ _ (TVar _) _ eq = case eq of {}
substTConSpineAcc _ _ TMatchability _ eq = case eq of {}
substTConSpineAcc _ _ TMultiplicity _ eq = case eq of {}
substTConSpineAcc _ _ TMultOne _ eq = case eq of {}
substTConSpineAcc _ _ TMultMany _ eq = case eq of {}
substTConSpineAcc _ _ (TMultMul _ _) _ eq = case eq of {}
substTConSpineAcc _ _ TSize _ eq = case eq of {}
substTConSpineAcc _ _ TExtSize _ eq = case eq of {}
substTConSpineAcc _ _ TSize0 _ eq = case eq of {}
substTConSpineAcc _ _ (TSizeUp _) _ eq = case eq of {}
substTConSpineAcc _ _ (TSizeMax _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TSizeFin _) _ eq = case eq of {}
substTConSpineAcc _ _ TSizeInfty _ eq = case eq of {}
substTConSpineAcc _ _ (TSizeLt _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TSizeLe _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TSizeSub _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TDelayed _ _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TSizeArr _ _) _ eq = case eq of {}
substTConSpineAcc _ _ TSort _ eq = case eq of {}
substTConSpineAcc _ _ (TTypeHead _ _) _ eq = case eq of {}
substTConSpineAcc _ _ TLevity _ eq = case eq of {}
substTConSpineAcc _ _ (TLevVal _) _ eq = case eq of {}
substTConSpineAcc _ _ TRuntimeRep _ eq = case eq of {}
substTConSpineAcc _ _ (TRepBoxed _) _ eq = case eq of {}
substTConSpineAcc _ _ (TRepScalar _) _ eq = case eq of {}
substTConSpineAcc _ _ (TRepTuple _) _ eq = case eq of {}
substTConSpineAcc _ _ (TRepSum _) _ eq = case eq of {}
substTConSpineAcc _ _ (TStatePrim _) _ eq = case eq of {}
substTConSpineAcc _ _ (TUnboxedTuple _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TUnboxedSum _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TPrim _) _ eq = case eq of {}
substTConSpineAcc _ _ (TSolo _) _ eq = case eq of {}
substTConSpineAcc _ _ (THidden _) _ eq = case eq of {}
substTConSpineAcc _ _ (TFam _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TExists _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TArr _ _ _ _ _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TAll _ _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TPi _ _ _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TCoArr _ _ _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TCoArrR _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TCast _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TCApp _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TPro _ _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TTm _) _ eq = case eq of {}

-- | A shift moves into 'tConSpine' when it finds a constructor spine.
shiftTConSpine ::
    foreach (c :: Nat) (u :: Ty) ->
    tConSpine u :~: IsConSpine d ts ->
    tConSpine (shiftTy c u) :~: IsConSpine d (shiftTys c ts)
shiftTConSpine c u eq = shiftTConSpineAcc c u [] eq

-- | A substitution moves into 'tConSpine' when it finds a constructor spine.
substTConSpine ::
    foreach (c :: Nat) (s :: Repl) (u :: Ty) ->
    tConSpine u :~: IsConSpine d ts ->
    tConSpine (substTy c s u) :~: IsConSpine d (substTys c s ts)
substTConSpine c s u eq = substTConSpineAcc c s u [] eq

-- | A shift keeps 'IsCastSpine'.
shiftTConSpineCastAcc ::
    foreach (c :: Nat) (u :: Ty) (acc :: List Ty) ->
    tConSpineAcc u acc :~: IsCastSpine ->
    tConSpineAcc (shiftTy c u) (shiftTys c acc) :~: IsCastSpine
shiftTConSpineCastAcc _ (TCast _ _) _ Refl = Refl
shiftTConSpineCastAcc _ (TCApp _ _) _ Refl = Refl
shiftTConSpineCastAcc _ (THidden _) _ Refl = Refl
shiftTConSpineCastAcc _ (TFam _ _) _ Refl = Refl
shiftTConSpineCastAcc c (TApp f a) acc eq = shiftTConSpineCastAcc c f (a : acc) eq
shiftTConSpineCastAcc _ (TCon _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TVar _) _ eq = case eq of {}
shiftTConSpineCastAcc _ TMatchability _ eq = case eq of {}
shiftTConSpineCastAcc _ TMultiplicity _ eq = case eq of {}
shiftTConSpineCastAcc _ TMultOne _ eq = case eq of {}
shiftTConSpineCastAcc _ TMultMany _ eq = case eq of {}
shiftTConSpineCastAcc _ (TMultMul _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ TSize _ eq = case eq of {}
shiftTConSpineCastAcc _ TExtSize _ eq = case eq of {}
shiftTConSpineCastAcc _ TSize0 _ eq = case eq of {}
shiftTConSpineCastAcc _ (TSizeUp _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TSizeMax _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TSizeFin _) _ eq = case eq of {}
shiftTConSpineCastAcc _ TSizeInfty _ eq = case eq of {}
shiftTConSpineCastAcc _ (TSizeLt _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TSizeLe _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TSizeSub _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TDelayed _ _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TSizeArr _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ TSort _ eq = case eq of {}
shiftTConSpineCastAcc _ (TTypeHead _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ TLevity _ eq = case eq of {}
shiftTConSpineCastAcc _ (TLevVal _) _ eq = case eq of {}
shiftTConSpineCastAcc _ TRuntimeRep _ eq = case eq of {}
shiftTConSpineCastAcc _ (TRepBoxed _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TRepScalar _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TRepTuple _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TRepSum _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TStatePrim _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TUnboxedTuple _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TUnboxedSum _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TPrim _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TSolo _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TExists _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TArr _ _ _ _ _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TAll _ _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TPi _ _ _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TCoArr _ _ _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TCoArrR _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TPro _ _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TTm _) _ eq = case eq of {}

-- | A substitution keeps 'IsCastSpine'.
substTConSpineCastAcc ::
    foreach (c :: Nat) (s :: Repl) (u :: Ty) (acc :: List Ty) ->
    tConSpineAcc u acc :~: IsCastSpine ->
    tConSpineAcc (substTy c s u) (substTys c s acc) :~: IsCastSpine
substTConSpineCastAcc _ _ (TCast _ _) _ Refl = Refl
substTConSpineCastAcc _ _ (TCApp _ _) _ Refl = Refl
substTConSpineCastAcc _ _ (THidden _) _ Refl = Refl
substTConSpineCastAcc _ _ (TFam _ _) _ Refl = Refl
substTConSpineCastAcc c s (TApp f a) acc eq = substTConSpineCastAcc c s f (a : acc) eq
substTConSpineCastAcc _ _ (TCon _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TVar _) _ eq = case eq of {}
substTConSpineCastAcc _ _ TMatchability _ eq = case eq of {}
substTConSpineCastAcc _ _ TMultiplicity _ eq = case eq of {}
substTConSpineCastAcc _ _ TMultOne _ eq = case eq of {}
substTConSpineCastAcc _ _ TMultMany _ eq = case eq of {}
substTConSpineCastAcc _ _ (TMultMul _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ TSize _ eq = case eq of {}
substTConSpineCastAcc _ _ TExtSize _ eq = case eq of {}
substTConSpineCastAcc _ _ TSize0 _ eq = case eq of {}
substTConSpineCastAcc _ _ (TSizeUp _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TSizeMax _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TSizeFin _) _ eq = case eq of {}
substTConSpineCastAcc _ _ TSizeInfty _ eq = case eq of {}
substTConSpineCastAcc _ _ (TSizeLt _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TSizeLe _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TSizeSub _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TDelayed _ _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TSizeArr _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ TSort _ eq = case eq of {}
substTConSpineCastAcc _ _ (TTypeHead _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ TLevity _ eq = case eq of {}
substTConSpineCastAcc _ _ (TLevVal _) _ eq = case eq of {}
substTConSpineCastAcc _ _ TRuntimeRep _ eq = case eq of {}
substTConSpineCastAcc _ _ (TRepBoxed _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TRepScalar _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TRepTuple _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TRepSum _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TStatePrim _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TUnboxedTuple _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TUnboxedSum _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TPrim _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TSolo _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TExists _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TArr _ _ _ _ _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TAll _ _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TPi _ _ _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TCoArr _ _ _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TCoArrR _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TPro _ _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TTm _) _ eq = case eq of {}

-- | A shift keeps 'IsCastSpine' on 'tConSpine'.
shiftTConSpineCast ::
    foreach (c :: Nat) (u :: Ty) ->
    tConSpine u :~: IsCastSpine ->
    tConSpine (shiftTy c u) :~: IsCastSpine
shiftTConSpineCast c u eq = shiftTConSpineCastAcc c u [] eq

-- | A substitution keeps 'IsCastSpine' on 'tConSpine'.
substTConSpineCast ::
    foreach (c :: Nat) (s :: Repl) (u :: Ty) ->
    tConSpine u :~: IsCastSpine ->
    tConSpine (substTy c s u) :~: IsCastSpine
substTConSpineCast c s u eq = substTConSpineCastAcc c s u [] eq

-- | A shift moves into the tagged application of an alternative.
shiftApplyOrd ::
    foreach (c :: Nat) (ord :: List SlotTag) (f :: Expr) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    shiftE c (applyOrd ord f xs kos es)
        :~: applyOrd ord (shiftE c f) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es)
shiftApplyOrd _ [] _ _ _ _ = Refl
shiftApplyOrd c (TagTy : ord) f (x : xs) kos es = case shiftApplyOrd c ord (ETApp f x) xs kos es of
    Refl -> Refl
shiftApplyOrd _ (TagTy : _) _ [] _ _ = Refl
shiftApplyOrd c (TagTyK : ord) f (x : xs) kos es = case shiftApplyOrd c ord (ETApp f x) xs kos es of
    Refl -> Refl
shiftApplyOrd _ (TagTyK : _) _ [] _ _ = Refl
shiftApplyOrd c (TagTyArr : ord) f (x : xs) kos es = case shiftApplyOrd c ord (ETApp f x) xs kos es of
    Refl -> Refl
shiftApplyOrd _ (TagTyArr : _) _ [] _ _ = Refl
shiftApplyOrd c (TagCo : ord) f xs (RANom k : kos) es = case shiftApplyOrd c ord (ECoApp f k) xs kos es of
    Refl -> Refl
shiftApplyOrd c (TagCo : ord) f xs (RARep k : kos) es = case shiftApplyOrd c ord (ECoAppR f k) xs kos es of
    Refl -> Refl
shiftApplyOrd c (TagCo : ord) f xs (RAPhant t _ : kos) es = case shiftApplyOrd c ord (ECoAppR f (RCoRefl t)) xs kos es of
    Refl -> Refl
shiftApplyOrd c (TagCo : ord) f xs (RASizeOrd ev : kos) es = case shiftApplyOrd c ord (ESizeOrdApp f ev) xs kos es of
    Refl -> Refl
shiftApplyOrd c (TagCo : ord) f xs (RASizeSub ev : kos) es = case shiftApplyOrd c ord (ESizeSubApp f ev) xs kos es of
    Refl -> Refl
shiftApplyOrd _ (TagCo : _) _ _ [] _ = Refl
shiftApplyOrd c (TagPrim : ord) f xs kos (e : es) = case shiftApplyOrd c ord (EApp f (ELam ModeP TMultMany TMatchability (shiftE Zero e))) xs kos es of
    Refl -> case shiftShiftE (LEZero :: LE Zero c) e of Refl -> Refl
shiftApplyOrd _ (TagPrim : _) _ _ _ [] = Refl
shiftApplyOrd c (TagTm : ord) f xs kos (e : es) = case shiftApplyOrd c ord (EApp f e) xs kos es of
    Refl -> Refl
shiftApplyOrd _ (TagTm : _) _ _ _ [] = Refl

-- | A substitution moves into the tagged application of an alternative.
substApplyOrd ::
    foreach (c :: Nat) (s :: Repl) (ord :: List SlotTag) (f :: Expr) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    substE c s (applyOrd ord f xs kos es)
        :~: applyOrd ord (substE c s f) (substTys c s xs) (substRArgs c s kos) (substEs c s es)
substApplyOrd _ _ [] _ _ _ _ = Refl
substApplyOrd c s (TagTy : ord) f (x : xs) kos es = case substApplyOrd c s ord (ETApp f x) xs kos es of
    Refl -> Refl
substApplyOrd _ _ (TagTy : _) _ [] _ _ = Refl
substApplyOrd c s (TagTyK : ord) f (x : xs) kos es = case substApplyOrd c s ord (ETApp f x) xs kos es of
    Refl -> Refl
substApplyOrd _ _ (TagTyK : _) _ [] _ _ = Refl
substApplyOrd c s (TagTyArr : ord) f (x : xs) kos es = case substApplyOrd c s ord (ETApp f x) xs kos es of
    Refl -> Refl
substApplyOrd _ _ (TagTyArr : _) _ [] _ _ = Refl
substApplyOrd c s (TagCo : ord) f xs (RANom k : kos) es = case substApplyOrd c s ord (ECoApp f k) xs kos es of
    Refl -> Refl
substApplyOrd c s (TagCo : ord) f xs (RARep k : kos) es = case substApplyOrd c s ord (ECoAppR f k) xs kos es of
    Refl -> Refl
substApplyOrd c s (TagCo : ord) f xs (RAPhant t _ : kos) es = case substApplyOrd c s ord (ECoAppR f (RCoRefl t)) xs kos es of
    Refl -> Refl
substApplyOrd c s (TagCo : ord) f xs (RASizeOrd ev : kos) es = case substApplyOrd c s ord (ESizeOrdApp f ev) xs kos es of
    Refl -> Refl
substApplyOrd c s (TagCo : ord) f xs (RASizeSub ev : kos) es = case substApplyOrd c s ord (ESizeSubApp f ev) xs kos es of
    Refl -> Refl
substApplyOrd _ _ (TagCo : _) _ _ [] _ = Refl
substApplyOrd c s (TagPrim : ord) f xs kos (e : es) = case substApplyOrd c s ord (EApp f (ELam ModeP TMultMany TMatchability (shiftE Zero e))) xs kos es of
    Refl -> case shiftSubstE Zero c LEZero s e of Refl -> Refl
substApplyOrd _ _ (TagPrim : _) _ _ _ [] = Refl
substApplyOrd c s (TagTm : ord) f xs kos (e : es) = case substApplyOrd c s ord (EApp f e) xs kos es of
    Refl -> Refl
substApplyOrd _ _ (TagTm : _) _ _ _ [] = Refl

-- | A shift moves into 'kpushParams'.
shiftKPushParams ::
    foreach (c :: Nat) (ks :: List Kind) (co :: Co) (acc :: Co) (i :: Nat) ->
    shiftCo c (kpushParams ks co acc i) :~: kpushParams ks (shiftCo c co) (shiftCo c acc) i
shiftKPushParams _ [] _ _ _ = Refl
shiftKPushParams c (_ : ks) co acc i = shiftKPushParams c ks co (CoInst acc (CoNth i co)) (Succ i)

-- | A substitution moves into 'kpushParams'.
substKPushParams ::
    foreach (c :: Nat) (s :: Repl) (ks :: List Kind) (co :: Co) (acc :: Co) (i :: Nat) ->
    substCo c s (kpushParams ks co acc i) :~: kpushParams ks (substCo c s co) (substCo c s acc) i
substKPushParams _ _ [] _ _ _ = Refl
substKPushParams c s (_ : ks) co acc i = substKPushParams c s ks co (CoInst acc (CoNth i co)) (Succ i)

-- | A shift moves into 'kpushCoNom'.
shiftKPushCoNom :: foreach (c :: Nat) (acc :: Co) (ko :: RArg) -> shiftRArg c (kpushCoNom acc ko) :~: kpushCoNom (shiftCo c acc) (shiftRArg c ko)
shiftKPushCoNom _ _ (RANom _) = Refl
shiftKPushCoNom _ _ (RARep _) = Refl
shiftKPushCoNom _ _ (RAPhant _ _) = Refl
shiftKPushCoNom _ _ (RASizeOrd _) = Refl
shiftKPushCoNom _ _ (RASizeSub _) = Refl

-- | A substitution moves into 'kpushCoNom'.
substKPushCoNom :: foreach (c :: Nat) (s :: Repl) (acc :: Co) (ko :: RArg) -> substRArg c s (kpushCoNom acc ko) :~: kpushCoNom (substCo c s acc) (substRArg c s ko)
substKPushCoNom _ _ _ (RANom _) = Refl
substKPushCoNom _ _ _ (RARep _) = Refl
substKPushCoNom _ _ _ (RAPhant _ _) = Refl
substKPushCoNom _ _ _ (RASizeOrd _) = Refl
substKPushCoNom _ _ _ (RASizeSub _) = Refl

-- | A shift moves into 'kpushCoRep'.
shiftKPushCoRep :: foreach (c :: Nat) (acc :: Co) (ko :: RArg) -> shiftRArg c (kpushCoRep acc ko) :~: kpushCoRep (shiftCo c acc) (shiftRArg c ko)
shiftKPushCoRep _ _ (RANom _) = Refl
shiftKPushCoRep _ _ (RARep _) = Refl
shiftKPushCoRep _ _ (RAPhant _ _) = Refl
shiftKPushCoRep _ _ (RASizeOrd _) = Refl
shiftKPushCoRep _ _ (RASizeSub _) = Refl

-- | A substitution moves into 'kpushCoRep'.
substKPushCoRep :: foreach (c :: Nat) (s :: Repl) (acc :: Co) (ko :: RArg) -> substRArg c s (kpushCoRep acc ko) :~: kpushCoRep (substCo c s acc) (substRArg c s ko)
substKPushCoRep _ _ _ (RANom _) = Refl
substKPushCoRep _ _ _ (RARep _) = Refl
substKPushCoRep _ _ _ (RAPhant _ _) = Refl
substKPushCoRep _ _ _ (RASizeOrd _) = Refl
substKPushCoRep _ _ _ (RASizeSub _) = Refl

-- | A shift moves into 'kpushCoSizeOrd'.
shiftKPushCoSizeOrd :: foreach (c :: Nat) (acc :: Co) (ko :: RArg) -> shiftRArg c (kpushCoSizeOrd acc ko) :~: kpushCoSizeOrd (shiftCo c acc) (shiftRArg c ko)
shiftKPushCoSizeOrd _ _ (RANom _) = Refl
shiftKPushCoSizeOrd _ _ (RARep _) = Refl
shiftKPushCoSizeOrd _ _ (RAPhant _ _) = Refl
shiftKPushCoSizeOrd _ _ (RASizeOrd _) = Refl
shiftKPushCoSizeOrd _ _ (RASizeSub _) = Refl

-- | A substitution moves into 'kpushCoSizeOrd'.
substKPushCoSizeOrd :: foreach (c :: Nat) (s :: Repl) (acc :: Co) (ko :: RArg) -> substRArg c s (kpushCoSizeOrd acc ko) :~: kpushCoSizeOrd (substCo c s acc) (substRArg c s ko)
substKPushCoSizeOrd _ _ _ (RANom _) = Refl
substKPushCoSizeOrd _ _ _ (RARep _) = Refl
substKPushCoSizeOrd _ _ _ (RAPhant _ _) = Refl
substKPushCoSizeOrd _ _ _ (RASizeOrd _) = Refl
substKPushCoSizeOrd _ _ _ (RASizeSub _) = Refl

-- | A shift moves into 'kpushNextEq'.
shiftKPushNextEq :: foreach (c :: Nat) (acc :: Co) (ko :: RArg) -> shiftCo c (kpushNextEq acc ko) :~: kpushNextEq (shiftCo c acc) (shiftRArg c ko)
shiftKPushNextEq _ _ (RANom _) = Refl
shiftKPushNextEq _ _ (RARep _) = Refl
shiftKPushNextEq _ _ (RAPhant _ _) = Refl
shiftKPushNextEq _ _ (RASizeOrd _) = Refl
shiftKPushNextEq _ _ (RASizeSub _) = Refl

-- | A substitution moves into 'kpushNextEq'.
substKPushNextEq :: foreach (c :: Nat) (s :: Repl) (acc :: Co) (ko :: RArg) -> substCo c s (kpushNextEq acc ko) :~: kpushNextEq (substCo c s acc) (substRArg c s ko)
substKPushNextEq _ _ _ (RANom _) = Refl
substKPushNextEq _ _ _ (RARep _) = Refl
substKPushNextEq _ _ _ (RAPhant _ _) = Refl
substKPushNextEq _ _ _ (RASizeOrd _) = Refl
substKPushNextEq _ _ _ (RASizeSub _) = Refl

-- | A shift moves into 'kpushXs'.
shiftKPushXs ::
    foreach (c :: Nat) (slots :: List Slot) (acc :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    shiftTys c (kpushXs slots acc xs kos es) :~: kpushXs slots (shiftCo c acc) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es)
shiftKPushXs _ [] _ _ _ _ = Refl
shiftKPushXs c (SEx (KTy KClassSort h) : slots) acc (x : xs) kos es = case isLiftedTypeHead h of
    True -> case shiftKPushXs c slots (CoInst acc (CoRefl x)) xs kos es of Refl -> Refl
    False -> case shiftKPushXs c slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es of Refl -> Refl
shiftKPushXs _ (SEx (KTy KClassSort h) : _) _ [] _ _ = case isLiftedTypeHead h of
    True -> Refl
    False -> Refl
shiftKPushXs c (SEx (KTy (KClassVal _) _) : slots) acc (x : xs) kos es = case shiftUnreflect c x of
    Refl -> case shiftKPushXs c slots (CoInst acc (CoGRefl x (CoKindDom (KCoAllDom (RCoSub acc))))) xs kos es of Refl -> Refl
shiftKPushXs _ (SEx (KTy (KClassVal _) _) : _) _ [] _ _ = Refl
shiftKPushXs c (SEx (KFun _ _ _) : slots) acc (x : xs) kos es = case shiftKPushXs c slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es of Refl -> Refl
shiftKPushXs _ (SEx (KFun _ _ _) : _) _ [] _ _ = Refl
shiftKPushXs c (SEx (KCoFun _ _ _) : slots) acc (x : xs) kos es = case shiftKPushXs c slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es of Refl -> Refl
shiftKPushXs _ (SEx (KCoFun _ _ _) : _) _ [] _ _ = Refl
shiftKPushXs c (SEq _ _ _ : slots) acc xs (ko : kos) es = case shiftKPushNextEq c acc ko of
    Refl -> shiftKPushXs c slots (kpushNextEq acc ko) xs kos es
shiftKPushXs _ (SEq _ _ _ : _) _ _ [] _ = Refl
shiftKPushXs c (SEqR _ : slots) acc xs (_ : kos) es = shiftKPushXs c slots (CoCod (CoCod acc)) xs kos es
shiftKPushXs _ (SEqR _ : _) _ _ [] _ = Refl
shiftKPushXs c (SPrimField _ : slots) acc xs kos (_ : es) = shiftKPushXs c slots acc xs kos es
shiftKPushXs _ (SPrimField _ : _) _ _ _ [] = Refl
shiftKPushXs c (SSizeOrd _ _ _ _ : slots) acc xs (_ : kos) es = shiftKPushXs c slots (CoSizeArrCod acc) xs kos es
shiftKPushXs _ (SSizeOrd _ _ _ _ : _) _ _ [] _ = Refl
shiftKPushXs c (SField _ _ : slots) acc xs kos (e : es) = case shiftReflect c e of
    Refl -> shiftKPushXs c slots (CoInstR acc (CoGRefl (reflect e) (CoPiDom acc))) xs kos es
shiftKPushXs _ (SField _ _ : _) _ _ _ [] = Refl

-- | A coherent substitution moves into 'kpushXs'.
substKPushXs ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (slots :: List Slot) (acc :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    substTys c (cohEvidence k0 e0) (kpushXs slots acc xs kos es)
        :~: kpushXs slots (substCo c (cohEvidence k0 e0) acc) (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es)
substKPushXs _ _ _ _ [] _ _ _ _ = Refl
substKPushXs c k0 e0 ur (SEx (KTy KClassSort h) : slots) acc (x : xs) kos es = case isLiftedTypeHead h of
    True -> case substKPushXs c k0 e0 ur slots (CoInst acc (CoRefl x)) xs kos es of Refl -> Refl
    False -> case substKPushXs c k0 e0 ur slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es of Refl -> Refl
substKPushXs _ _ _ _ (SEx (KTy KClassSort h) : _) _ [] _ _ = case isLiftedTypeHead h of
    True -> Refl
    False -> Refl
substKPushXs c k0 e0 ur (SEx (KTy (KClassVal _) _) : slots) acc (x : xs) kos es = case substUnreflect c k0 e0 x ur of
    Refl -> case substKPushXs c k0 e0 ur slots (CoInst acc (CoGRefl x (CoKindDom (KCoAllDom (RCoSub acc))))) xs kos es of Refl -> Refl
substKPushXs _ _ _ _ (SEx (KTy (KClassVal _) _) : _) _ [] _ _ = Refl
substKPushXs c k0 e0 ur (SEx (KFun _ _ _) : slots) acc (x : xs) kos es =
    case substKPushXs c k0 e0 ur slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es of Refl -> Refl
substKPushXs _ _ _ _ (SEx (KFun _ _ _) : _) _ [] _ _ = Refl
substKPushXs c k0 e0 ur (SEx (KCoFun _ _ _) : slots) acc (x : xs) kos es =
    case substKPushXs c k0 e0 ur slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es of Refl -> Refl
substKPushXs _ _ _ _ (SEx (KCoFun _ _ _) : _) _ [] _ _ = Refl
substKPushXs c k0 e0 ur (SEq _ _ _ : slots) acc xs (ko : kos) es = case substKPushNextEq c (cohEvidence k0 e0) acc ko of
    Refl -> substKPushXs c k0 e0 ur slots (kpushNextEq acc ko) xs kos es
substKPushXs _ _ _ _ (SEq _ _ _ : _) _ _ [] _ = Refl
substKPushXs c k0 e0 ur (SEqR _ : slots) acc xs (_ : kos) es = substKPushXs c k0 e0 ur slots (CoCod (CoCod acc)) xs kos es
substKPushXs _ _ _ _ (SEqR _ : _) _ _ [] _ = Refl
substKPushXs c k0 e0 ur (SPrimField _ : slots) acc xs kos (_ : es) = substKPushXs c k0 e0 ur slots acc xs kos es
substKPushXs _ _ _ _ (SPrimField _ : _) _ _ _ [] = Refl
substKPushXs c k0 e0 ur (SSizeOrd _ _ _ _ : slots) acc xs (_ : kos) es = substKPushXs c k0 e0 ur slots (CoSizeArrCod acc) xs kos es
substKPushXs _ _ _ _ (SSizeOrd _ _ _ _ : _) _ _ [] _ = Refl
substKPushXs c k0 e0 ur (SField _ _ : slots) acc xs kos (e : es) = case substReflect c k0 e0 e of
    Refl -> substKPushXs c k0 e0 ur slots (CoInstR acc (CoGRefl (reflect e) (CoPiDom acc))) xs kos es
substKPushXs _ _ _ _ (SField _ _ : _) _ _ _ [] = Refl

-- | A shift moves into 'kpushKos'.
shiftKPushKos ::
    foreach (c :: Nat) (slots :: List Slot) (acc :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    shiftRArgs c (kpushKos slots acc xs kos es) :~: kpushKos slots (shiftCo c acc) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es)
shiftKPushKos _ [] _ _ _ _ = Refl
shiftKPushKos c (SEx (KTy KClassSort h) : slots) acc (x : xs) kos es = case isLiftedTypeHead h of
    True -> shiftKPushKos c slots (CoInst acc (CoRefl x)) xs kos es
    False -> shiftKPushKos c slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es
shiftKPushKos _ (SEx (KTy KClassSort h) : _) _ [] _ _ = case isLiftedTypeHead h of
    True -> Refl
    False -> Refl
shiftKPushKos c (SEx (KTy (KClassVal _) _) : slots) acc (x : xs) kos es = shiftKPushKos c slots (CoInst acc (CoGRefl x (CoKindDom (KCoAllDom (RCoSub acc))))) xs kos es
shiftKPushKos _ (SEx (KTy (KClassVal _) _) : _) _ [] _ _ = Refl
shiftKPushKos c (SEx (KFun _ _ _) : slots) acc (x : xs) kos es = shiftKPushKos c slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es
shiftKPushKos _ (SEx (KFun _ _ _) : _) _ [] _ _ = Refl
shiftKPushKos c (SEx (KCoFun _ _ _) : slots) acc (x : xs) kos es = shiftKPushKos c slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es
shiftKPushKos _ (SEx (KCoFun _ _ _) : _) _ [] _ _ = Refl
shiftKPushKos c (SEq _ _ _ : slots) acc xs (ko : kos) es = case shiftKPushCoNom c acc ko of
    Refl -> case shiftKPushNextEq c acc ko of
        Refl -> case shiftKPushKos c slots (kpushNextEq acc ko) xs kos es of Refl -> Refl
shiftKPushKos _ (SEq _ _ _ : _) _ _ [] _ = Refl
shiftKPushKos c (SEqR _ : slots) acc xs (ko : kos) es = case shiftKPushCoRep c acc ko of
    Refl -> case shiftKPushKos c slots (CoCod (CoCod acc)) xs kos es of Refl -> Refl
shiftKPushKos _ (SEqR _ : _) _ _ [] _ = Refl
shiftKPushKos c (SPrimField _ : slots) acc xs kos (_ : es) = shiftKPushKos c slots acc xs kos es
shiftKPushKos _ (SPrimField _ : _) _ _ _ [] = Refl
shiftKPushKos c (SSizeOrd _ _ _ _ : slots) acc xs (ko : kos) es = case shiftKPushCoSizeOrd c acc ko of
    Refl -> case shiftKPushKos c slots (CoSizeArrCod acc) xs kos es of Refl -> Refl
shiftKPushKos _ (SSizeOrd _ _ _ _ : _) _ _ [] _ = Refl
shiftKPushKos c (SField _ _ : slots) acc xs kos (e : es) = case shiftReflect c e of
    Refl -> shiftKPushKos c slots (CoInstR acc (CoGRefl (reflect e) (CoPiDom acc))) xs kos es
shiftKPushKos _ (SField _ _ : _) _ _ _ [] = Refl

-- | A coherent substitution moves into 'kpushKos'.
substKPushKos ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (slots :: List Slot) (acc :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    substRArgs c (cohEvidence k0 e0) (kpushKos slots acc xs kos es)
        :~: kpushKos slots (substCo c (cohEvidence k0 e0) acc) (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es)
substKPushKos _ _ _ [] _ _ _ _ = Refl
substKPushKos c k0 e0 (SEx (KTy KClassSort h) : slots) acc (x : xs) kos es = case isLiftedTypeHead h of
    True -> substKPushKos c k0 e0 slots (CoInst acc (CoRefl x)) xs kos es
    False -> substKPushKos c k0 e0 slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es
substKPushKos _ _ _ (SEx (KTy KClassSort h) : _) _ [] _ _ = case isLiftedTypeHead h of
    True -> Refl
    False -> Refl
substKPushKos c k0 e0 (SEx (KTy (KClassVal _) _) : slots) acc (x : xs) kos es = substKPushKos c k0 e0 slots (CoInst acc (CoGRefl x (CoKindDom (KCoAllDom (RCoSub acc))))) xs kos es
substKPushKos _ _ _ (SEx (KTy (KClassVal _) _) : _) _ [] _ _ = Refl
substKPushKos c k0 e0 (SEx (KFun _ _ _) : slots) acc (x : xs) kos es = substKPushKos c k0 e0 slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es
substKPushKos _ _ _ (SEx (KFun _ _ _) : _) _ [] _ _ = Refl
substKPushKos c k0 e0 (SEx (KCoFun _ _ _) : slots) acc (x : xs) kos es = substKPushKos c k0 e0 slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es
substKPushKos _ _ _ (SEx (KCoFun _ _ _) : _) _ [] _ _ = Refl
substKPushKos c k0 e0 (SEq _ _ _ : slots) acc xs (ko : kos) es = case substKPushCoNom c (cohEvidence k0 e0) acc ko of
    Refl -> case substKPushNextEq c (cohEvidence k0 e0) acc ko of
        Refl -> case substKPushKos c k0 e0 slots (kpushNextEq acc ko) xs kos es of Refl -> Refl
substKPushKos _ _ _ (SEq _ _ _ : _) _ _ [] _ = Refl
substKPushKos c k0 e0 (SEqR _ : slots) acc xs (ko : kos) es = case substKPushCoRep c (cohEvidence k0 e0) acc ko of
    Refl -> case substKPushKos c k0 e0 slots (CoCod (CoCod acc)) xs kos es of Refl -> Refl
substKPushKos _ _ _ (SEqR _ : _) _ _ [] _ = Refl
substKPushKos c k0 e0 (SPrimField _ : slots) acc xs kos (_ : es) = substKPushKos c k0 e0 slots acc xs kos es
substKPushKos _ _ _ (SPrimField _ : _) _ _ _ [] = Refl
substKPushKos c k0 e0 (SSizeOrd _ _ _ _ : slots) acc xs (ko : kos) es = case substKPushCoSizeOrd c (cohEvidence k0 e0) acc ko of
    Refl -> case substKPushKos c k0 e0 slots (CoSizeArrCod acc) xs kos es of Refl -> Refl
substKPushKos _ _ _ (SSizeOrd _ _ _ _ : _) _ _ [] _ = Refl
substKPushKos c k0 e0 (SField _ _ : slots) acc xs kos (e : es) = case substReflect c k0 e0 e of
    Refl -> substKPushKos c k0 e0 slots (CoInstR acc (CoGRefl (reflect e) (CoPiDom acc))) xs kos es
substKPushKos _ _ _ (SField _ _ : _) _ _ _ [] = Refl

-- | A shift moves into 'kpushEs'.
shiftKPushEs ::
    foreach (c :: Nat) (slots :: List Slot) (acc :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    shiftEs c (kpushEs slots acc xs kos es) :~: kpushEs slots (shiftCo c acc) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es)
shiftKPushEs _ [] _ _ _ _ = Refl
shiftKPushEs c (SEx (KTy KClassSort h) : slots) acc (x : xs) kos es = case isLiftedTypeHead h of
    True -> shiftKPushEs c slots (CoInst acc (CoRefl x)) xs kos es
    False -> shiftKPushEs c slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es
shiftKPushEs _ (SEx (KTy KClassSort h) : _) _ [] _ _ = case isLiftedTypeHead h of
    True -> Refl
    False -> Refl
shiftKPushEs c (SEx (KTy (KClassVal _) _) : slots) acc (x : xs) kos es = shiftKPushEs c slots (CoInst acc (CoGRefl x (CoKindDom (KCoAllDom (RCoSub acc))))) xs kos es
shiftKPushEs _ (SEx (KTy (KClassVal _) _) : _) _ [] _ _ = Refl
shiftKPushEs c (SEx (KFun _ _ _) : slots) acc (x : xs) kos es = shiftKPushEs c slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es
shiftKPushEs _ (SEx (KFun _ _ _) : _) _ [] _ _ = Refl
shiftKPushEs c (SEx (KCoFun _ _ _) : slots) acc (x : xs) kos es = shiftKPushEs c slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es
shiftKPushEs _ (SEx (KCoFun _ _ _) : _) _ [] _ _ = Refl
shiftKPushEs c (SEq _ _ _ : slots) acc xs (ko : kos) es = case shiftKPushNextEq c acc ko of
    Refl -> shiftKPushEs c slots (kpushNextEq acc ko) xs kos es
shiftKPushEs _ (SEq _ _ _ : _) _ _ [] _ = Refl
shiftKPushEs c (SEqR _ : slots) acc xs (_ : kos) es = shiftKPushEs c slots (CoCod (CoCod acc)) xs kos es
shiftKPushEs _ (SEqR _ : _) _ _ [] _ = Refl
shiftKPushEs c (SPrimField _ : slots) acc xs kos (_ : es) = case shiftKPushEs c slots acc xs kos es of Refl -> Refl
shiftKPushEs _ (SPrimField _ : _) _ _ _ [] = Refl
shiftKPushEs c (SSizeOrd _ _ _ _ : slots) acc xs (_ : kos) es = shiftKPushEs c slots (CoSizeArrCod acc) xs kos es
shiftKPushEs _ (SSizeOrd _ _ _ _ : _) _ _ [] _ = Refl
shiftKPushEs c (SField _ _ : slots) acc xs kos (e : es) = case shiftReflect c e of
    Refl -> case shiftKPushEs c slots (CoInstR acc (CoGRefl (reflect e) (CoPiDom acc))) xs kos es of Refl -> Refl
shiftKPushEs _ (SField _ _ : _) _ _ _ [] = Refl

-- | A coherent substitution moves into 'kpushEs'.
substKPushEs ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (slots :: List Slot) (acc :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    substEs c (cohEvidence k0 e0) (kpushEs slots acc xs kos es)
        :~: kpushEs slots (substCo c (cohEvidence k0 e0) acc) (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es)
substKPushEs _ _ _ [] _ _ _ _ = Refl
substKPushEs c k0 e0 (SEx (KTy KClassSort h) : slots) acc (x : xs) kos es = case isLiftedTypeHead h of
    True -> substKPushEs c k0 e0 slots (CoInst acc (CoRefl x)) xs kos es
    False -> substKPushEs c k0 e0 slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es
substKPushEs _ _ _ (SEx (KTy KClassSort h) : _) _ [] _ _ = case isLiftedTypeHead h of
    True -> Refl
    False -> Refl
substKPushEs c k0 e0 (SEx (KTy (KClassVal _) _) : slots) acc (x : xs) kos es = substKPushEs c k0 e0 slots (CoInst acc (CoGRefl x (CoKindDom (KCoAllDom (RCoSub acc))))) xs kos es
substKPushEs _ _ _ (SEx (KTy (KClassVal _) _) : _) _ [] _ _ = Refl
substKPushEs c k0 e0 (SEx (KFun _ _ _) : slots) acc (x : xs) kos es = substKPushEs c k0 e0 slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es
substKPushEs _ _ _ (SEx (KFun _ _ _) : _) _ [] _ _ = Refl
substKPushEs c k0 e0 (SEx (KCoFun _ _ _) : slots) acc (x : xs) kos es = substKPushEs c k0 e0 slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es
substKPushEs _ _ _ (SEx (KCoFun _ _ _) : _) _ [] _ _ = Refl
substKPushEs c k0 e0 (SEq _ _ _ : slots) acc xs (ko : kos) es = case substKPushNextEq c (cohEvidence k0 e0) acc ko of
    Refl -> substKPushEs c k0 e0 slots (kpushNextEq acc ko) xs kos es
substKPushEs _ _ _ (SEq _ _ _ : _) _ _ [] _ = Refl
substKPushEs c k0 e0 (SEqR _ : slots) acc xs (_ : kos) es = substKPushEs c k0 e0 slots (CoCod (CoCod acc)) xs kos es
substKPushEs _ _ _ (SEqR _ : _) _ _ [] _ = Refl
substKPushEs c k0 e0 (SPrimField _ : slots) acc xs kos (_ : es) = case substKPushEs c k0 e0 slots acc xs kos es of Refl -> Refl
substKPushEs _ _ _ (SPrimField _ : _) _ _ _ [] = Refl
substKPushEs c k0 e0 (SSizeOrd _ _ _ _ : slots) acc xs (_ : kos) es = substKPushEs c k0 e0 slots (CoSizeArrCod acc) xs kos es
substKPushEs _ _ _ (SSizeOrd _ _ _ _ : _) _ _ [] _ = Refl
substKPushEs c k0 e0 (SField _ _ : slots) acc xs kos (e : es) = case substReflect c k0 e0 e of
    Refl -> case substKPushEs c k0 e0 slots (CoInstR acc (CoGRefl (reflect e) (CoPiDom acc))) xs kos es of Refl -> Refl
substKPushEs _ _ _ (SField _ _ : _) _ _ _ [] = Refl

-- | A shift moves into the tagged existentials of a representationally pushed constructor.
shiftPushXsOrdR ::
    foreach (c :: Nat) (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (xs0 :: List Ty) (kos0 :: List RArg) (es0 :: List Expr) ->
    shiftTys c (pushXsOrdR ord j rco xs k xs0 kos0 es0)
        :~: pushXsOrdR ord j (shiftRCo c rco) (shiftTys c xs) k (shiftTys c xs0) (shiftRArgs c kos0) (shiftEs c es0)
shiftPushXsOrdR _ [] _ _ _ _ _ _ _ = Refl
shiftPushXsOrdR c (TagTy : ord) j rco (_ : xs) k xs0 kos0 es0 = case shiftPushXsOrdR c ord j rco xs k xs0 kos0 es0 of
    Refl -> Refl
shiftPushXsOrdR c (TagTy : ord) j rco [] k xs0 kos0 es0 = shiftPushXsOrdR c ord j rco [] k xs0 kos0 es0
shiftPushXsOrdR c (TagTyK : ord) j rco (x : xs) k xs0 kos0 es0 = case shiftUnreflect c x of
    Refl -> case shiftPushXsOrdR c ord j rco xs (Succ k) xs0 kos0 es0 of
        Refl -> Refl
shiftPushXsOrdR c (TagTyK : ord) j rco [] k xs0 kos0 es0 = shiftPushXsOrdR c ord j rco [] (Succ k) xs0 kos0 es0
shiftPushXsOrdR c (TagTyArr : ord) j rco (_ : xs) k xs0 kos0 es0 = case shiftPushXsOrdR c ord j rco xs (Succ k) xs0 kos0 es0 of
    Refl -> Refl
shiftPushXsOrdR c (TagTyArr : ord) j rco [] k xs0 kos0 es0 = shiftPushXsOrdR c ord j rco [] (Succ k) xs0 kos0 es0
shiftPushXsOrdR c (TagCo : ord) j rco xs k xs0 kos0 es0 = shiftPushXsOrdR c ord j rco xs (Succ (Succ k)) xs0 kos0 es0
shiftPushXsOrdR c (TagTm : ord) j rco xs k xs0 kos0 es0 = shiftPushXsOrdR c ord j rco xs (Succ k) xs0 kos0 es0
shiftPushXsOrdR c (TagPrim : ord) j rco xs k xs0 kos0 es0 = shiftPushXsOrdR c ord j rco xs (Succ k) xs0 kos0 es0

-- | A coherent substitution moves into the tagged existentials of a representationally pushed constructor.
substPushXsOrdR ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (xs0 :: List Ty) (kos0 :: List RArg) (es0 :: List Expr) ->
    substTys c (cohEvidence k0 e0) (pushXsOrdR ord j rco xs k xs0 kos0 es0)
        :~: pushXsOrdR
                ord
                j
                (substRCo c (cohEvidence k0 e0) rco)
                (substTys c (cohEvidence k0 e0) xs)
                k
                (substTys c (cohEvidence k0 e0) xs0)
                (substRArgs c (cohEvidence k0 e0) kos0)
                (substEs c (cohEvidence k0 e0) es0)
substPushXsOrdR _ _ _ _ [] _ _ _ _ _ _ _ = Refl
substPushXsOrdR c k0 e0 ur (TagTy : ord) j rco (_ : xs) k xs0 kos0 es0 = case substPushXsOrdR c k0 e0 ur ord j rco xs k xs0 kos0 es0 of
    Refl -> Refl
substPushXsOrdR c k0 e0 ur (TagTy : ord) j rco [] k xs0 kos0 es0 = substPushXsOrdR c k0 e0 ur ord j rco [] k xs0 kos0 es0
substPushXsOrdR c k0 e0 ur (TagTyK : ord) j rco (x : xs) k xs0 kos0 es0 = case substUnreflect c k0 e0 x ur of
    Refl -> case substPushXsOrdR c k0 e0 ur ord j rco xs (Succ k) xs0 kos0 es0 of
        Refl -> Refl
substPushXsOrdR c k0 e0 ur (TagTyK : ord) j rco [] k xs0 kos0 es0 = substPushXsOrdR c k0 e0 ur ord j rco [] (Succ k) xs0 kos0 es0
substPushXsOrdR c k0 e0 ur (TagTyArr : ord) j rco (_ : xs) k xs0 kos0 es0 = case substPushXsOrdR c k0 e0 ur ord j rco xs (Succ k) xs0 kos0 es0 of
    Refl -> Refl
substPushXsOrdR c k0 e0 ur (TagTyArr : ord) j rco [] k xs0 kos0 es0 = substPushXsOrdR c k0 e0 ur ord j rco [] (Succ k) xs0 kos0 es0
substPushXsOrdR c k0 e0 ur (TagCo : ord) j rco xs k xs0 kos0 es0 = substPushXsOrdR c k0 e0 ur ord j rco xs (Succ (Succ k)) xs0 kos0 es0
substPushXsOrdR c k0 e0 ur (TagTm : ord) j rco xs k xs0 kos0 es0 = substPushXsOrdR c k0 e0 ur ord j rco xs (Succ k) xs0 kos0 es0
substPushXsOrdR c k0 e0 ur (TagPrim : ord) j rco xs k xs0 kos0 es0 = substPushXsOrdR c k0 e0 ur ord j rco xs (Succ k) xs0 kos0 es0

-- | A shift moves into the tagged fields of a representationally pushed constructor.
shiftPushEsOrdR ::
    foreach (c :: Nat) (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    shiftEs c (pushEsOrdR ord j rco xs k kos es kos0 es0) :~: pushEsOrdR ord j (shiftRCo c rco) (shiftTys c xs) k (shiftRArgs c kos) (shiftEs c es) (shiftRArgs c kos0) (shiftEs c es0)
shiftPushEsOrdR _ [] _ _ _ _ _ _ _ _ = Refl
shiftPushEsOrdR c (TagTy : ord) j rco xs k kos es kos0 es0 = case shiftPushEsOrdR c ord j rco xs k kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrdR c (TagTyK : ord) j rco xs k kos es kos0 es0 = case shiftPushEsOrdR c ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrdR c (TagTyArr : ord) j rco xs k kos es kos0 es0 = case shiftPushEsOrdR c ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrdR c (TagCo : ord) j rco xs k (_ : kos) es kos0 es0 = case shiftPushEsOrdR c ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrdR c (TagCo : ord) j rco xs k [] es kos0 es0 = case shiftPushEsOrdR c ord j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
shiftPushEsOrdR c (TagTm : ord) j rco xs k kos (_ : es) kos0 es0 = case shiftPushEsOrdR c ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrdR c (TagPrim : ord) j rco xs k kos (_ : es) kos0 es0 = case shiftPushEsOrdR c ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrdR c (TagTm : ord) j rco xs k kos [] kos0 es0 = case shiftPushEsOrdR c ord j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
shiftPushEsOrdR c (TagPrim : ord) j rco xs k kos [] kos0 es0 = case shiftPushEsOrdR c ord j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | A substitution moves into the tagged fields of a representationally pushed constructor.
substPushEsOrdR ::
    foreach (c :: Nat) (s :: Repl) (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    substEs c s (pushEsOrdR ord j rco xs k kos es kos0 es0) :~: pushEsOrdR ord j (substRCo c s rco) (substTys c s xs) k (substRArgs c s kos) (substEs c s es) (substRArgs c s kos0) (substEs c s es0)
substPushEsOrdR _ _ [] _ _ _ _ _ _ _ _ = Refl
substPushEsOrdR c s (TagTy : ord) j rco xs k kos es kos0 es0 = case substPushEsOrdR c s ord j rco xs k kos es kos0 es0 of
    Refl -> Refl
substPushEsOrdR c s (TagTyK : ord) j rco xs k kos es kos0 es0 = case substPushEsOrdR c s ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushEsOrdR c s (TagTyArr : ord) j rco xs k kos es kos0 es0 = case substPushEsOrdR c s ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushEsOrdR c s (TagCo : ord) j rco xs k (_ : kos) es kos0 es0 = case substPushEsOrdR c s ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
substPushEsOrdR c s (TagCo : ord) j rco xs k [] es kos0 es0 = case substPushEsOrdR c s ord j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
substPushEsOrdR c s (TagTm : ord) j rco xs k kos (_ : es) kos0 es0 = case substPushEsOrdR c s ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushEsOrdR c s (TagPrim : ord) j rco xs k kos (_ : es) kos0 es0 = case substPushEsOrdR c s ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushEsOrdR c s (TagTm : ord) j rco xs k kos [] kos0 es0 = case substPushEsOrdR c s ord j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
substPushEsOrdR c s (TagPrim : ord) j rco xs k kos [] kos0 es0 = case substPushEsOrdR c s ord j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | A shift moves into the tagged equation coercions of a representationally pushed constructor.
shiftPushKosOrdR ::
    foreach (c :: Nat) (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    shiftRArgs c (pushKosOrdR ord j rco xs k kos es kos0 es0) :~: pushKosOrdR ord j (shiftRCo c rco) (shiftTys c xs) k (shiftRArgs c kos) (shiftEs c es) (shiftRArgs c kos0) (shiftEs c es0)
shiftPushKosOrdR _ [] _ _ _ _ _ _ _ _ = Refl
shiftPushKosOrdR c (TagTy : ord) j rco xs k kos es kos0 es0 = case shiftPushKosOrdR c ord j rco xs k kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagTyK : ord) j rco xs k kos es kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagTyArr : ord) j rco xs k kos es kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagCo : ord) j rco xs k (RANom _ : kos) es kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagCo : ord) j rco xs k (RARep _ : kos) es kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagCo : ord) j rco xs k (RAPhant _ _ : kos) es kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagCo : ord) j rco xs k (RASizeOrd _ : kos) es kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagCo : ord) j rco xs k (RASizeSub _ : kos) es kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagCo : ord) j rco xs k [] es kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagTm : ord) j rco xs k kos (_ : es) kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagPrim : ord) j rco xs k kos (_ : es) kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagTm : ord) j rco xs k kos [] kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagPrim : ord) j rco xs k kos [] kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | A substitution moves into the tagged equation coercions of a representationally pushed constructor.
substPushKosOrdR ::
    foreach (c :: Nat) (s :: Repl) (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    substRArgs c s (pushKosOrdR ord j rco xs k kos es kos0 es0) :~: pushKosOrdR ord j (substRCo c s rco) (substTys c s xs) k (substRArgs c s kos) (substEs c s es) (substRArgs c s kos0) (substEs c s es0)
substPushKosOrdR _ _ [] _ _ _ _ _ _ _ _ = Refl
substPushKosOrdR c s (TagTy : ord) j rco xs k kos es kos0 es0 = case substPushKosOrdR c s ord j rco xs k kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagTyK : ord) j rco xs k kos es kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagTyArr : ord) j rco xs k kos es kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagCo : ord) j rco xs k (RANom _ : kos) es kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagCo : ord) j rco xs k (RARep _ : kos) es kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagCo : ord) j rco xs k (RAPhant _ _ : kos) es kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagCo : ord) j rco xs k (RASizeOrd _ : kos) es kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagCo : ord) j rco xs k (RASizeSub _ : kos) es kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagCo : ord) j rco xs k [] es kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagTm : ord) j rco xs k kos (_ : es) kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagPrim : ord) j rco xs k kos (_ : es) kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagTm : ord) j rco xs k kos [] kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagPrim : ord) j rco xs k kos [] kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | The tagged application at the tags of a telescope is its application.
applyOrdSlotOrder ::
    foreach (slots :: List Slot) (f :: Expr) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    applyOrd (slotOrder slots) f xs kos es :~: applySlots slots f xs kos es
applyOrdSlotOrder [] _ _ _ _ = Refl
applyOrdSlotOrder (SEx (KTy KClassSort h) : slots) f (x : xs) kos es = case isLiftedTypeHead h of
    True -> applyOrdSlotOrder slots (ETApp f x) xs kos es
    False -> applyOrdSlotOrder slots (ETApp f x) xs kos es
applyOrdSlotOrder (SEx (KTy KClassSort h) : _) _ [] _ _ = case isLiftedTypeHead h of
    True -> Refl
    False -> Refl
applyOrdSlotOrder (SEx (KTy (KClassVal _) _) : slots) f (x : xs) kos es = applyOrdSlotOrder slots (ETApp f x) xs kos es
applyOrdSlotOrder (SEx (KTy (KClassVal _) _) : _) _ [] _ _ = Refl
applyOrdSlotOrder (SEx (KFun _ _ _) : slots) f (x : xs) kos es = applyOrdSlotOrder slots (ETApp f x) xs kos es
applyOrdSlotOrder (SEx (KFun _ _ _) : _) _ [] _ _ = Refl
applyOrdSlotOrder (SEx (KCoFun _ _ _) : slots) f (x : xs) kos es = applyOrdSlotOrder slots (ETApp f x) xs kos es
applyOrdSlotOrder (SEx (KCoFun _ _ _) : _) _ [] _ _ = Refl
applyOrdSlotOrder (SEq _ _ _ : slots) f xs (k : kos) es = applyOrdSlotOrder slots (applyEvidence f k) xs kos es
applyOrdSlotOrder (SEqR _ : slots) f xs (k : kos) es = applyOrdSlotOrder slots (applyEvidence f k) xs kos es
applyOrdSlotOrder (SSizeOrd _ _ _ _ : slots) f xs (k : kos) es = applyOrdSlotOrder slots (applyEvidence f k) xs kos es
applyOrdSlotOrder (SEq _ _ _ : _) _ _ [] _ = Refl
applyOrdSlotOrder (SEqR _ : _) _ _ [] _ = Refl
applyOrdSlotOrder (SSizeOrd _ _ _ _ : _) _ _ [] _ = Refl
applyOrdSlotOrder (SField _ _ : slots) f xs kos (e : es) = applyOrdSlotOrder slots (EApp f e) xs kos es
applyOrdSlotOrder (SPrimField _ : slots) f xs kos (e : es) = applyOrdSlotOrder slots (EApp f (ELam ModeP TMultMany TMatchability (shiftE Zero e))) xs kos es
applyOrdSlotOrder (SField _ _ : _) _ _ _ [] = Refl
applyOrdSlotOrder (SPrimField _ : _) _ _ _ [] = Refl

-- | The application at an all-fields telescope is the application to its fields.
applySlotsFields ::
    foreach (slots :: List Slot) (f :: Expr) (es :: List Expr) ->
    FieldsOf slots mpis fs ->
    SlotsOk sig g slots [] [] es env ->
    applySlots slots f [] [] es :~: applyArgs f es
applySlotsFields [] _ [] FieldsOfNil SlotsNil = Refl
applySlotsFields (SField _ _ : slots) f (e : es) (FieldsOfCons fs) (SlotsField _ _ rest) = applySlotsFields slots (EApp f e) es fs rest

-- | The tagged representationally pushed existentials at the tags of a telescope are its pushed existentials.
pushXsOrdRSlotOrder ::
    foreach (slots :: List Slot) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (xs0 :: List Ty) (kos0 :: List RArg) (es0 :: List Expr) ->
    pushXsOrdR (slotOrder slots) j rco xs k xs0 kos0 es0 :~: pushXsR slots j rco xs k xs0 kos0 es0
pushXsOrdRSlotOrder [] _ _ _ _ _ _ _ = Refl
pushXsOrdRSlotOrder (SEx (KTy KClassSort h) : slots) j rco (_ : xs) k xs0 kos0 es0 = case isLiftedTypeHead h of
    True -> case pushXsOrdRSlotOrder slots j rco xs k xs0 kos0 es0 of Refl -> Refl
    False -> case pushXsOrdRSlotOrder slots j rco xs (Succ k) xs0 kos0 es0 of Refl -> Refl
pushXsOrdRSlotOrder (SEx (KTy KClassSort h) : slots) j rco [] k xs0 kos0 es0 = case isLiftedTypeHead h of
    True -> pushXsOrdRSlotOrder slots j rco [] k xs0 kos0 es0
    False -> pushXsOrdRSlotOrder slots j rco [] (Succ k) xs0 kos0 es0
pushXsOrdRSlotOrder (SEx (KTy (KClassVal _) _) : slots) j rco (_ : xs) k xs0 kos0 es0 = case pushXsOrdRSlotOrder slots j rco xs (Succ k) xs0 kos0 es0 of
    Refl -> Refl
pushXsOrdRSlotOrder (SEx (KTy (KClassVal _) _) : slots) j rco [] k xs0 kos0 es0 = pushXsOrdRSlotOrder slots j rco [] (Succ k) xs0 kos0 es0
pushXsOrdRSlotOrder (SEx (KFun _ _ _) : slots) j rco (_ : xs) k xs0 kos0 es0 = case pushXsOrdRSlotOrder slots j rco xs (Succ k) xs0 kos0 es0 of
    Refl -> Refl
pushXsOrdRSlotOrder (SEx (KFun _ _ _) : slots) j rco [] k xs0 kos0 es0 = pushXsOrdRSlotOrder slots j rco [] (Succ k) xs0 kos0 es0
pushXsOrdRSlotOrder (SEx (KCoFun _ _ _) : slots) j rco (_ : xs) k xs0 kos0 es0 = case pushXsOrdRSlotOrder slots j rco xs (Succ k) xs0 kos0 es0 of
    Refl -> Refl
pushXsOrdRSlotOrder (SEx (KCoFun _ _ _) : slots) j rco [] k xs0 kos0 es0 = pushXsOrdRSlotOrder slots j rco [] (Succ k) xs0 kos0 es0
pushXsOrdRSlotOrder (SEq _ _ _ : slots) j rco xs k xs0 kos0 es0 = pushXsOrdRSlotOrder slots j rco xs (Succ (Succ k)) xs0 kos0 es0
pushXsOrdRSlotOrder (SEqR _ : slots) j rco xs k xs0 kos0 es0 = pushXsOrdRSlotOrder slots j rco xs (Succ (Succ k)) xs0 kos0 es0
pushXsOrdRSlotOrder (SSizeOrd _ _ _ _ : slots) j rco xs k xs0 kos0 es0 = pushXsOrdRSlotOrder slots j rco xs (Succ (Succ k)) xs0 kos0 es0
pushXsOrdRSlotOrder (SField _ _ : slots) j rco xs k xs0 kos0 es0 = pushXsOrdRSlotOrder slots j rco xs (Succ k) xs0 kos0 es0
pushXsOrdRSlotOrder (SPrimField _ : slots) j rco xs k xs0 kos0 es0 = pushXsOrdRSlotOrder slots j rco xs (Succ k) xs0 kos0 es0

-- | The tagged representationally pushed coercions at the tags of a telescope are its pushed coercions.
pushKosOrdRSlotOrder ::
    foreach (slots :: List Slot) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    pushKosOrdR (slotOrder slots) j rco xs k kos es kos0 es0 :~: pushKosR slots j rco xs k kos es kos0 es0
pushKosOrdRSlotOrder [] _ _ _ _ _ _ _ _ = Refl
pushKosOrdRSlotOrder (SEx (KTy KClassSort h) : slots) j rco xs k kos es kos0 es0 = case isLiftedTypeHead h of
    True -> pushKosOrdRSlotOrder slots j rco xs k kos es kos0 es0
    False -> pushKosOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0
pushKosOrdRSlotOrder (SEx (KTy (KClassVal _) _) : slots) j rco xs k kos es kos0 es0 = pushKosOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0
pushKosOrdRSlotOrder (SEx (KFun _ _ _) : slots) j rco xs k kos es kos0 es0 = pushKosOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0
pushKosOrdRSlotOrder (SEx (KCoFun _ _ _) : slots) j rco xs k kos es kos0 es0 = pushKosOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0
pushKosOrdRSlotOrder (SEq _ _ _ : slots) j rco xs k (_ : kos) es kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SEqR _ : slots) j rco xs k (_ : kos) es kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SSizeOrd _ _ _ _ : slots) j rco xs k (_ : kos) es kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SEq _ _ _ : slots) j rco xs k [] es kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SEqR _ : slots) j rco xs k [] es kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SSizeOrd _ _ _ _ : slots) j rco xs k [] es kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SField _ _ : slots) j rco xs k kos (_ : es) kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SPrimField _ : slots) j rco xs k kos (_ : es) kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SField _ _ : slots) j rco xs k kos [] kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SPrimField _ : slots) j rco xs k kos [] kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | The tagged representationally pushed fields at the tags of a telescope are its pushed fields.
pushEsOrdRSlotOrder ::
    foreach (slots :: List Slot) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    pushEsOrdR (slotOrder slots) j rco xs k kos es kos0 es0 :~: pushEsR slots j rco xs k kos es kos0 es0
pushEsOrdRSlotOrder [] _ _ _ _ _ _ _ _ = Refl
pushEsOrdRSlotOrder (SEx (KTy KClassSort h) : slots) j rco xs k kos es kos0 es0 = case isLiftedTypeHead h of
    True -> pushEsOrdRSlotOrder slots j rco xs k kos es kos0 es0
    False -> pushEsOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0
pushEsOrdRSlotOrder (SEx (KTy (KClassVal _) _) : slots) j rco xs k kos es kos0 es0 = pushEsOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0
pushEsOrdRSlotOrder (SEx (KFun _ _ _) : slots) j rco xs k kos es kos0 es0 = pushEsOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0
pushEsOrdRSlotOrder (SEx (KCoFun _ _ _) : slots) j rco xs k kos es kos0 es0 = pushEsOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0
pushEsOrdRSlotOrder (SEq _ _ _ : slots) j rco xs k (_ : kos) es kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SEqR _ : slots) j rco xs k (_ : kos) es kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SSizeOrd _ _ _ _ : slots) j rco xs k (_ : kos) es kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SEq _ _ _ : slots) j rco xs k [] es kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SEqR _ : slots) j rco xs k [] es kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SSizeOrd _ _ _ _ : slots) j rco xs k [] es kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SField _ _ : slots) j rco xs k kos (_ : es) kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SPrimField _ : slots) j rco xs k kos (_ : es) kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SField _ _ : slots) j rco xs k kos [] kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SPrimField _ : slots) j rco xs k kos [] kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | A shift moves into 'revAppendTys'.
shiftRevAppendTys ::
    foreach (c :: Nat) (us :: List Ty) (acc :: List Ty) ->
    shiftTys c (revAppendTys us acc) :~: revAppendTys (shiftTys c us) (shiftTys c acc)
shiftRevAppendTys _ [] _ = Refl
shiftRevAppendTys c (u : us) acc = shiftRevAppendTys c us (u : acc)

-- | A shift moves into 'revTys'.
shiftRevTys :: foreach (c :: Nat) (ts :: List Ty) -> shiftTys c (revTys ts) :~: revTys (shiftTys c ts)
shiftRevTys c ts = shiftRevAppendTys c ts []

-- | A substitution moves into 'revAppendTys'.
substRevAppendTys ::
    foreach (c :: Nat) (s :: Repl) (us :: List Ty) (acc :: List Ty) ->
    substTys c s (revAppendTys us acc) :~: revAppendTys (substTys c s us) (substTys c s acc)
substRevAppendTys _ _ [] _ = Refl
substRevAppendTys c s (u : us) acc = substRevAppendTys c s us (u : acc)

-- | A substitution moves into 'revTys'.
substRevTys :: foreach (c :: Nat) (s :: Repl) (ts :: List Ty) -> substTys c s (revTys ts) :~: revTys (substTys c s ts)
substRevTys c s ts = substRevAppendTys c s ts []

-- | A shift moves into 'revAppendRArgs'.
shiftRevAppendRArgs ::
    foreach (c :: Nat) (ks :: List RArg) (acc :: List RArg) ->
    shiftRArgs c (revAppendRArgs ks acc) :~: revAppendRArgs (shiftRArgs c ks) (shiftRArgs c acc)
shiftRevAppendRArgs _ [] _ = Refl
shiftRevAppendRArgs c (k : ks) acc = shiftRevAppendRArgs c ks (k : acc)

-- | A shift moves into 'revRArgs'.
shiftRevRArgs :: foreach (c :: Nat) (ks :: List RArg) -> shiftRArgs c (revRArgs ks) :~: revRArgs (shiftRArgs c ks)
shiftRevRArgs c ks = shiftRevAppendRArgs c ks []

-- | A substitution moves into 'revAppendRArgs'.
substRevAppendRArgs ::
    foreach (c :: Nat) (s :: Repl) (ks :: List RArg) (acc :: List RArg) ->
    substRArgs c s (revAppendRArgs ks acc) :~: revAppendRArgs (substRArgs c s ks) (substRArgs c s acc)
substRevAppendRArgs _ _ [] _ = Refl
substRevAppendRArgs c s (k : ks) acc = substRevAppendRArgs c s ks (k : acc)

-- | A substitution moves into 'revRArgs'.
substRevRArgs :: foreach (c :: Nat) (s :: Repl) (ks :: List RArg) -> substRArgs c s (revRArgs ks) :~: revRArgs (substRArgs c s ks)
substRevRArgs c s ks = substRevAppendRArgs c s ks []

-- | A shift moves into 'revAppendEs'.
shiftRevAppendEs ::
    foreach (c :: Nat) (es :: List Expr) (acc :: List Expr) ->
    shiftEs c (revAppendEs es acc) :~: revAppendEs (shiftEs c es) (shiftEs c acc)
shiftRevAppendEs _ [] _ = Refl
shiftRevAppendEs c (e : es) acc = shiftRevAppendEs c es (e : acc)

-- | A shift moves into 'revEs'.
shiftRevEs :: foreach (c :: Nat) (es :: List Expr) -> shiftEs c (revEs es) :~: revEs (shiftEs c es)
shiftRevEs c es = shiftRevAppendEs c es []

-- | A substitution moves into 'revAppendEs'.
substRevAppendEs ::
    foreach (c :: Nat) (s :: Repl) (es :: List Expr) (acc :: List Expr) ->
    substEs c s (revAppendEs es acc) :~: revAppendEs (substEs c s es) (substEs c s acc)
substRevAppendEs _ _ [] _ = Refl
substRevAppendEs c s (e : es) acc = substRevAppendEs c s es (e : acc)

-- | A substitution moves into 'revEs'.
substRevEs :: foreach (c :: Nat) (s :: Repl) (es :: List Expr) -> substEs c s (revEs es) :~: revEs (substEs c s es)
substRevEs c s es = substRevAppendEs c s es []

-- | A lookup moves into a shifted list.
lookupShiftE :: foreach (c :: Nat) -> Lookup xs i x -> Lookup (shiftEs c xs) i (shiftE c x)
lookupShiftE _ LHere = LHere
lookupShiftE c (LThere l) = LThere (lookupShiftE c l)

-- | A lookup moves into a substituted list.
lookupSubstE :: foreach (c :: Nat) (s :: Repl) -> Lookup xs i x -> Lookup (substEs c s xs) i (substE c s x)
lookupSubstE _ _ LHere = LHere
lookupSubstE c s (LThere l) = LThere (lookupSubstE c s l)

-- | A lookup moves into a shifted list of types.
lookupShiftTy :: foreach (c :: Nat) -> Lookup xs i x -> Lookup (shiftTys c xs) i (shiftTy c x)
lookupShiftTy _ LHere = LHere
lookupShiftTy c (LThere l) = LThere (lookupShiftTy c l)

-- | A lookup moves into a substituted list of types.
lookupSubstTy :: foreach (c :: Nat) (s :: Repl) -> Lookup xs i x -> Lookup (substTys c s xs) i (substTy c s x)
lookupSubstTy _ _ LHere = LHere
lookupSubstTy c s (LThere l) = LThere (lookupSubstTy c s l)

-- | Shifting commutes with 'utupleAltHead'.
shiftUTupleAltHead :: foreach (c :: Nat) (reps :: List Ty) (hr :: Ty) -> shiftTy c (utupleAltHead reps hr) :~: utupleAltHead (shiftTys c reps) (shiftTy c hr)
shiftUTupleAltHead _ [] _ = Refl
shiftUTupleAltHead _ (_ : _) _ = Refl

-- | Substitution commutes with 'utupleAltHead'.
substUTupleAltHead :: foreach (c :: Nat) (s :: Repl) (reps :: List Ty) (hr :: Ty) -> substTy c s (utupleAltHead reps hr) :~: utupleAltHead (substTys c s reps) (substTy c s hr)
substUTupleAltHead _ _ [] _ = Refl
substUTupleAltHead _ _ (_ : _) _ = Refl

-- | Shifting commutes with 'utupleAltTy'.
shiftUTupleAltTy ::
    foreach (c :: Nat) (reps :: List Ty) (ts :: List Ty) (hr :: Ty) (r :: Ty) ->
    shiftTy c (utupleAltTy reps ts hr r) :~: utupleAltTy (shiftTys c reps) (shiftTys c ts) (shiftTy c hr) (shiftTy c r)
shiftUTupleAltTy _ [] [] _ _ = Refl
shiftUTupleAltTy _ [] (_ : _) _ _ = Refl
shiftUTupleAltTy _ (_ : _) [] _ _ = Refl
shiftUTupleAltTy c (_ : reps) (_ : ts) hr r = case shiftUTupleAltHead c reps hr of
    Refl -> case shiftUTupleAltTy c reps ts hr r of Refl -> Refl

-- | Substitution commutes with 'utupleAltTy'.
substUTupleAltTy ::
    foreach (c :: Nat) (s :: Repl) (reps :: List Ty) (ts :: List Ty) (hr :: Ty) (r :: Ty) ->
    substTy c s (utupleAltTy reps ts hr r) :~: utupleAltTy (substTys c s reps) (substTys c s ts) (substTy c s hr) (substTy c s r)
substUTupleAltTy _ _ [] [] _ _ = Refl
substUTupleAltTy _ _ [] (_ : _) _ _ = Refl
substUTupleAltTy _ _ (_ : _) [] _ _ = Refl
substUTupleAltTy c s (_ : reps) (_ : ts) hr r = case substUTupleAltHead c s reps hr of
    Refl -> case substUTupleAltTy c s reps ts hr r of Refl -> Refl

-- | Shifting commutes with 'castUTupleElems'.
shiftCastUTupleElems ::
    foreach (c :: Nat) (i :: Nat) (rco :: RCo) (es :: List Expr) ->
    shiftEs c (castUTupleElems i rco es) :~: castUTupleElems i (shiftRCo c rco) (shiftEs c es)
shiftCastUTupleElems _ _ _ [] = Refl
shiftCastUTupleElems c i rco (_ : es) = case shiftCastUTupleElems c (Succ i) rco es of Refl -> Refl

-- | Substitution commutes with 'castUTupleElems'.
substCastUTupleElems ::
    foreach (c :: Nat) (s :: Repl) (i :: Nat) (rco :: RCo) (es :: List Expr) ->
    substEs c s (castUTupleElems i rco es) :~: castUTupleElems i (substRCo c s rco) (substEs c s es)
substCastUTupleElems _ _ _ _ [] = Refl
substCastUTupleElems c s i rco (_ : es) = case substCastUTupleElems c s (Succ i) rco es of Refl -> Refl

-- | Shifting commutes with the right-hand body cast of 'CoAllD' and 'RCoAllD'.
shiftAllDRightStep ::
    foreach (c :: Nat) (k1 :: Kind) (kco :: KCo) (b2 :: Ty) ->
    shiftTy (Succ c) (instTy (shiftTy (Succ Zero) b2) (castKindVar k1 kco))
        :~: instTy (shiftTy (Succ Zero) (shiftTy (Succ c) b2)) (castKindVar (shiftKind c k1) (shiftKCo c kco))
shiftAllDRightStep c k1 kco b2 =
    case shiftInstTy Zero (Succ c) LEZero (typeRepl (castKindVar k1 kco)) (shiftTy (Succ Zero) b2) of
        Refl -> case shiftCastKindVarRepl c k1 kco of
            Refl -> case shiftShiftTy (LESucc LEZero :: LE (Succ Zero) (Succ c)) b2 of
                Refl -> Refl

-- | Shifting commutes with the right-hand body adjustment of 'CoAllD' and 'RCoAllD'.
shiftAllDRight ::
    foreach (c :: Nat) (k1 :: Kind) (kco :: KCo) (b2 :: Ty) ->
    shiftTy (Succ c) (adjustAllBody k1 kco b2)
        :~: adjustAllBody (shiftKind c k1) (shiftKCo c kco) (shiftTy (Succ c) b2)
shiftAllDRight _ _ (KCoRefl _) _ = Refl
shiftAllDRight c k1 kco@(KCoSym _) b2 = shiftAllDRightStep c k1 kco b2
shiftAllDRight c k1 kco@(KCoTrans _ _) b2 = shiftAllDRightStep c k1 kco b2
shiftAllDRight c k1 kco@(KCoTy _) b2 = shiftAllDRightStep c k1 kco b2
shiftAllDRight c k1 kco@(KCoFunK _ _ _) b2 = shiftAllDRightStep c k1 kco b2
shiftAllDRight c k1 kco@(KCoCoFun _ _ _) b2 = shiftAllDRightStep c k1 kco b2
shiftAllDRight c k1 kco@(KCoAllDom _) b2 = shiftAllDRightStep c k1 kco b2
shiftAllDRight c k1 kco@(KCoKind _) b2 = shiftAllDRightStep c k1 kco b2

substAllDRightStep ::
    foreach (c :: Nat) (s :: Repl) (k1 :: Kind) (kco :: KCo) (b2 :: Ty) ->
    substTy (Succ c) (shiftRepl Zero s) (instTy (shiftTy (Succ Zero) b2) (castKindVar k1 kco))
        :~: instTy (shiftTy (Succ Zero) (substTy (Succ c) (shiftRepl Zero s) b2)) (castKindVar (substKind c s k1) (substKCo c s kco))
substAllDRightStep c s k1 kco b2 =
    case substSubstTy Zero (Succ c) LEZero (shiftRepl Zero s) (typeRepl (castKindVar k1 kco)) (shiftTy (Succ Zero) b2) of
        Refl -> case substCastKindVarRepl c s k1 kco of
            Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) s of
                Refl -> case shiftSubstTy (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero s) b2 of
                    Refl -> Refl

-- | Substitution commutes with the right-hand body adjustment of 'CoAllD' and 'RCoAllD'.
substAllDRight ::
    foreach (c :: Nat) (s :: Repl) (k1 :: Kind) (kco :: KCo) (b2 :: Ty) ->
    substTy (Succ c) (shiftRepl Zero s) (adjustAllBody k1 kco b2)
        :~: adjustAllBody (substKind c s k1) (substKCo c s kco) (substTy (Succ c) (shiftRepl Zero s) b2)
substAllDRight _ _ _ (KCoRefl _) _ = Refl
substAllDRight c s k1 kco@(KCoSym _) b2 = substAllDRightStep c s k1 kco b2
substAllDRight c s k1 kco@(KCoTrans _ _) b2 = substAllDRightStep c s k1 kco b2
substAllDRight c s k1 kco@(KCoTy _) b2 = substAllDRightStep c s k1 kco b2
substAllDRight c s k1 kco@(KCoFunK _ _ _) b2 = substAllDRightStep c s k1 kco b2
substAllDRight c s k1 kco@(KCoCoFun _ _ _) b2 = substAllDRightStep c s k1 kco b2
substAllDRight c s k1 kco@(KCoAllDom _) b2 = substAllDRightStep c s k1 kco b2
substAllDRight c s k1 kco@(KCoKind _) b2 = substAllDRightStep c s k1 kco b2

shiftKFunRightStep ::
    foreach (c :: Nat) (k1 :: Kind) (kco :: KCo) (k2b :: Kind) ->
    shiftKind (Succ c) (instKind (shiftKind (Succ Zero) k2b) (castKindVar k1 kco))
        :~: instKind (shiftKind (Succ Zero) (shiftKind (Succ c) k2b)) (castKindVar (shiftKind c k1) (shiftKCo c kco))
shiftKFunRightStep c k1 kco k2b =
    case shiftInstK Zero (Succ c) LEZero (typeRepl (castKindVar k1 kco)) (shiftKind (Succ Zero) k2b) of
        Refl -> case shiftCastKindVarRepl c k1 kco of
            Refl -> case shiftShiftK (LESucc LEZero :: LE (Succ Zero) (Succ c)) k2b of
                Refl -> Refl

-- | Shifting commutes with the right-hand codomain kind adjustment of 'KCoFun'.
shiftKFunRight ::
    foreach (c :: Nat) (k1 :: Kind) (kco :: KCo) (k2b :: Kind) ->
    shiftKind (Succ c) (adjustFunBody k1 kco k2b)
        :~: adjustFunBody (shiftKind c k1) (shiftKCo c kco) (shiftKind (Succ c) k2b)
shiftKFunRight _ _ (KCoRefl _) _ = Refl
shiftKFunRight c k1 kco@(KCoSym _) k2b = shiftKFunRightStep c k1 kco k2b
shiftKFunRight c k1 kco@(KCoTrans _ _) k2b = shiftKFunRightStep c k1 kco k2b
shiftKFunRight c k1 kco@(KCoTy _) k2b = shiftKFunRightStep c k1 kco k2b
shiftKFunRight c k1 kco@(KCoFunK _ _ _) k2b = shiftKFunRightStep c k1 kco k2b
shiftKFunRight c k1 kco@(KCoCoFun _ _ _) k2b = shiftKFunRightStep c k1 kco k2b
shiftKFunRight c k1 kco@(KCoAllDom _) k2b = shiftKFunRightStep c k1 kco k2b
shiftKFunRight c k1 kco@(KCoKind _) k2b = shiftKFunRightStep c k1 kco k2b

substKFunRightStep ::
    foreach (c :: Nat) (s :: Repl) (k1 :: Kind) (kco :: KCo) (k2b :: Kind) ->
    substKind (Succ c) (shiftRepl Zero s) (instKind (shiftKind (Succ Zero) k2b) (castKindVar k1 kco))
        :~: instKind (shiftKind (Succ Zero) (substKind (Succ c) (shiftRepl Zero s) k2b)) (castKindVar (substKind c s k1) (substKCo c s kco))
substKFunRightStep c s k1 kco k2b =
    case substSubstK Zero (Succ c) LEZero (shiftRepl Zero s) (typeRepl (castKindVar k1 kco)) (shiftKind (Succ Zero) k2b) of
        Refl -> case substCastKindVarRepl c s k1 kco of
            Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) s of
                Refl -> case shiftSubstK (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero s) k2b of
                    Refl -> Refl

-- | Substitution commutes with the right-hand codomain kind adjustment of 'KCoFun'.
substKFunRight ::
    foreach (c :: Nat) (s :: Repl) (k1 :: Kind) (kco :: KCo) (k2b :: Kind) ->
    substKind (Succ c) (shiftRepl Zero s) (adjustFunBody k1 kco k2b)
        :~: adjustFunBody (substKind c s k1) (substKCo c s kco) (substKind (Succ c) (shiftRepl Zero s) k2b)
substKFunRight _ _ _ (KCoRefl _) _ = Refl
substKFunRight c s k1 kco@(KCoSym _) k2b = substKFunRightStep c s k1 kco k2b
substKFunRight c s k1 kco@(KCoTrans _ _) k2b = substKFunRightStep c s k1 kco k2b
substKFunRight c s k1 kco@(KCoTy _) k2b = substKFunRightStep c s k1 kco k2b
substKFunRight c s k1 kco@(KCoFunK _ _ _) k2b = substKFunRightStep c s k1 kco k2b
substKFunRight c s k1 kco@(KCoCoFun _ _ _) k2b = substKFunRightStep c s k1 kco k2b
substKFunRight c s k1 kco@(KCoAllDom _) k2b = substKFunRightStep c s k1 kco k2b
substKFunRight c s k1 kco@(KCoKind _) k2b = substKFunRightStep c s k1 kco k2b

-- | Shifting commutes with the right-hand codomain kind coercion substitution of 'KCoCoFun'.
shiftKCoFunRight ::
    foreach (c :: Nat) (e1 :: Co) (e2 :: Co) (kb2 :: Kind) ->
    shiftKind (Succ c) (instKindCo (shiftKind (Succ Zero) kb2) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))))
        :~: instKindCo
                (shiftKind (Succ Zero) (shiftKind (Succ c) kb2))
                (CoTrans (CoTrans (shiftCo Zero (shiftCo c e1)) (CoVar Zero)) (CoSym (shiftCo Zero (shiftCo c e2))))
shiftKCoFunRight c e1 e2 kb2 =
    case shiftInstK Zero (Succ c) LEZero (coerRepl (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2)))) (shiftKind (Succ Zero) kb2) of
        Refl -> case shiftShiftCo (LEZero :: LE Zero c) e1 of
            Refl -> case shiftShiftCo (LEZero :: LE Zero c) e2 of
                Refl -> case shiftShiftK (LESucc LEZero :: LE (Succ Zero) (Succ c)) kb2 of
                    Refl -> Refl

-- | Substitution commutes with the right-hand codomain kind coercion substitution of 'KCoCoFun'.
substKCoFunRight ::
    foreach (c :: Nat) (s :: Repl) (e1 :: Co) (e2 :: Co) (kb2 :: Kind) ->
    substKind (Succ c) (shiftRepl Zero s) (instKindCo (shiftKind (Succ Zero) kb2) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))))
        :~: instKindCo
                (shiftKind (Succ Zero) (substKind (Succ c) (shiftRepl Zero s) kb2))
                (CoTrans (CoTrans (shiftCo Zero (substCo c s e1)) (CoVar Zero)) (CoSym (shiftCo Zero (substCo c s e2))))
substKCoFunRight c s e1 e2 kb2 =
    case substSubstK
        Zero
        (Succ c)
        LEZero
        (shiftRepl Zero s)
        (coerRepl (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))))
        (shiftKind (Succ Zero) kb2) of
        Refl -> case shiftSubstCo Zero c LEZero s e1 of
            Refl -> case shiftSubstCo Zero c LEZero s e2 of
                Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) s of
                    Refl -> case shiftSubstK (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero s) kb2 of
                        Refl -> Refl

-- | Shifting commutes with the right-hand body cast of 'CoPiD'.
shiftPiDRight ::
    foreach (c :: Nat) (c1 :: Co) (b2 :: Ty) ->
    shiftTy (Succ c) (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1))))
        :~: instTm (shiftTy (Succ Zero) (shiftTy (Succ c) b2)) (ECast (EVar Zero) (CoSym (shiftCo Zero (shiftCo c c1))))
shiftPiDRight c c1 b2 =
    case shiftInstTy Zero (Succ c) LEZero (termRepl (ECast (EVar Zero) (CoSym (shiftCo Zero c1)))) (shiftTy (Succ Zero) b2) of
        Refl ->
            case shiftCohRepl (Succ c) (CoRefl unitBody) (ECast (EVar Zero) (CoSym (shiftCo Zero c1))) of
                Refl -> case shiftShiftCo (LEZero :: LE Zero c) c1 of
                    Refl -> case shiftShiftTy (LESucc LEZero :: LE (Succ Zero) (Succ c)) b2 of
                        Refl -> Refl

-- | Shifting commutes with the right-hand body cast of 'RCoPiD'.
shiftPiDRightR ::
    foreach (c :: Nat) (r1 :: RCo) (b2 :: Ty) ->
    shiftTy (Succ c) (instTm (shiftTy (Succ Zero) b2) (ECastR (EVar Zero) (RCoSym (shiftRCo Zero r1))))
        :~: instTm (shiftTy (Succ Zero) (shiftTy (Succ c) b2)) (ECastR (EVar Zero) (RCoSym (shiftRCo Zero (shiftRCo c r1))))
shiftPiDRightR c r1 b2 =
    case shiftInstTy Zero (Succ c) LEZero (termRepl (ECastR (EVar Zero) (RCoSym (shiftRCo Zero r1)))) (shiftTy (Succ Zero) b2) of
        Refl ->
            case shiftCohRepl (Succ c) (CoRefl unitBody) (ECastR (EVar Zero) (RCoSym (shiftRCo Zero r1))) of
                Refl -> case shiftShiftRCo (LEZero :: LE Zero c) r1 of
                    Refl -> case shiftShiftTy (LESucc LEZero :: LE (Succ Zero) (Succ c)) b2 of
                        Refl -> Refl

-- | Shifting commutes with the right-hand body coercion substitution of 'CoCoArr'.
shiftCoArrRight ::
    foreach (c :: Nat) (e1 :: Co) (e2 :: Co) (b2 :: Ty) ->
    shiftTy (Succ c) (instCo (shiftTy (Succ Zero) b2) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))))
        :~: instCo
                (shiftTy (Succ Zero) (shiftTy (Succ c) b2))
                (CoTrans (CoTrans (shiftCo Zero (shiftCo c e1)) (CoVar Zero)) (CoSym (shiftCo Zero (shiftCo c e2))))
shiftCoArrRight c e1 e2 b2 =
    case shiftInstTy Zero (Succ c) LEZero (coerRepl (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2)))) (shiftTy (Succ Zero) b2) of
        Refl -> case shiftShiftCo (LEZero :: LE Zero c) e1 of
            Refl -> case shiftShiftCo (LEZero :: LE Zero c) e2 of
                Refl -> case shiftShiftTy (LESucc LEZero :: LE (Succ Zero) (Succ c)) b2 of
                    Refl -> Refl

-- | Coherent substitution commutes with the right-hand body coercion substitution of 'CoCoArr'.
substCoArrRight ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (e1 :: Co) (e2 :: Co) (b2 :: Ty) ->
    substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) (instCo (shiftTy (Succ Zero) b2) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))))
        :~: instCo
                (shiftTy (Succ Zero) (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) b2))
                (CoTrans (CoTrans (shiftCo Zero (substCo c (cohEvidence k0 e0) e1)) (CoVar Zero)) (CoSym (shiftCo Zero (substCo c (cohEvidence k0 e0) e2))))
substCoArrRight c k0 e0 e1 e2 b2 =
    case substSubstTy
        Zero
        (Succ c)
        LEZero
        (shiftRepl Zero (cohEvidence k0 e0))
        (coerRepl (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))))
        (shiftTy (Succ Zero) b2) of
        Refl -> case shiftSubstCo Zero c LEZero (cohEvidence k0 e0) e1 of
            Refl -> case shiftSubstCo Zero c LEZero (cohEvidence k0 e0) e2 of
                Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) (cohEvidence k0 e0) of
                    Refl -> case shiftSubstTy (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (cohEvidence k0 e0)) b2 of
                        Refl -> Refl

-- | Coherent substitution commutes with the right-hand body cast of 'CoPiD'.
substPiDRight ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (c1 :: Co) (b2 :: Ty) ->
    substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1))))
        :~: instTm
                (shiftTy (Succ Zero) (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) b2))
                (ECast (EVar Zero) (CoSym (shiftCo Zero (substCo c (cohEvidence k0 e0) c1))))
substPiDRight c k0 e0 c1 b2 =
    case substSubstTy
        Zero
        (Succ c)
        LEZero
        (shiftRepl Zero (cohEvidence k0 e0))
        (termRepl (ECast (EVar Zero) (CoSym (shiftCo Zero c1))))
        (shiftTy (Succ Zero) b2) of
        Refl -> case shiftCohEvidence Zero k0 e0 of
            Refl ->
                case substCohRepl
                    (Succ c)
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    (CoRefl unitBody)
                    (ECast (EVar Zero) (CoSym (shiftCo Zero c1))) of
                    Refl -> case shiftSubstCo Zero c LEZero (cohEvidence k0 e0) c1 of
                        Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) (cohEvidence k0 e0) of
                            Refl -> case shiftSubstTy (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (cohEvidence k0 e0)) b2 of
                                Refl -> Refl

-- | Shifting commutes with 'adjustLamBody'.
shiftLamBody ::
    foreach (c :: Nat) (ca :: Co) (e :: Expr) ->
    shiftE (Succ c) (adjustLamBody ca e)
        :~: adjustLamBody (shiftCo c ca) (shiftE (Succ c) e)
shiftLamBody c ca e =
    case shiftInstE Zero (Succ c) LEZero (termRepl (ECast (EVar Zero) (CoSym (shiftCo Zero ca)))) (shiftE (Succ Zero) e) of
        Refl ->
            case shiftCohRepl (Succ c) (CoRefl unitBody) (ECast (EVar Zero) (CoSym (shiftCo Zero ca))) of
                Refl -> case shiftShiftCo (LEZero :: LE Zero c) ca of
                    Refl -> case shiftShiftE (LESucc LEZero :: LE (Succ Zero) (Succ c)) e of
                        Refl -> Refl

-- | Coherent substitution commutes with 'adjustLamBody'.
substLamBody ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (ca :: Co) (e :: Expr) ->
    substE (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) (adjustLamBody ca e)
        :~: adjustLamBody (substCo c (cohEvidence k0 e0) ca) (substE (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) e)
substLamBody c k0 e0 ca e =
    case substSubstE
        Zero
        (Succ c)
        LEZero
        (shiftRepl Zero (cohEvidence k0 e0))
        (termRepl (ECast (EVar Zero) (CoSym (shiftCo Zero ca))))
        (shiftE (Succ Zero) e) of
        Refl -> case shiftCohEvidence Zero k0 e0 of
            Refl ->
                case substCohRepl
                    (Succ c)
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    (CoRefl unitBody)
                    (ECast (EVar Zero) (CoSym (shiftCo Zero ca))) of
                    Refl -> case shiftSubstCo Zero c LEZero (cohEvidence k0 e0) ca of
                        Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) (cohEvidence k0 e0) of
                            Refl -> case shiftSubstE (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (cohEvidence k0 e0)) e of
                                Refl -> Refl

shiftTLamBodyStep ::
    foreach (c :: Nat) (k1 :: Kind) (kco :: KCo) (e :: Expr) ->
    shiftE (Succ c) (instTyE (shiftE (Succ Zero) e) (castKindVar k1 kco))
        :~: instTyE (shiftE (Succ Zero) (shiftE (Succ c) e)) (castKindVar (shiftKind c k1) (shiftKCo c kco))
shiftTLamBodyStep c k1 kco e =
    case shiftInstE Zero (Succ c) LEZero (typeRepl (castKindVar k1 kco)) (shiftE (Succ Zero) e) of
        Refl -> case shiftCastKindVarRepl c k1 kco of
            Refl -> case shiftShiftE (LESucc LEZero :: LE (Succ Zero) (Succ c)) e of
                Refl -> Refl

-- | Shifting commutes with 'adjustTLamBody'.
shiftTLamBody ::
    foreach (c :: Nat) (k1 :: Kind) (kco :: KCo) (e :: Expr) ->
    shiftE (Succ c) (adjustTLamBody k1 kco e)
        :~: adjustTLamBody (shiftKind c k1) (shiftKCo c kco) (shiftE (Succ c) e)
shiftTLamBody _ _ (KCoRefl _) _ = Refl
shiftTLamBody c k1 kco@(KCoSym _) e = shiftTLamBodyStep c k1 kco e
shiftTLamBody c k1 kco@(KCoTrans _ _) e = shiftTLamBodyStep c k1 kco e
shiftTLamBody c k1 kco@(KCoTy _) e = shiftTLamBodyStep c k1 kco e
shiftTLamBody c k1 kco@(KCoFunK _ _ _) e = shiftTLamBodyStep c k1 kco e
shiftTLamBody c k1 kco@(KCoCoFun _ _ _) e = shiftTLamBodyStep c k1 kco e
shiftTLamBody c k1 kco@(KCoAllDom _) e = shiftTLamBodyStep c k1 kco e
shiftTLamBody c k1 kco@(KCoKind _) e = shiftTLamBodyStep c k1 kco e

substTLamBodyStep ::
    foreach (c :: Nat) (s :: Repl) (k1 :: Kind) (kco :: KCo) (e :: Expr) ->
    substE (Succ c) (shiftRepl Zero s) (instTyE (shiftE (Succ Zero) e) (castKindVar k1 kco))
        :~: instTyE (shiftE (Succ Zero) (substE (Succ c) (shiftRepl Zero s) e)) (castKindVar (substKind c s k1) (substKCo c s kco))
substTLamBodyStep c s k1 kco e =
    case substSubstE Zero (Succ c) LEZero (shiftRepl Zero s) (typeRepl (castKindVar k1 kco)) (shiftE (Succ Zero) e) of
        Refl -> case substCastKindVarRepl c s k1 kco of
            Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) s of
                Refl -> case shiftSubstE (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero s) e of
                    Refl -> Refl

-- | Substitution commutes with 'adjustTLamBody'.
substTLamBody ::
    foreach (c :: Nat) (s :: Repl) (k1 :: Kind) (kco :: KCo) (e :: Expr) ->
    substE (Succ c) (shiftRepl Zero s) (adjustTLamBody k1 kco e)
        :~: adjustTLamBody (substKind c s k1) (substKCo c s kco) (substE (Succ c) (shiftRepl Zero s) e)
substTLamBody _ _ _ (KCoRefl _) _ = Refl
substTLamBody c s k1 kco@(KCoSym _) e = substTLamBodyStep c s k1 kco e
substTLamBody c s k1 kco@(KCoTrans _ _) e = substTLamBodyStep c s k1 kco e
substTLamBody c s k1 kco@(KCoTy _) e = substTLamBodyStep c s k1 kco e
substTLamBody c s k1 kco@(KCoFunK _ _ _) e = substTLamBodyStep c s k1 kco e
substTLamBody c s k1 kco@(KCoCoFun _ _ _) e = substTLamBodyStep c s k1 kco e
substTLamBody c s k1 kco@(KCoAllDom _) e = substTLamBodyStep c s k1 kco e
substTLamBody c s k1 kco@(KCoKind _) e = substTLamBodyStep c s k1 kco e

-- | Shifting commutes with 'adjustCoLamBody'.
shiftCoLamBody ::
    foreach (c :: Nat) (e1 :: Co) (e2 :: Co) (e :: Expr) ->
    shiftE (Succ c) (adjustCoLamBody e1 e2 e)
        :~: adjustCoLamBody (shiftCo c e1) (shiftCo c e2) (shiftE (Succ c) e)
shiftCoLamBody c e1 e2 e =
    case shiftInstE Zero (Succ c) LEZero (coerRepl (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2)))) (shiftE (Succ Zero) e) of
        Refl -> case shiftShiftCo (LEZero :: LE Zero c) e1 of
            Refl -> case shiftShiftCo (LEZero :: LE Zero c) e2 of
                Refl -> case shiftShiftE (LESucc LEZero :: LE (Succ Zero) (Succ c)) e of
                    Refl -> Refl

-- | Coherent substitution commutes with 'adjustCoLamBody'.
substCoLamBody ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (e1 :: Co) (e2 :: Co) (e :: Expr) ->
    substE (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) (adjustCoLamBody e1 e2 e)
        :~: adjustCoLamBody (substCo c (cohEvidence k0 e0) e1) (substCo c (cohEvidence k0 e0) e2) (substE (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) e)
substCoLamBody c k0 e0 e1 e2 e =
    case substSubstE
        Zero
        (Succ c)
        LEZero
        (shiftRepl Zero (cohEvidence k0 e0))
        (coerRepl (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))))
        (shiftE (Succ Zero) e) of
        Refl -> case shiftSubstCo Zero c LEZero (cohEvidence k0 e0) e1 of
            Refl -> case shiftSubstCo Zero c LEZero (cohEvidence k0 e0) e2 of
                Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) (cohEvidence k0 e0) of
                    Refl -> case shiftSubstE (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (cohEvidence k0 e0)) e of
                        Refl -> Refl

-- | Shifting commutes with 'adjustFixBody'.
shiftFixBody ::
    foreach (c :: Nat) (ca :: Co) (e :: Expr) ->
    shiftE (Succ c) (adjustFixBody ca e)
        :~: adjustFixBody (shiftCo c ca) (shiftE (Succ c) e)
shiftFixBody c ca e =
    case shiftLamBody c ca e of
        Refl -> case shiftShiftCo (LEZero :: LE Zero c) ca of
            Refl -> Refl

-- | Coherent substitution commutes with 'adjustFixBody'.
substFixBody ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (ca :: Co) (e :: Expr) ->
    substE (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) (adjustFixBody ca e)
        :~: adjustFixBody (substCo c (cohEvidence k0 e0) ca) (substE (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) e)
substFixBody c k0 e0 ca e =
    case substLamBody c k0 e0 ca e of
        Refl -> case shiftSubstCo Zero c LEZero (cohEvidence k0 e0) ca of
            Refl -> Refl

-- | Coherent substitution commutes with the right-hand body cast of 'RCoPiD'.
substPiDRightR ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (r1 :: RCo) (b2 :: Ty) ->
    substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) (instTm (shiftTy (Succ Zero) b2) (ECastR (EVar Zero) (RCoSym (shiftRCo Zero r1))))
        :~: instTm
                (shiftTy (Succ Zero) (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) b2))
                (ECastR (EVar Zero) (RCoSym (shiftRCo Zero (substRCo c (cohEvidence k0 e0) r1))))
substPiDRightR c k0 e0 r1 b2 =
    case substSubstTy
        Zero
        (Succ c)
        LEZero
        (shiftRepl Zero (cohEvidence k0 e0))
        (termRepl (ECastR (EVar Zero) (RCoSym (shiftRCo Zero r1))))
        (shiftTy (Succ Zero) b2) of
        Refl -> case shiftCohEvidence Zero k0 e0 of
            Refl ->
                case substCohRepl
                    (Succ c)
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    (CoRefl unitBody)
                    (ECastR (EVar Zero) (RCoSym (shiftRCo Zero r1))) of
                    Refl -> case shiftSubstRCo Zero c LEZero (cohEvidence k0 e0) r1 of
                        Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) (cohEvidence k0 e0) of
                            Refl -> case shiftSubstTy (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (cohEvidence k0 e0)) b2 of
                                Refl -> Refl

-- | A shift moves into the type of a call at the canonical expressions of types.
shiftCall ::
    foreach (c :: Nat) (f :: Expr) (ts :: List Ty) ->
    shiftTy c (reflect (applyArgs f (unreflects ts))) :~: reflect (applyArgs (shiftE c f) (unreflects (shiftTys c ts)))
shiftCall c f ts = case shiftReflect c (applyArgs f (unreflects ts)) of
    Refl -> case shiftApplyArgs c f (unreflects ts) of
        Refl -> case shiftUnreflects c ts of
            Refl -> Refl

-- | A shift moves into a call expression at the canonical expressions of types.
shiftCallE ::
    foreach (c :: Nat) (f :: Expr) (ts :: List Ty) ->
    shiftE c (applyArgs f (unreflects ts)) :~: applyArgs (shiftE c f) (unreflects (shiftTys c ts))
shiftCallE c f ts = case shiftApplyArgs c f (unreflects ts) of
    Refl -> case shiftUnreflects c ts of
        Refl -> Refl

-- | A coherent substitution moves into a call expression (see 'substUnreflect').
substCallE ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (f :: Expr) (ts :: List Ty) ->
    substE c (cohEvidence k0 e0) (applyArgs f (unreflects ts))
        :~: applyArgs (substE c (cohEvidence k0 e0) f) (unreflects (substTys c (cohEvidence k0 e0) ts))
substCallE c k0 e0 ur f ts = case substApplyArgs c (cohEvidence k0 e0) f (unreflects ts) of
    Refl -> case substUnreflects c k0 e0 ts ur of
        Refl -> Refl

-- | A coherent substitution moves into the type of a call (see 'substUnreflect').
substCall ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (f :: Expr) (ts :: List Ty) ->
    substTy c (cohEvidence k0 e0) (reflect (applyArgs f (unreflects ts)))
        :~: reflect (applyArgs (substE c (cohEvidence k0 e0) f) (unreflects (substTys c (cohEvidence k0 e0) ts)))
substCall c k0 e0 ur f ts = case substReflect c k0 e0 (applyArgs f (unreflects ts)) of
    Refl -> case substApplyArgs c (cohEvidence k0 e0) f (unreflects ts) of
        Refl -> case substUnreflects c k0 e0 ts ur of
            Refl -> Refl

-- | A shift moves into slot instantiation 'instSlotAt'.
shiftInstSlotAtEnv ::
    forall t.
    foreach (c :: Nat) (slots :: List Slot) (k :: Nat) (env :: List Arg) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    instSlotAt slots k env xs kos es :~: Just t ->
    instSlotAt slots k (shiftArgs c env) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) :~: Just (shiftTy c t)
shiftInstSlotAtEnv _ [] _ _ _ _ _ eq = case eq of {}
shiftInstSlotAtEnv c (SEx (KTy KClassSort h) : slots) k env xs kos es eq = case isLiftedTypeHead h of
    True -> case xs of
        (x : xs') -> shiftInstSlotAtEnv c slots k (ArgTy x : env) xs' kos es eq
        [] -> case eq of {}
    False -> case k of
        Zero -> case eq of
            Refl -> case shiftParamsDTy Zero c env h of Refl -> Refl
        Succ k' -> case xs of
            (x : xs') -> shiftInstSlotAtEnv c slots k' (ArgTy x : env) xs' kos es eq
            [] -> case eq of {}
shiftInstSlotAtEnv c (SEx (KTy (KClassVal _) f) : _) Zero env _ _ _ Refl = case shiftParamsDTy Zero c env f of
    Refl -> Refl
shiftInstSlotAtEnv c (SEx (KTy (KClassVal _) _) : slots) (Succ k) env (x : xs) kos es eq = shiftInstSlotAtEnv c slots k (ArgTy x : env) xs kos es eq
shiftInstSlotAtEnv _ (SEx (KTy (KClassVal _) _) : _) (Succ _) _ [] _ _ eq = case eq of {}
shiftInstSlotAtEnv c (SEx (KFun m k1 k2) : _) Zero env _ _ _ Refl = case shiftParamsDK Zero c env (KFun m k1 k2) of
    Refl -> Refl
shiftInstSlotAtEnv c (SEx (KFun _ _ _) : slots) (Succ k) env (x : xs) kos es eq = shiftInstSlotAtEnv c slots k (ArgTy x : env) xs kos es eq
shiftInstSlotAtEnv _ (SEx (KFun _ _ _) : _) (Succ _) _ [] _ _ eq = case eq of {}
shiftInstSlotAtEnv c (SEx (KCoFun t1 t2 k) : _) Zero env _ _ _ Refl = case shiftParamsDK Zero c env (KCoFun t1 t2 k) of
    Refl -> Refl
shiftInstSlotAtEnv c (SEx (KCoFun _ _ _) : slots) (Succ k) env (x : xs) kos es eq = shiftInstSlotAtEnv c slots k (ArgTy x : env) xs kos es eq
shiftInstSlotAtEnv _ (SEx (KCoFun _ _ _) : _) (Succ _) _ [] _ _ eq = case eq of {}
shiftInstSlotAtEnv c (SEq _ _ (MkEqn l _) : _) Zero env _ _ _ Refl = case shiftParamsDTy Zero c env l of
    Refl -> Refl
shiftInstSlotAtEnv c (SEqR (MkEqn l _) : _) Zero env _ _ _ Refl = case shiftParamsDTy Zero c env l of
    Refl -> Refl
shiftInstSlotAtEnv c (SEq _ _ (MkEqn _ r) : _) (Succ Zero) env _ _ _ Refl = case shiftParamsDTy Zero c env r of
    Refl -> Refl
shiftInstSlotAtEnv c (SEqR (MkEqn _ r) : _) (Succ Zero) env _ _ _ Refl = case shiftParamsDTy Zero c env r of
    Refl -> Refl
shiftInstSlotAtEnv c (SEq _ _ (MkEqn _ _) : slots) (Succ (Succ k)) env xs (RANom ko : kos) es eq =
    shiftInstSlotAtEnv c slots k (ArgCo ko : env) xs kos es eq
shiftInstSlotAtEnv _ (SEq _ _ (MkEqn _ _) : _) (Succ (Succ _)) _ _ [] _ eq = case eq of {}
shiftInstSlotAtEnv _ (SEq _ _ (MkEqn _ _) : _) (Succ (Succ _)) _ _ (RARep _ : _) _ eq = case eq of {}
shiftInstSlotAtEnv _ (SEq _ _ (MkEqn _ _) : _) (Succ (Succ _)) _ _ (RAPhant _ _ : _) _ eq = case eq of {}
shiftInstSlotAtEnv _ (SEq _ _ (MkEqn _ _) : _) (Succ (Succ _)) _ _ (RASizeOrd _ : _) _ eq = case eq of {}
shiftInstSlotAtEnv _ (SEq _ _ (MkEqn _ _) : _) (Succ (Succ _)) _ _ (RASizeSub _ : _) _ eq = case eq of {}
shiftInstSlotAtEnv c (SEqR (MkEqn _ _) : slots) (Succ (Succ k)) env xs (_ : kos) es eq =
    shiftInstSlotAtEnv c slots k env xs kos es eq
shiftInstSlotAtEnv _ (SEqR (MkEqn _ _) : _) (Succ (Succ _)) _ _ [] _ eq = case eq of {}
shiftInstSlotAtEnv c (SSizeOrd _ _ l _ : _) Zero env _ _ _ Refl = case shiftParamsDTy Zero c env l of
    Refl -> Refl
shiftInstSlotAtEnv c (SSizeOrd _ _ _ r : _) (Succ Zero) env _ _ _ Refl = case shiftParamsDTy Zero c env r of
    Refl -> Refl
shiftInstSlotAtEnv c (SSizeOrd _ _ _ _ : slots) (Succ (Succ k)) env xs (_ : kos) es eq =
    shiftInstSlotAtEnv c slots k env xs kos es eq
shiftInstSlotAtEnv _ (SSizeOrd _ _ _ _ : _) (Succ (Succ _)) _ _ [] _ eq = case eq of {}
shiftInstSlotAtEnv c (SField _ f : _) Zero env _ _ _ Refl = case shiftParamsDTy Zero c env f of
    Refl -> Refl
shiftInstSlotAtEnv c (SPrimField _ : _) Zero env _ _ _ eq = case eq of {}
shiftInstSlotAtEnv c (SField _ _ : slots) (Succ k) env xs kos (e : es) eq = case shiftReflect c e of
    Refl -> shiftInstSlotAtEnv c slots k (ArgTy (reflect e) : env) xs kos es eq
shiftInstSlotAtEnv c (SPrimField _ : slots) (Succ k) env xs kos (_ : es) eq = shiftInstSlotAtEnv c slots k env xs kos es eq
shiftInstSlotAtEnv _ (SField _ _ : _) (Succ _) _ _ _ [] eq = case eq of {}
shiftInstSlotAtEnv _ (SPrimField _ : _) (Succ _) _ _ _ [] eq = case eq of {}

-- | 'shiftInstSlotAtEnv' at an environment of type entries.
shiftInstSlotAt ::
    forall t.
    foreach (c :: Nat) (slots :: List Slot) (k :: Nat) (env :: List Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    instSlotAt slots k (tyArgs env) xs kos es :~: Just t ->
    instSlotAt slots k (tyArgs (shiftTys c env)) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) :~: Just (shiftTy c t)
shiftInstSlotAt c slots k env xs kos es eq = case shiftTyArgs c env of
    Refl -> shiftInstSlotAtEnv c slots k (tyArgs env) xs kos es eq

-- | A coherent substitution moves into slot instantiation 'instSlotAt'.
substInstSlotAtEnv ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (slots :: List Slot) (k :: Nat) (env :: List Arg) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    instSlotAt slots k env xs kos es :~: Just t ->
    instSlotAt slots k (substArgs c (cohEvidence k0 e0) env) (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es) :~: Just (substTy c (cohEvidence k0 e0) t)
substInstSlotAtEnv _ _ _ _ [] _ _ _ _ _ eq = case eq of {}
substInstSlotAtEnv c k0 e0 ur (SEx (KTy KClassSort h) : slots) k env xs kos es eq = case isLiftedTypeHead h of
    True -> case xs of
        (x : xs') -> substInstSlotAtEnv c k0 e0 ur slots k (ArgTy x : env) xs' kos es eq
        [] -> case eq of {}
    False -> case k of
        Zero -> case eq of
            Refl -> case substParamsDUTy Zero c k0 e0 ur env h of Refl -> Refl
        Succ k' -> case xs of
            (x : xs') -> substInstSlotAtEnv c k0 e0 ur slots k' (ArgTy x : env) xs' kos es eq
            [] -> case eq of {}
substInstSlotAtEnv c k0 e0 ur (SEx (KTy (KClassVal _) f) : _) Zero env _ _ _ Refl = case substParamsDUTy Zero c k0 e0 ur env f of
    Refl -> Refl
substInstSlotAtEnv c k0 e0 ur (SEx (KTy (KClassVal _) _) : slots) (Succ k) env (x : xs) kos es eq = substInstSlotAtEnv c k0 e0 ur slots k (ArgTy x : env) xs kos es eq
substInstSlotAtEnv _ _ _ _ (SEx (KTy (KClassVal _) _) : _) (Succ _) _ [] _ _ eq = case eq of {}
substInstSlotAtEnv c k0 e0 ur (SEx (KFun m k1 k2) : _) Zero env _ _ _ Refl = case substParamsDUK Zero c k0 e0 ur env (KFun m k1 k2) of
    Refl -> Refl
substInstSlotAtEnv c k0 e0 ur (SEx (KFun _ _ _) : slots) (Succ k) env (x : xs) kos es eq = substInstSlotAtEnv c k0 e0 ur slots k (ArgTy x : env) xs kos es eq
substInstSlotAtEnv _ _ _ _ (SEx (KFun _ _ _) : _) (Succ _) _ [] _ _ eq = case eq of {}
substInstSlotAtEnv c k0 e0 ur (SEx (KCoFun t1 t2 k) : _) Zero env _ _ _ Refl = case substParamsDUK Zero c k0 e0 ur env (KCoFun t1 t2 k) of
    Refl -> Refl
substInstSlotAtEnv c k0 e0 ur (SEx (KCoFun _ _ _) : slots) (Succ k) env (x : xs) kos es eq = substInstSlotAtEnv c k0 e0 ur slots k (ArgTy x : env) xs kos es eq
substInstSlotAtEnv _ _ _ _ (SEx (KCoFun _ _ _) : _) (Succ _) _ [] _ _ eq = case eq of {}
substInstSlotAtEnv c k0 e0 ur (SEq _ _ (MkEqn l _) : _) Zero env _ _ _ Refl = case substParamsDUTy Zero c k0 e0 ur env l of
    Refl -> Refl
substInstSlotAtEnv c k0 e0 ur (SEqR (MkEqn l _) : _) Zero env _ _ _ Refl = case substParamsDUTy Zero c k0 e0 ur env l of
    Refl -> Refl
substInstSlotAtEnv c k0 e0 ur (SEq _ _ (MkEqn _ r) : _) (Succ Zero) env _ _ _ Refl = case substParamsDUTy Zero c k0 e0 ur env r of
    Refl -> Refl
substInstSlotAtEnv c k0 e0 ur (SEqR (MkEqn _ r) : _) (Succ Zero) env _ _ _ Refl = case substParamsDUTy Zero c k0 e0 ur env r of
    Refl -> Refl
substInstSlotAtEnv c k0 e0 ur (SEq _ _ (MkEqn _ _) : slots) (Succ (Succ k)) env xs (RANom ko : kos) es eq =
    substInstSlotAtEnv c k0 e0 ur slots k (ArgCo ko : env) xs kos es eq
substInstSlotAtEnv _ _ _ _ (SEq _ _ (MkEqn _ _) : _) (Succ (Succ _)) _ _ [] _ eq = case eq of {}
substInstSlotAtEnv _ _ _ _ (SEq _ _ (MkEqn _ _) : _) (Succ (Succ _)) _ _ (RARep _ : _) _ eq = case eq of {}
substInstSlotAtEnv _ _ _ _ (SEq _ _ (MkEqn _ _) : _) (Succ (Succ _)) _ _ (RAPhant _ _ : _) _ eq = case eq of {}
substInstSlotAtEnv _ _ _ _ (SEq _ _ (MkEqn _ _) : _) (Succ (Succ _)) _ _ (RASizeOrd _ : _) _ eq = case eq of {}
substInstSlotAtEnv _ _ _ _ (SEq _ _ (MkEqn _ _) : _) (Succ (Succ _)) _ _ (RASizeSub _ : _) _ eq = case eq of {}
substInstSlotAtEnv c k0 e0 ur (SEqR (MkEqn _ _) : slots) (Succ (Succ k)) env xs (_ : kos) es eq =
    substInstSlotAtEnv c k0 e0 ur slots k env xs kos es eq
substInstSlotAtEnv _ _ _ _ (SEqR (MkEqn _ _) : _) (Succ (Succ _)) _ _ [] _ eq = case eq of {}
substInstSlotAtEnv c k0 e0 ur (SSizeOrd _ _ l _ : _) Zero env _ _ _ Refl = case substParamsDUTy Zero c k0 e0 ur env l of
    Refl -> Refl
substInstSlotAtEnv c k0 e0 ur (SSizeOrd _ _ _ r : _) (Succ Zero) env _ _ _ Refl = case substParamsDUTy Zero c k0 e0 ur env r of
    Refl -> Refl
substInstSlotAtEnv c k0 e0 ur (SSizeOrd _ _ _ _ : slots) (Succ (Succ k)) env xs (_ : kos) es eq =
    substInstSlotAtEnv c k0 e0 ur slots k env xs kos es eq
substInstSlotAtEnv _ _ _ _ (SSizeOrd _ _ _ _ : _) (Succ (Succ _)) _ _ [] _ eq = case eq of {}
substInstSlotAtEnv c k0 e0 ur (SField _ f : _) Zero env _ _ _ Refl = case substParamsDUTy Zero c k0 e0 ur env f of
    Refl -> Refl
substInstSlotAtEnv c k0 e0 ur (SPrimField _ : _) Zero env _ _ _ eq = case eq of {}
substInstSlotAtEnv c k0 e0 ur (SField _ _ : slots) (Succ k) env xs kos (e : es) eq = case substReflect c k0 e0 e of
    Refl -> substInstSlotAtEnv c k0 e0 ur slots k (ArgTy (reflect e) : env) xs kos es eq
substInstSlotAtEnv c k0 e0 ur (SPrimField _ : slots) (Succ k) env xs kos (_ : es) eq = substInstSlotAtEnv c k0 e0 ur slots k env xs kos es eq
substInstSlotAtEnv _ _ _ _ (SField _ _ : _) (Succ _) _ _ _ [] eq = case eq of {}
substInstSlotAtEnv _ _ _ _ (SPrimField _ : _) (Succ _) _ _ _ [] eq = case eq of {}

-- | 'substInstSlotAtEnv' at an environment of type entries.
substInstSlotAt ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (slots :: List Slot) (k :: Nat) (env :: List Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    instSlotAt slots k (tyArgs env) xs kos es :~: Just t ->
    instSlotAt slots k (tyArgs (substTys c (cohEvidence k0 e0) env)) (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es) :~: Just (substTy c (cohEvidence k0 e0) t)
substInstSlotAt c k0 e0 ur slots k env xs kos es eq = case substTyArgs c (cohEvidence k0 e0) env of
    Refl -> substInstSlotAtEnv c k0 e0 ur slots k (tyArgs env) xs kos es eq

-- | A shift keeps a lambda value.
lamShift :: foreach (c :: Nat) -> LamValue v -> LamValue (shiftE c v)
lamShift _ LVLam = LVLam
lamShift _ LVLamR = LVLamR
lamShift _ LVTLam = LVTLam
lamShift _ LVCoLam = LVCoLam
lamShift _ LVCoLamR = LVCoLamR
lamShift _ LVSizeOrdLam = LVSizeOrdLam
lamShift _ LVSizeSubLam = LVSizeSubLam

-- | A substitution keeps a lambda value.
lamSubst :: foreach (c :: Nat) (s :: Repl) -> LamValue v -> LamValue (substE c s v)
lamSubst _ _ LVLam = LVLam
lamSubst _ _ LVLamR = LVLamR
lamSubst _ _ LVTLam = LVTLam
lamSubst _ _ LVCoLam = LVCoLam
lamSubst _ _ LVCoLamR = LVCoLamR
lamSubst _ _ LVSizeOrdLam = LVSizeOrdLam
lamSubst _ _ LVSizeSubLam = LVSizeSubLam

-- | A shift keeps a function sub-multiplicity coercion.
funSubMultShift :: foreach (c :: Nat) -> FunSubMult sc -> FunSubMult (shiftSubMultCo c sc)
funSubMultShift _ FSMOne = FSMOne
funSubMultShift _ FSMArr = FSMArr
funSubMultShift _ FSMPi = FSMPi

-- | A substitution keeps a function sub-multiplicity coercion.
funSubMultSubst :: foreach (c :: Nat) (s :: Repl) -> FunSubMult sc -> FunSubMult (substSubMultCo c s sc)
funSubMultSubst _ _ FSMOne = FSMOne
funSubMultSubst _ _ FSMArr = FSMArr
funSubMultSubst _ _ FSMPi = FSMPi

-- | Shifting preserves 'SlotMultsOk'.
shiftSlotMultsOk ::
    forall pis.
    foreach (c :: Nat) (q :: Ty) (slots :: List Slot) (env :: List Arg) ->
    SlotMultsOk q slots env pis ->
    SlotMultsOk (shiftTy c q) slots (shiftArgs c env) (shiftSlotPis c slots pis)
shiftSlotMultsOk _ _ [] _ SlotMultsNil = SlotMultsNil
shiftSlotMultsOk c q (SEx _ : slots) env (SlotMultsEx rest) =
    case shiftShiftTy (LEZero :: LE Zero c) q of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> SlotMultsEx (shiftSlotMultsOk (Succ c) (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) rest)
shiftSlotMultsOk c q (SEq _ _ (MkEqn _ _) : slots) env (SlotMultsEq rest) =
    case shiftShiftTy (LEZero :: LE Zero c) q of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> SlotMultsEq (shiftSlotMultsOk (Succ c) (shiftTy Zero q) slots (ArgCo (CoVar Zero) : shiftArgs Zero env) rest)
shiftSlotMultsOk c q (SEqR (MkEqn _ _) : slots) env (SlotMultsEqR rest) =
    case shiftShiftTy (LEZero :: LE Zero c) q of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> SlotMultsEqR (shiftSlotMultsOk (Succ c) (shiftTy Zero q) slots (shiftArgs Zero env) rest)
shiftSlotMultsOk c q (SPrimField _ : slots) env (SlotMultsPrim rest) =
    SlotMultsPrim (shiftSlotMultsOk c q slots env rest)
shiftSlotMultsOk c q (SSizeOrd _ _ _ _ : slots) env (SlotMultsSizeOrd rest) =
    SlotMultsSizeOrd (shiftSlotMultsOk c q slots env rest)
shiftSlotMultsOk c q (SField fieldPi _ : slots) env (SlotMultsField mp rest) =
    case shiftParamsDTy Zero c env fieldPi of
        Refl -> case shiftShiftTy (LEZero :: LE Zero c) q of
            Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
                Refl ->
                    SlotMultsField
                        (shiftMultProd @c mp)
                        (shiftSlotMultsOk (Succ c) (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) rest)

-- | Coherent substitution preserves 'SlotMultsOk'.
substSlotMultsOk ::
    forall pis.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (q :: Ty) (slots :: List Slot) (env :: List Arg) ->
    SlotMultsOk q slots env pis ->
    SlotMultsOk (substTy c (cohEvidence k0 e0) q) slots (substArgs c (cohEvidence k0 e0) env) (substSlotPis c (cohEvidence k0 e0) slots pis)
substSlotMultsOk _ _ _ _ _ [] _ SlotMultsNil = SlotMultsNil
substSlotMultsOk c k0 e0 ur q (SEx _ : slots) env (SlotMultsEx rest) =
    case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) q of
        Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
            Refl -> case shiftCohEvidence Zero k0 e0 of
                Refl ->
                    SlotMultsEx
                        ( substSlotMultsOk
                            (Succ c)
                            (shiftRArg Zero k0)
                            (shiftE Zero e0)
                            (shiftUR Zero e0 ur)
                            (shiftTy Zero q)
                            slots
                            (ArgTy (TVar Zero) : shiftArgs Zero env)
                            rest
                        )
substSlotMultsOk c k0 e0 ur q (SEq _ _ (MkEqn _ _) : slots) env (SlotMultsEq rest) =
    case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) q of
        Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
            Refl -> case shiftCohEvidence Zero k0 e0 of
                Refl ->
                    SlotMultsEq
                        ( substSlotMultsOk
                            (Succ c)
                            (shiftRArg Zero k0)
                            (shiftE Zero e0)
                            (shiftUR Zero e0 ur)
                            (shiftTy Zero q)
                            slots
                            (ArgCo (CoVar Zero) : shiftArgs Zero env)
                            rest
                        )
substSlotMultsOk c k0 e0 ur q (SEqR (MkEqn _ _) : slots) env (SlotMultsEqR rest) =
    case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) q of
        Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
            Refl -> case shiftCohEvidence Zero k0 e0 of
                Refl ->
                    SlotMultsEqR
                        ( substSlotMultsOk
                            (Succ c)
                            (shiftRArg Zero k0)
                            (shiftE Zero e0)
                            (shiftUR Zero e0 ur)
                            (shiftTy Zero q)
                            slots
                            (shiftArgs Zero env)
                            rest
                        )
substSlotMultsOk c k0 e0 ur q (SPrimField _ : slots) env (SlotMultsPrim rest) =
    SlotMultsPrim (substSlotMultsOk c k0 e0 ur q slots env rest)
substSlotMultsOk c k0 e0 ur q (SSizeOrd _ _ _ _ : slots) env (SlotMultsSizeOrd rest) =
    SlotMultsSizeOrd (substSlotMultsOk c k0 e0 ur q slots env rest)
substSlotMultsOk c k0 e0 ur q (SField fieldPi _ : slots) env (SlotMultsField mp rest) =
    case substParamsDUTy Zero c k0 e0 ur env fieldPi of
        Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) q of
            Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                Refl -> case shiftCohEvidence Zero k0 e0 of
                    Refl ->
                        SlotMultsField
                            (substMultProd @c @(cohEvidence k0 e0) mp)
                            ( substSlotMultsOk
                                (Succ c)
                                (shiftRArg Zero k0)
                                (shiftE Zero e0)
                                (shiftUR Zero e0 ur)
                                (shiftTy Zero q)
                                slots
                                (ArgTy (TVar Zero) : shiftArgs Zero env)
                                rest
                            )

-- | Shifting preserves 'FieldMultsOk'.
shiftFieldMultsOk ::
    forall pis.
    foreach (c :: Nat) (q :: Ty) (mpis :: List Ty) (env :: List Arg) ->
    FieldMultsOk q mpis env pis ->
    FieldMultsOk (shiftTy c q) mpis (shiftArgs c env) (shiftFieldPis c pis)
shiftFieldMultsOk _ _ [] _ FieldMultsNil = FieldMultsNil
shiftFieldMultsOk c q (fieldPi : mpis) env (FieldMultsCons mp rest) =
    case shiftParamsDTy Zero c env fieldPi of
        Refl -> case shiftShiftTy (LEZero :: LE Zero c) q of
            Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
                Refl ->
                    FieldMultsCons
                        (shiftMultProd @c mp)
                        (shiftFieldMultsOk (Succ c) (shiftTy Zero q) mpis (ArgTy (TVar Zero) : shiftArgs Zero env) rest)

-- | Coherent substitution preserves 'FieldMultsOk'.
substFieldMultsOk ::
    forall pis.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (q :: Ty) (mpis :: List Ty) (env :: List Arg) ->
    FieldMultsOk q mpis env pis ->
    FieldMultsOk (substTy c (cohEvidence k0 e0) q) mpis (substArgs c (cohEvidence k0 e0) env) (substFieldPis c (cohEvidence k0 e0) pis)
substFieldMultsOk _ _ _ _ _ [] _ FieldMultsNil = FieldMultsNil
substFieldMultsOk c k0 e0 ur q (fieldPi : mpis) env (FieldMultsCons mp rest) =
    case substParamsDUTy Zero c k0 e0 ur env fieldPi of
        Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) q of
            Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                Refl -> case shiftCohEvidence Zero k0 e0 of
                    Refl ->
                        FieldMultsCons
                            (substMultProd @c @(cohEvidence k0 e0) mp)
                            ( substFieldMultsOk
                                (Succ c)
                                (shiftRArg Zero k0)
                                (shiftE Zero e0)
                                (shiftUR Zero e0 ur)
                                (shiftTy Zero q)
                                mpis
                                (ArgTy (TVar Zero) : shiftArgs Zero env)
                                rest
                            )

-- | Shift preserves the literals in all demanded fields.
readyShift :: foreach (c :: Nat) (xs :: List Expr) -> FieldsReady ELit ord xs -> FieldsReady ELit ord (shiftEs c xs)
readyShift c _ ReadyEnd = ReadyEnd
readyShift c xs (ReadyErased t ok) = ReadyErased t (readyShift c xs ok)
readyShift c (_ : xs) (ReadyLazy t ok) = ReadyLazy t (readyShift c xs ok)
readyShift c (ELit _ : xs) (ReadyPrim ok) = ReadyPrim (readyShift c xs ok)

-- | Subst preserves the literals in all demanded fields.
readySubst :: foreach (c :: Nat) (s :: Repl) (xs :: List Expr) -> FieldsReady ELit ord xs -> FieldsReady ELit ord (substEs c s xs)
readySubst c s _ ReadyEnd = ReadyEnd
readySubst c s xs (ReadyErased t ok) = ReadyErased t (readySubst c s xs ok)
readySubst c s (_ : xs) (ReadyLazy t ok) = ReadyLazy t (readySubst c s xs ok)
readySubst c s (ELit _ : xs) (ReadyPrim ok) = ReadyPrim (readySubst c s xs ok)

-- | Shift the selected branch and its enclosing context together.
shiftBranchAt :: foreach (c :: Nat) (i :: Maybe Nat) (es :: List Expr) (def :: Expr) -> shiftE c (branchAt i es def) :~: branchAt i (shiftEs c es) (shiftE c def)
shiftBranchAt _ Nothing _ _ = Refl
shiftBranchAt _ (Just _) [] _ = Refl
shiftBranchAt _ (Just Zero) (_ : _) _ = Refl
shiftBranchAt c (Just (Succ i)) (_ : es) def = shiftBranchAt c (Just i) es def

-- | Substitute in the selected branch and its enclosing context together.
substBranchAt :: foreach (c :: Nat) (s :: Repl) (i :: Maybe Nat) (es :: List Expr) (def :: Expr) -> substE c s (branchAt i es def) :~: branchAt i (substEs c s es) (substE c s def)
substBranchAt _ _ Nothing _ _ = Refl
substBranchAt _ _ (Just _) [] _ = Refl
substBranchAt _ _ (Just Zero) (_ : _) _ = Refl
substBranchAt c s (Just (Succ i)) (_ : es) def = substBranchAt c s (Just i) es def

-- | Weakening commutes with instantiation at a type witness.
shiftWitnessInst :: foreach (c :: Nat) (w :: Ty) (b :: Ty) -> shiftTy c (instTy b w) :~: instTy (shiftTy (Succ c) b) (shiftTy c w)
shiftWitnessInst c w b = case shiftInstTy Zero c LEZero (typeRepl w) b of
    Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect w) of
        Refl -> case shiftUnreflect c w of Refl -> Refl

-- | Coherent substitution commutes with instantiation at a type witness.
substWitnessInst :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (w :: Ty) (b :: Ty) -> unreflect (reflect e0) :~: e0 -> substTy c (cohEvidence k0 e0) (instTy b w) :~: instTy (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) b) (substTy c (cohEvidence k0 e0) w)
substWitnessInst c k0 e0 w b ur = case substSubstTy Zero c LEZero (cohEvidence k0 e0) (typeRepl w) b of
    Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect w) of
        Refl -> case substUnreflect c k0 e0 w ur of Refl -> Refl

-- | Weakening preserves the cast selected by the outer kind tag.
shiftPackWitness :: foreach (c :: Nat) (k :: Kind) (w :: Ty) (co :: RCo) -> shiftTy c (adjustPackWitness k w co) :~: adjustPackWitness (shiftKind c k) (shiftTy c w) (shiftRCo c co)
shiftPackWitness _ (KTy KClassSort _) _ _ = Refl
shiftPackWitness c (KTy (KClassVal _) _) w _ = case shiftUnreflect c w of Refl -> Refl
shiftPackWitness _ (KFun _ _ _) _ _ = Refl
shiftPackWitness _ (KCoFun _ _ _) _ _ = Refl

-- | Coherent substitution preserves the cast selected by the outer kind tag.
substPackWitness :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (k :: Kind) (w :: Ty) (co :: RCo) -> unreflect (reflect e0) :~: e0 -> substTy c (cohEvidence k0 e0) (adjustPackWitness k w co) :~: adjustPackWitness (substKind c (cohEvidence k0 e0) k) (substTy c (cohEvidence k0 e0) w) (substRCo c (cohEvidence k0 e0) co)
substPackWitness _ _ _ (KTy KClassSort _) _ _ _ = Refl
substPackWitness c k0 e0 (KTy (KClassVal _) _) w _ ur = case substUnreflect c k0 e0 w ur of Refl -> Refl
substPackWitness _ _ _ (KFun _ _ _) _ _ _ = Refl
substPackWitness _ _ _ (KCoFun _ _ _) _ _ _ = Refl

-- | Weaken a body instantiated at an adapted package witness.
shiftPackInst :: foreach (c :: Nat) (k :: Kind) (w :: Ty) (co :: RCo) (b :: Ty) -> shiftTy c (instTy b (adjustPackWitness k w co)) :~: instTy (shiftTy (Succ c) b) (adjustPackWitness (shiftKind c k) (shiftTy c w) (shiftRCo c co))
shiftPackInst c k w co b = case shiftPackWitness c k w co of
    Refl -> shiftWitnessInst c (adjustPackWitness k w co) b

-- | Substitute in a body instantiated at an adapted package witness.
substPackInst :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (k :: Kind) (w :: Ty) (co :: RCo) (b :: Ty) -> unreflect (reflect e0) :~: e0 -> substTy c (cohEvidence k0 e0) (instTy b (adjustPackWitness k w co)) :~: instTy (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) b) (adjustPackWitness (substKind c (cohEvidence k0 e0) k) (substTy c (cohEvidence k0 e0) w) (substRCo c (cohEvidence k0 e0) co))
substPackInst c k0 e0 k w co b ur = case substPackWitness c k0 e0 k w co ur of
    Refl -> substWitnessInst c k0 e0 (adjustPackWitness k w co) b ur

-- | Instantiate a list of case arms at a weakened witness.
shiftWitnessArms :: foreach (c :: Nat) (w :: Ty) (arms :: List Expr) -> shiftEs c (substEs Zero (typeRepl w) arms) :~: substEs Zero (typeRepl (shiftTy c w)) (shiftEs (Succ c) arms)
shiftWitnessArms c w arms = case shiftInstEs Zero c LEZero (typeRepl w) arms of
    Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect w) of
        Refl -> case shiftUnreflect c w of Refl -> Refl

-- | Instantiate a list of case arms after coherent substitution.
substWitnessArms :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (w :: Ty) (arms :: List Expr) -> unreflect (reflect e0) :~: e0 -> substEs c (cohEvidence k0 e0) (substEs Zero (typeRepl w) arms) :~: substEs Zero (typeRepl (substTy c (cohEvidence k0 e0) w)) (substEs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) arms)
substWitnessArms c k0 e0 w arms ur = case substSubstEs Zero c LEZero (cohEvidence k0 e0) (typeRepl w) arms of
    Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect w) of
        Refl -> case substUnreflect c k0 e0 w ur of Refl -> Refl

-- | Weaken case arms at a representationally adjusted witness.
shiftPackArms :: foreach (c :: Nat) (k :: Kind) (w :: Ty) (co :: RCo) (arms :: List Expr) -> shiftEs c (substEs Zero (typeRepl (adjustPackWitness k w co)) arms) :~: substEs Zero (typeRepl (adjustPackWitness (shiftKind c k) (shiftTy c w) (shiftRCo c co))) (shiftEs (Succ c) arms)
shiftPackArms c k w co arms = case shiftPackWitness c k w co of
    Refl -> shiftWitnessArms c (adjustPackWitness k w co) arms

-- | Substitute in case arms at a representationally adjusted witness.
substPackArms :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (k :: Kind) (w :: Ty) (co :: RCo) (arms :: List Expr) -> unreflect (reflect e0) :~: e0 -> substEs c (cohEvidence k0 e0) (substEs Zero (typeRepl (adjustPackWitness k w co)) arms) :~: substEs Zero (typeRepl (adjustPackWitness (substKind c (cohEvidence k0 e0) k) (substTy c (cohEvidence k0 e0) w) (substRCo c (cohEvidence k0 e0) co))) (substEs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) arms)
substPackArms c k0 e0 k w co arms ur = case substPackWitness c k0 e0 k w co ur of
    Refl -> substWitnessArms c k0 e0 (adjustPackWitness k w co) arms ur

-- | Transport alternatives below the inner existential witness.
shiftNestedArms :: foreach (c :: Nat) (w :: Ty) (arms :: List Expr) -> shiftEs (Succ c) (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms) :~: substEs (Succ Zero) (shiftRepl Zero (typeRepl (shiftTy c w))) (shiftEs (Succ (Succ c)) arms)
shiftNestedArms c w arms = case shiftInstEs (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (typeRepl w)) arms of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero c) (typeRepl w) of
        Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect w) of
            Refl -> case shiftUnreflect c w of Refl -> Refl

-- | Transport alternatives below the inner existential witness.
substNestedArms :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (w :: Ty) (arms :: List Expr) -> unreflect (reflect e0) :~: e0 -> substEs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms) :~: substEs (Succ Zero) (shiftRepl Zero (typeRepl (substTy c (cohEvidence k0 e0) w))) (substEs (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero (cohEvidence k0 e0))) arms)
substNestedArms c k0 e0 w arms ur = case substSubstEs (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (cohEvidence k0 e0)) (shiftRepl Zero (typeRepl w)) arms of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) (cohEvidence k0 e0) of
        Refl -> case shiftSubstRepl Zero c LEZero (cohEvidence k0 e0) (typeRepl w) of
            Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect w) of
                Refl -> case substUnreflect c k0 e0 w ur of Refl -> Refl

-- | Transport alternatives below the inner existential witness.
shiftNestedPackArms :: foreach (c :: Nat) (k :: Kind) (w :: Ty) (co :: RCo) (arms :: List Expr) -> shiftEs (Succ c) (substEs (Succ Zero) (shiftRepl Zero (typeRepl (adjustPackWitness k w co))) arms) :~: substEs (Succ Zero) (shiftRepl Zero (typeRepl (adjustPackWitness (shiftKind c k) (shiftTy c w) (shiftRCo c co)))) (shiftEs (Succ (Succ c)) arms)
shiftNestedPackArms c k w co arms = case shiftPackWitness c k w co of
    Refl -> shiftNestedArms c (adjustPackWitness k w co) arms

-- | Transport alternatives below the inner existential witness.
substNestedPackArms :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (k :: Kind) (w :: Ty) (co :: RCo) (arms :: List Expr) -> unreflect (reflect e0) :~: e0 -> substEs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) (substEs (Succ Zero) (shiftRepl Zero (typeRepl (adjustPackWitness k w co))) arms) :~: substEs (Succ Zero) (shiftRepl Zero (typeRepl (adjustPackWitness (substKind c (cohEvidence k0 e0) k) (substTy c (cohEvidence k0 e0) w) (substRCo c (cohEvidence k0 e0) co)))) (substEs (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero (cohEvidence k0 e0))) arms)
substNestedPackArms c k0 e0 k w co arms ur = case substPackWitness c k0 e0 k w co ur of
    Refl -> substNestedArms c k0 e0 (adjustPackWitness k w co) arms ur

-- | Commute the two arm substitutions with insertion.
shiftObservedArms :: foreach (c :: Nat) (w :: Ty) (p :: Expr) (arms :: List Expr) -> shiftEs c (openPackArms w p arms) :~: openPackArms (shiftTy c w) (shiftE c p) (shiftEs (Succ (Succ c)) arms)
shiftObservedArms c w p arms = case shiftInstEs Zero c LEZero (termRepl p) (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms) of
    Refl -> case shiftCohRepl c (CoRefl unitBody) p of
        Refl -> case shiftInstEs (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (typeRepl w)) arms of
            Refl -> case shiftShiftRepl (LEZero :: LE Zero c) (typeRepl w) of
                Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect w) of
                    Refl -> case shiftUnreflect c w of
                        Refl -> Refl

-- | Commute the two arm substitutions with coherent substitution.
substObservedArms :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (w :: Ty) (p :: Expr) (arms :: List Expr) -> unreflect (reflect e0) :~: e0 -> substEs c (cohEvidence k0 e0) (openPackArms w p arms) :~: openPackArms (substTy c (cohEvidence k0 e0) w) (substE c (cohEvidence k0 e0) p) (substEs (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero (cohEvidence k0 e0))) arms)
substObservedArms c k0 e0 w p arms ur =
    let s = cohEvidence k0 e0
     in case substSubstEs Zero c LEZero s (termRepl p) (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms) of
            Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) p of
                Refl -> case substSubstEs (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero s) (shiftRepl Zero (typeRepl w)) arms of
                    Refl -> case shiftSubstRepl Zero c LEZero s (typeRepl w) of
                        Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) s of
                            Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect w) of
                                Refl -> case substUnreflect c k0 e0 w ur of
                                    Refl -> Refl

-- | Shifting commutes with instantiating a 'SubDelay' pointwise witness.
shiftInstSizeSubDelay ::
    foreach (c :: Nat) (pw :: SizeSubEv) (j :: Ty) (ev :: SizeOrdEv) ->
    shiftSizeSub c (instSizeSubDelay pw j ev)
        :~: instSizeSubDelay (shiftSizeSub (Succ (Succ c)) pw) (shiftTy c j) (shiftSizeOrd c ev)
shiftInstSizeSubDelay c pw j ev =
    case shiftInstSizeSub Zero c LEZero (sizeOrdRepl ev) (substSizeSub (Succ Zero) (shiftRepl Zero (typeRepl j)) pw) of
        Refl -> case shiftInstSizeSub (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (typeRepl j)) pw of
            Refl -> case shiftShiftRepl (LEZero :: LE Zero c) (typeRepl j) of
                Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect j) of
                    Refl -> case shiftUnreflect c j of
                        Refl -> Refl

-- | Coherent substitution commutes with instantiating a 'SubDelay' pointwise witness.
substInstSizeSubDelay ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (pw :: SizeSubEv) (j :: Ty) (ev :: SizeOrdEv) ->
    unreflect (reflect e0) :~: e0 ->
    substSizeSub c (cohEvidence k0 e0) (instSizeSubDelay pw j ev)
        :~: instSizeSubDelay
                (substSizeSub (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero (cohEvidence k0 e0))) pw)
                (substTy c (cohEvidence k0 e0) j)
                (substSizeOrd c (cohEvidence k0 e0) ev)
substInstSizeSubDelay c k0 e0 pw j ev ur =
    let s = cohEvidence k0 e0
     in case substSubstSizeSub Zero c LEZero s (sizeOrdRepl ev) (substSizeSub (Succ Zero) (shiftRepl Zero (typeRepl j)) pw) of
            Refl -> case substSubstSizeSub (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero s) (shiftRepl Zero (typeRepl j)) pw of
                Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) s of
                    Refl -> case shiftSubstRepl Zero c LEZero s (typeRepl j) of
                        Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect j) of
                            Refl -> case substUnreflect c k0 e0 j ur of
                                Refl -> Refl

-- | Shifting preserves 'lenTys'.
lenTysShift :: foreach (c :: Nat) (ts :: List Ty) -> lenTys (shiftTys c ts) :~: lenTys ts
lenTysShift _ [] = Refl
lenTysShift c (_ : ts) = case lenTysShift c ts of Refl -> Refl

-- | Substitution preserves 'lenTys'.
lenTysSubst :: foreach (c :: Nat) (s :: Repl) (ts :: List Ty) -> lenTys (substTys c s ts) :~: lenTys ts
lenTysSubst _ _ [] = Refl
lenTysSubst c s (_ : ts) = case lenTysSubst c s ts of Refl -> Refl

-- | Shifting commutes with 'dummyArgs'.
shiftDummyArgs :: foreach (c :: Nat) (k :: Nat) (env :: List Arg) -> shiftArgs c (dummyArgs k env) :~: dummyArgs k (shiftArgs c env)
shiftDummyArgs _ Zero _ = Refl
shiftDummyArgs c (Succ k) env = case shiftDummyArgs c k env of Refl -> Refl

-- | Substitution commutes with 'dummyArgs'.
substDummyArgs :: foreach (c :: Nat) (s :: Repl) (k :: Nat) (env :: List Arg) -> substArgs c s (dummyArgs k env) :~: dummyArgs k (substArgs c s env)
substDummyArgs _ _ Zero _ = Refl
substDummyArgs c s (Succ k) env = case substDummyArgs c s k env of Refl -> Refl

-- | Shifting commutes with 'liftSizeMonoEv'.
shiftLiftSizeMonoEv ::
    foreach (c :: Nat) (x :: Nat) (sOut :: SizeSort) (envLo :: List Arg) (envHi :: List Arg) (ev :: SizeOrdEv) (t :: Ty) ->
    shiftSizeOrd c (liftSizeMonoEv x sOut envLo envHi ev t)
        :~: liftSizeMonoEv x sOut (shiftArgs c envLo) (shiftArgs c envHi) (shiftSizeOrd c ev) t
shiftLiftSizeMonoEv c x _ envLo _ _ (TVar y) = case freshFlagTy x (TVar y) of
    True -> case shiftParamsDTy Zero c envLo (TVar y) of Refl -> Refl
    False -> Refl
shiftLiftSizeMonoEv c x _ envLo envHi ev (TSizeUp t0) = case freshFlagTy x (TSizeUp t0) of
    True -> case shiftParamsDTy Zero c envLo (TSizeUp t0) of Refl -> Refl
    False -> case shiftLiftSizeMonoEv c x SortSize envLo envHi ev t0 of Refl -> Refl
shiftLiftSizeMonoEv c x _ envLo envHi ev (TSizeFin t0) = case freshFlagTy x (TSizeFin t0) of
    True -> case shiftParamsDTy Zero c envLo (TSizeFin t0) of Refl -> Refl
    False -> case shiftLiftSizeMonoEv c x SortSize envLo envHi ev t0 of Refl -> Refl
shiftLiftSizeMonoEv c x _ envLo envHi ev (TSizeMax t1 t2) = case freshFlagTy x (TSizeMax t1 t2) of
    True -> case shiftParamsDTy Zero c envLo (TSizeMax t1 t2) of Refl -> Refl
    False ->
        case shiftLiftSizeMonoEv c x SortSize envLo envHi ev t1 of
            Refl -> case shiftLiftSizeMonoEv c x SortSize envLo envHi ev t2 of
                Refl -> case shiftParamsDTy Zero c envHi t1 of
                    Refl -> case shiftParamsDTy Zero c envHi t2 of Refl -> Refl
shiftLiftSizeMonoEv _ _ _ _ _ _ TMatchability = Refl
shiftLiftSizeMonoEv _ _ _ _ _ _ TMultiplicity = Refl
shiftLiftSizeMonoEv _ _ _ _ _ _ TMultOne = Refl
shiftLiftSizeMonoEv _ _ _ _ _ _ TMultMany = Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TMultMul p q) = case shiftParamsDTy Zero c envLo (TMultMul p q) of Refl -> Refl
shiftLiftSizeMonoEv _ _ _ _ _ _ TSize = Refl
shiftLiftSizeMonoEv _ _ _ _ _ _ TExtSize = Refl
shiftLiftSizeMonoEv _ _ _ _ _ _ TSize0 = Refl
shiftLiftSizeMonoEv _ _ _ _ _ _ TSizeInfty = Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TSizeLt s i j) = case shiftParamsDTy Zero c envLo (TSizeLt s i j) of Refl -> Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TSizeLe s i j) = case shiftParamsDTy Zero c envLo (TSizeLe s i j) of Refl -> Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TSizeSub a b) = case shiftParamsDTy Zero c envLo (TSizeSub a b) of Refl -> Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TDelayed s mf i f) = case shiftParamsDTy Zero c envLo (TDelayed s mf i f) of Refl -> Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TSizeArr p b) = case shiftParamsDTy Zero c envLo (TSizeArr p b) of Refl -> Refl
shiftLiftSizeMonoEv _ _ _ _ _ _ TSort = Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TTypeHead s r) = case shiftParamsDTy Zero c envLo (TTypeHead s r) of Refl -> Refl
shiftLiftSizeMonoEv _ _ _ _ _ _ TLevity = Refl
shiftLiftSizeMonoEv _ _ _ _ _ _ (TLevVal _) = Refl
shiftLiftSizeMonoEv _ _ _ _ _ _ TRuntimeRep = Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TRepBoxed l) = case shiftParamsDTy Zero c envLo (TRepBoxed l) of Refl -> Refl
shiftLiftSizeMonoEv _ _ _ _ _ _ (TRepScalar _) = Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TRepTuple rs) = case shiftParamsDTy Zero c envLo (TRepTuple rs) of Refl -> Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TRepSum rs) = case shiftParamsDTy Zero c envLo (TRepSum rs) of Refl -> Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TStatePrim s) = case shiftParamsDTy Zero c envLo (TStatePrim s) of Refl -> Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TUnboxedTuple rs ts) = case shiftParamsDTy Zero c envLo (TUnboxedTuple rs ts) of Refl -> Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TUnboxedSum rs ts) = case shiftParamsDTy Zero c envLo (TUnboxedSum rs ts) of Refl -> Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TArr tm mf mp h1 h2 a b) = case shiftParamsDTy Zero c envLo (TArr tm mf mp h1 h2 a b) of Refl -> Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TAll tm mf k b) = case shiftParamsDTy Zero c envLo (TAll tm mf k b) of Refl -> Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TExists fl k b) = case shiftParamsDTy Zero c envLo (TExists fl k b) of Refl -> Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TPi tm vis mp a b) = case shiftParamsDTy Zero c envLo (TPi tm vis mp a b) of Refl -> Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TCoArr k1 k2 a b d) = case shiftParamsDTy Zero c envLo (TCoArr k1 k2 a b d) of Refl -> Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TCoArrR a b d) = case shiftParamsDTy Zero c envLo (TCoArrR a b d) of Refl -> Refl
shiftLiftSizeMonoEv _ _ _ _ _ _ (TCon _) = Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TFam f as) = case shiftParamsDTy Zero c envLo (TFam f as) of Refl -> Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (THidden e) = case shiftParamsDTy Zero c envLo (THidden e) of Refl -> Refl
shiftLiftSizeMonoEv _ _ _ _ _ _ (TPrim _) = Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TSolo a) = case shiftParamsDTy Zero c envLo (TSolo a) of Refl -> Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TApp f a) = case shiftParamsDTy Zero c envLo (TApp f a) of Refl -> Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TCast t kc) = case shiftParamsDTy Zero c envLo (TCast t kc) of Refl -> Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TCApp t co) = case shiftParamsDTy Zero c envLo (TCApp t co) of Refl -> Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TPro d j ps fs) = case shiftParamsDTy Zero c envLo (TPro d j ps fs) of Refl -> Refl
shiftLiftSizeMonoEv c _ _ envLo _ _ (TTm e) = case shiftParamsDTy Zero c envLo (TTm e) of Refl -> Refl

-- | Coherent substitution commutes with 'liftSizeMonoEv'.
substLiftSizeMonoEv ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (x :: Nat) (sOut :: SizeSort) (envLo :: List Arg) (envHi :: List Arg) (ev :: SizeOrdEv) (t :: Ty) ->
    substSizeOrd c (cohEvidence k0 e0) (liftSizeMonoEv x sOut envLo envHi ev t)
        :~: liftSizeMonoEv x sOut (substArgs c (cohEvidence k0 e0) envLo) (substArgs c (cohEvidence k0 e0) envHi) (substSizeOrd c (cohEvidence k0 e0) ev) t
substLiftSizeMonoEv c k0 e0 ur x _ envLo _ _ (TVar y) = case freshFlagTy x (TVar y) of
    True -> case substParamsDUTy Zero c k0 e0 ur envLo (TVar y) of Refl -> Refl
    False -> Refl
substLiftSizeMonoEv c k0 e0 ur x _ envLo envHi ev (TSizeUp t0) = case freshFlagTy x (TSizeUp t0) of
    True -> case substParamsDUTy Zero c k0 e0 ur envLo (TSizeUp t0) of Refl -> Refl
    False -> case substLiftSizeMonoEv c k0 e0 ur x SortSize envLo envHi ev t0 of Refl -> Refl
substLiftSizeMonoEv c k0 e0 ur x _ envLo envHi ev (TSizeFin t0) = case freshFlagTy x (TSizeFin t0) of
    True -> case substParamsDUTy Zero c k0 e0 ur envLo (TSizeFin t0) of Refl -> Refl
    False -> case substLiftSizeMonoEv c k0 e0 ur x SortSize envLo envHi ev t0 of Refl -> Refl
substLiftSizeMonoEv c k0 e0 ur x _ envLo envHi ev (TSizeMax t1 t2) = case freshFlagTy x (TSizeMax t1 t2) of
    True -> case substParamsDUTy Zero c k0 e0 ur envLo (TSizeMax t1 t2) of Refl -> Refl
    False ->
        case substLiftSizeMonoEv c k0 e0 ur x SortSize envLo envHi ev t1 of
            Refl -> case substLiftSizeMonoEv c k0 e0 ur x SortSize envLo envHi ev t2 of
                Refl -> case substParamsDUTy Zero c k0 e0 ur envHi t1 of
                    Refl -> case substParamsDUTy Zero c k0 e0 ur envHi t2 of Refl -> Refl
substLiftSizeMonoEv _ _ _ _ _ _ _ _ _ TMatchability = Refl
substLiftSizeMonoEv _ _ _ _ _ _ _ _ _ TMultiplicity = Refl
substLiftSizeMonoEv _ _ _ _ _ _ _ _ _ TMultOne = Refl
substLiftSizeMonoEv _ _ _ _ _ _ _ _ _ TMultMany = Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TMultMul p q) = case substParamsDUTy Zero c k0 e0 ur envLo (TMultMul p q) of Refl -> Refl
substLiftSizeMonoEv _ _ _ _ _ _ _ _ _ TSize = Refl
substLiftSizeMonoEv _ _ _ _ _ _ _ _ _ TExtSize = Refl
substLiftSizeMonoEv _ _ _ _ _ _ _ _ _ TSize0 = Refl
substLiftSizeMonoEv _ _ _ _ _ _ _ _ _ TSizeInfty = Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TSizeLt s i j) = case substParamsDUTy Zero c k0 e0 ur envLo (TSizeLt s i j) of Refl -> Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TSizeLe s i j) = case substParamsDUTy Zero c k0 e0 ur envLo (TSizeLe s i j) of Refl -> Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TSizeSub a b) = case substParamsDUTy Zero c k0 e0 ur envLo (TSizeSub a b) of Refl -> Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TDelayed s mf i f) = case substParamsDUTy Zero c k0 e0 ur envLo (TDelayed s mf i f) of Refl -> Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TSizeArr p b) = case substParamsDUTy Zero c k0 e0 ur envLo (TSizeArr p b) of Refl -> Refl
substLiftSizeMonoEv _ _ _ _ _ _ _ _ _ TSort = Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TTypeHead s r) = case substParamsDUTy Zero c k0 e0 ur envLo (TTypeHead s r) of Refl -> Refl
substLiftSizeMonoEv _ _ _ _ _ _ _ _ _ TLevity = Refl
substLiftSizeMonoEv _ _ _ _ _ _ _ _ _ (TLevVal _) = Refl
substLiftSizeMonoEv _ _ _ _ _ _ _ _ _ TRuntimeRep = Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TRepBoxed l) = case substParamsDUTy Zero c k0 e0 ur envLo (TRepBoxed l) of Refl -> Refl
substLiftSizeMonoEv _ _ _ _ _ _ _ _ _ (TRepScalar _) = Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TRepTuple rs) = case substParamsDUTy Zero c k0 e0 ur envLo (TRepTuple rs) of Refl -> Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TRepSum rs) = case substParamsDUTy Zero c k0 e0 ur envLo (TRepSum rs) of Refl -> Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TStatePrim s) = case substParamsDUTy Zero c k0 e0 ur envLo (TStatePrim s) of Refl -> Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TUnboxedTuple rs ts) = case substParamsDUTy Zero c k0 e0 ur envLo (TUnboxedTuple rs ts) of Refl -> Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TUnboxedSum rs ts) = case substParamsDUTy Zero c k0 e0 ur envLo (TUnboxedSum rs ts) of Refl -> Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TArr tm mf mp h1 h2 a b) = case substParamsDUTy Zero c k0 e0 ur envLo (TArr tm mf mp h1 h2 a b) of Refl -> Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TAll tm mf k b) = case substParamsDUTy Zero c k0 e0 ur envLo (TAll tm mf k b) of Refl -> Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TExists fl k b) = case substParamsDUTy Zero c k0 e0 ur envLo (TExists fl k b) of Refl -> Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TPi tm vis mp a b) = case substParamsDUTy Zero c k0 e0 ur envLo (TPi tm vis mp a b) of Refl -> Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TCoArr k1 k2 a b d) = case substParamsDUTy Zero c k0 e0 ur envLo (TCoArr k1 k2 a b d) of Refl -> Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TCoArrR a b d) = case substParamsDUTy Zero c k0 e0 ur envLo (TCoArrR a b d) of Refl -> Refl
substLiftSizeMonoEv _ _ _ _ _ _ _ _ _ (TCon _) = Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TFam f as) = case substParamsDUTy Zero c k0 e0 ur envLo (TFam f as) of Refl -> Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (THidden e) = case substParamsDUTy Zero c k0 e0 ur envLo (THidden e) of Refl -> Refl
substLiftSizeMonoEv _ _ _ _ _ _ _ _ _ (TPrim _) = Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TSolo a) = case substParamsDUTy Zero c k0 e0 ur envLo (TSolo a) of Refl -> Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TApp f a) = case substParamsDUTy Zero c k0 e0 ur envLo (TApp f a) of Refl -> Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TCast t kc) = case substParamsDUTy Zero c k0 e0 ur envLo (TCast t kc) of Refl -> Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TCApp t co) = case substParamsDUTy Zero c k0 e0 ur envLo (TCApp t co) of Refl -> Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TPro d j ps fs) = case substParamsDUTy Zero c k0 e0 ur envLo (TPro d j ps fs) of Refl -> Refl
substLiftSizeMonoEv c k0 e0 ur _ _ envLo _ _ (TTm e) = case substParamsDUTy Zero c k0 e0 ur envLo (TTm e) of Refl -> Refl

-- | Shifting commutes with 'pushSizeSubOrd'.
shiftPushSizeSubOrd ::
    foreach (c :: Nat) (dir :: VarianceDir) (x :: Nat) (envA :: List Arg) (envB :: List Arg) (ev :: SizeOrdEv) (rel :: SizeOrdRel) (s :: SizeSort) (l :: Ty) (r :: Ty) (ordEv :: SizeOrdEv) ->
    shiftSizeOrd c (pushSizeSubOrd dir x envA envB ev rel s l r ordEv)
        :~: pushSizeSubOrd dir x (shiftArgs c envA) (shiftArgs c envB) (shiftSizeOrd c ev) rel s l r (shiftSizeOrd c ordEv)
shiftPushSizeSubOrd c VarCov x envA envB ev SizeLt s _ r _ = case shiftLiftSizeMonoEv c x s envA envB ev r of Refl -> Refl
shiftPushSizeSubOrd c VarCov x envA envB ev SizeLe s _ r _ = case shiftLiftSizeMonoEv c x s envA envB ev r of Refl -> Refl
shiftPushSizeSubOrd c VarContra x envA envB ev SizeLt _ l _ _ = case shiftLiftSizeMonoEv c x SortSize envB envA ev l of Refl -> Refl
shiftPushSizeSubOrd c VarContra x envA envB ev SizeLe s l _ _ = case shiftLiftSizeMonoEv c x s envB envA ev l of Refl -> Refl

-- | Coherent substitution commutes with 'pushSizeSubOrd'.
substPushSizeSubOrd ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (dir :: VarianceDir) (x :: Nat) (envA :: List Arg) (envB :: List Arg) (ev :: SizeOrdEv) (rel :: SizeOrdRel) (s :: SizeSort) (l :: Ty) (r :: Ty) (ordEv :: SizeOrdEv) ->
    substSizeOrd c (cohEvidence k0 e0) (pushSizeSubOrd dir x envA envB ev rel s l r ordEv)
        :~: pushSizeSubOrd dir x (substArgs c (cohEvidence k0 e0) envA) (substArgs c (cohEvidence k0 e0) envB) (substSizeOrd c (cohEvidence k0 e0) ev) rel s l r (substSizeOrd c (cohEvidence k0 e0) ordEv)
substPushSizeSubOrd c k0 e0 ur VarCov x envA envB ev SizeLt s _ r _ = case substLiftSizeMonoEv c k0 e0 ur x s envA envB ev r of Refl -> Refl
substPushSizeSubOrd c k0 e0 ur VarCov x envA envB ev SizeLe s _ r _ = case substLiftSizeMonoEv c k0 e0 ur x s envA envB ev r of Refl -> Refl
substPushSizeSubOrd c k0 e0 ur VarContra x envA envB ev SizeLt _ l _ _ = case substLiftSizeMonoEv c k0 e0 ur x SortSize envB envA ev l of Refl -> Refl
substPushSizeSubOrd c k0 e0 ur VarContra x envA envB ev SizeLe s l _ _ = case substLiftSizeMonoEv c k0 e0 ur x s envB envA ev l of Refl -> Refl

-- | Shifting commutes with 'pushSizeSubTy'.
shiftPushSizeSubTy ::
    foreach (c :: Nat) (sig :: Sig) (x :: Nat) (dir :: VarianceDir) (envA :: List Arg) (envB :: List Arg) (ev :: SizeOrdEv) (f :: Ty) ->
    shiftSizeSub c (pushSizeSubTy sig x dir envA envB ev f)
        :~: pushSizeSubTy sig x dir (shiftArgs c envA) (shiftArgs c envB) (shiftSizeOrd c ev) f
shiftPushSizeSubTy c sig x dir envA envB ev (TArr tm mf mp h1 h2 a b) = case freshFlagTy x (TArr tm mf mp h1 h2 a b) of
    True -> case shiftParamsDTy Zero c envA (TArr tm mf mp h1 h2 a b) of Refl -> Refl
    False ->
        case shiftParamsDTy Zero c envA mf of
            Refl -> case shiftParamsDTy Zero c envA mp of
                Refl -> case shiftPushSizeSubTy c sig x (flipVarDir dir) envB envA ev a of
                    Refl -> case shiftPushSizeSubTy c sig x dir envA envB ev b of Refl -> Refl
shiftPushSizeSubTy c _ x _ envA envB ev (TDelayed s mf bound fn) = case freshFlagTy x (TDelayed s mf bound fn) of
    True -> case shiftParamsDTy Zero c envA (TDelayed s mf bound fn) of Refl -> Refl
    False ->
        case shiftParamsDTy Zero c envA bound of
            Refl -> case shiftParamsDTy Zero c envB bound of
                Refl -> case shiftParamsDTy Zero c envA fn of
                    Refl -> case shiftLiftSizeMonoEv c x s envB envA ev bound of
                        Refl -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero (substParamsD Zero envA fn)) of
                            Refl -> case shiftShiftTy (LEZero :: LE Zero c) (substParamsD Zero envA fn) of Refl -> Refl
shiftPushSizeSubTy c sig x dir envA envB ev (TApp f1 f2) = case freshFlagTy x (TApp f1 f2) of
    True -> case shiftParamsDTy Zero c envA (TApp f1 f2) of Refl -> Refl
    False -> case tConSpine (TApp f1 f2) of
        IsConSpine d' args -> case splitVaryingArg x args of
            Just sp -> case sp of
                VaryingArgSplit pre' mid' post' -> case declSizeSortAt sig d' (lenTys pre') of
                    Just s' -> case dir of
                        VarCov ->
                            case shiftParamsDTys Zero c envA pre' of
                                Refl -> case shiftParamsDTys Zero c envA post' of
                                    Refl -> case shiftParamsDTy Zero c envA mid' of
                                        Refl -> case shiftParamsDTy Zero c envB mid' of
                                            Refl -> case shiftLiftSizeMonoEv c x s' envA envB ev mid' of Refl -> Refl
                        VarContra ->
                            case shiftParamsDTys Zero c envA pre' of
                                Refl -> case shiftParamsDTys Zero c envA post' of
                                    Refl -> case shiftParamsDTy Zero c envA mid' of
                                        Refl -> case shiftParamsDTy Zero c envB mid' of
                                            Refl -> case shiftLiftSizeMonoEv c x s' envB envA ev mid' of Refl -> Refl
                    Nothing -> case dir of
                        VarCov -> case shiftParamsDTy Zero c envA (TApp f1 f2) of Refl -> Refl
                        VarContra -> case shiftParamsDTy Zero c envA (TApp f1 f2) of Refl -> Refl
            Nothing -> case shiftParamsDTy Zero c envA (TApp f1 f2) of Refl -> Refl
        IsCastSpine -> case shiftParamsDTy Zero c envA (TApp f1 f2) of Refl -> Refl
        NoConSpine -> case shiftParamsDTy Zero c envA (TApp f1 f2) of Refl -> Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TVar y) = case shiftParamsDTy Zero c envA (TVar y) of Refl -> Refl
shiftPushSizeSubTy _ _ _ _ _ _ _ TMatchability = Refl
shiftPushSizeSubTy _ _ _ _ _ _ _ TMultiplicity = Refl
shiftPushSizeSubTy _ _ _ _ _ _ _ TMultOne = Refl
shiftPushSizeSubTy _ _ _ _ _ _ _ TMultMany = Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TMultMul p q) = case shiftParamsDTy Zero c envA (TMultMul p q) of Refl -> Refl
shiftPushSizeSubTy _ _ _ _ _ _ _ TSize = Refl
shiftPushSizeSubTy _ _ _ _ _ _ _ TExtSize = Refl
shiftPushSizeSubTy _ _ _ _ _ _ _ TSize0 = Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TSizeUp i) = case shiftParamsDTy Zero c envA (TSizeUp i) of Refl -> Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TSizeMax i j) = case shiftParamsDTy Zero c envA (TSizeMax i j) of Refl -> Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TSizeFin i) = case shiftParamsDTy Zero c envA (TSizeFin i) of Refl -> Refl
shiftPushSizeSubTy _ _ _ _ _ _ _ TSizeInfty = Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TSizeLt s i j) = case shiftParamsDTy Zero c envA (TSizeLt s i j) of Refl -> Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TSizeLe s i j) = case shiftParamsDTy Zero c envA (TSizeLe s i j) of Refl -> Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TSizeSub a b) = case shiftParamsDTy Zero c envA (TSizeSub a b) of Refl -> Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TSizeArr p b) = case shiftParamsDTy Zero c envA (TSizeArr p b) of Refl -> Refl
shiftPushSizeSubTy _ _ _ _ _ _ _ TSort = Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TTypeHead s r) = case shiftParamsDTy Zero c envA (TTypeHead s r) of Refl -> Refl
shiftPushSizeSubTy _ _ _ _ _ _ _ TLevity = Refl
shiftPushSizeSubTy _ _ _ _ _ _ _ (TLevVal _) = Refl
shiftPushSizeSubTy _ _ _ _ _ _ _ TRuntimeRep = Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TRepBoxed l) = case shiftParamsDTy Zero c envA (TRepBoxed l) of Refl -> Refl
shiftPushSizeSubTy _ _ _ _ _ _ _ (TRepScalar _) = Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TRepTuple rs) = case shiftParamsDTy Zero c envA (TRepTuple rs) of Refl -> Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TRepSum rs) = case shiftParamsDTy Zero c envA (TRepSum rs) of Refl -> Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TStatePrim s) = case shiftParamsDTy Zero c envA (TStatePrim s) of Refl -> Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TUnboxedTuple rs ts) = case shiftParamsDTy Zero c envA (TUnboxedTuple rs ts) of Refl -> Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TUnboxedSum rs ts) = case shiftParamsDTy Zero c envA (TUnboxedSum rs ts) of Refl -> Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TAll tm mf k b) = case shiftParamsDTy Zero c envA (TAll tm mf k b) of Refl -> Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TExists fl k b) = case shiftParamsDTy Zero c envA (TExists fl k b) of Refl -> Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TPi tm vis mp a b) = case shiftParamsDTy Zero c envA (TPi tm vis mp a b) of Refl -> Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TCoArr k1 k2 a b d) = case shiftParamsDTy Zero c envA (TCoArr k1 k2 a b d) of Refl -> Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TCoArrR a b d) = case shiftParamsDTy Zero c envA (TCoArrR a b d) of Refl -> Refl
shiftPushSizeSubTy _ _ _ _ _ _ _ (TCon _) = Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TFam f as) = case shiftParamsDTy Zero c envA (TFam f as) of Refl -> Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (THidden e) = case shiftParamsDTy Zero c envA (THidden e) of Refl -> Refl
shiftPushSizeSubTy _ _ _ _ _ _ _ (TPrim _) = Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TSolo a) = case shiftParamsDTy Zero c envA (TSolo a) of Refl -> Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TCast t kc) = case shiftParamsDTy Zero c envA (TCast t kc) of Refl -> Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TCApp t co) = case shiftParamsDTy Zero c envA (TCApp t co) of Refl -> Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TPro d j ps fs) = case shiftParamsDTy Zero c envA (TPro d j ps fs) of Refl -> Refl
shiftPushSizeSubTy c _ _ _ envA _ _ (TTm e) = case shiftParamsDTy Zero c envA (TTm e) of Refl -> Refl

-- | Coherent substitution commutes with 'pushSizeSubTy'.
substPushSizeSubTy ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (sig :: Sig) (x :: Nat) (dir :: VarianceDir) (envA :: List Arg) (envB :: List Arg) (ev :: SizeOrdEv) (f :: Ty) ->
    substSizeSub c (cohEvidence k0 e0) (pushSizeSubTy sig x dir envA envB ev f)
        :~: pushSizeSubTy sig x dir (substArgs c (cohEvidence k0 e0) envA) (substArgs c (cohEvidence k0 e0) envB) (substSizeOrd c (cohEvidence k0 e0) ev) f
substPushSizeSubTy c k0 e0 ur sig x dir envA envB ev (TArr tm mf mp h1 h2 a b) = case freshFlagTy x (TArr tm mf mp h1 h2 a b) of
    True -> case substParamsDUTy Zero c k0 e0 ur envA (TArr tm mf mp h1 h2 a b) of Refl -> Refl
    False ->
        case substParamsDUTy Zero c k0 e0 ur envA mf of
            Refl -> case substParamsDUTy Zero c k0 e0 ur envA mp of
                Refl -> case substPushSizeSubTy c k0 e0 ur sig x (flipVarDir dir) envB envA ev a of
                    Refl -> case substPushSizeSubTy c k0 e0 ur sig x dir envA envB ev b of Refl -> Refl
substPushSizeSubTy c k0 e0 ur _ x _ envA envB ev (TDelayed s mf bound fn) = case freshFlagTy x (TDelayed s mf bound fn) of
    True -> case substParamsDUTy Zero c k0 e0 ur envA (TDelayed s mf bound fn) of Refl -> Refl
    False ->
        case substParamsDUTy Zero c k0 e0 ur envA bound of
            Refl -> case substParamsDUTy Zero c k0 e0 ur envB bound of
                Refl -> case substParamsDUTy Zero c k0 e0 ur envA fn of
                    Refl -> case substLiftSizeMonoEv c k0 e0 ur x s envB envA ev bound of
                        Refl -> case shiftSubstTy Zero (Succ c) LEZero (shiftRepl Zero (cohEvidence k0 e0)) (shiftTy Zero (substParamsD Zero envA fn)) of
                            Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) (substParamsD Zero envA fn) of Refl -> Refl
substPushSizeSubTy c k0 e0 ur sig x dir envA envB ev (TApp f1 f2) = case freshFlagTy x (TApp f1 f2) of
    True -> case substParamsDUTy Zero c k0 e0 ur envA (TApp f1 f2) of Refl -> Refl
    False -> case tConSpine (TApp f1 f2) of
        IsConSpine d' args -> case splitVaryingArg x args of
            Just sp -> case sp of
                VaryingArgSplit pre' mid' post' -> case declSizeSortAt sig d' (lenTys pre') of
                    Just s' -> case dir of
                        VarCov ->
                            case substParamsDUTys Zero c k0 e0 ur envA pre' of
                                Refl -> case substParamsDUTys Zero c k0 e0 ur envA post' of
                                    Refl -> case substParamsDUTy Zero c k0 e0 ur envA mid' of
                                        Refl -> case substParamsDUTy Zero c k0 e0 ur envB mid' of
                                            Refl -> case substLiftSizeMonoEv c k0 e0 ur x s' envA envB ev mid' of Refl -> Refl
                        VarContra ->
                            case substParamsDUTys Zero c k0 e0 ur envA pre' of
                                Refl -> case substParamsDUTys Zero c k0 e0 ur envA post' of
                                    Refl -> case substParamsDUTy Zero c k0 e0 ur envA mid' of
                                        Refl -> case substParamsDUTy Zero c k0 e0 ur envB mid' of
                                            Refl -> case substLiftSizeMonoEv c k0 e0 ur x s' envB envA ev mid' of Refl -> Refl
                    Nothing -> case dir of
                        VarCov -> case substParamsDUTy Zero c k0 e0 ur envA (TApp f1 f2) of Refl -> Refl
                        VarContra -> case substParamsDUTy Zero c k0 e0 ur envA (TApp f1 f2) of Refl -> Refl
            Nothing -> case substParamsDUTy Zero c k0 e0 ur envA (TApp f1 f2) of Refl -> Refl
        IsCastSpine -> case substParamsDUTy Zero c k0 e0 ur envA (TApp f1 f2) of Refl -> Refl
        NoConSpine -> case substParamsDUTy Zero c k0 e0 ur envA (TApp f1 f2) of Refl -> Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TVar y) = case substParamsDUTy Zero c k0 e0 ur envA (TVar y) of Refl -> Refl
substPushSizeSubTy _ _ _ _ _ _ _ _ _ _ TMatchability = Refl
substPushSizeSubTy _ _ _ _ _ _ _ _ _ _ TMultiplicity = Refl
substPushSizeSubTy _ _ _ _ _ _ _ _ _ _ TMultOne = Refl
substPushSizeSubTy _ _ _ _ _ _ _ _ _ _ TMultMany = Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TMultMul p q) = case substParamsDUTy Zero c k0 e0 ur envA (TMultMul p q) of Refl -> Refl
substPushSizeSubTy _ _ _ _ _ _ _ _ _ _ TSize = Refl
substPushSizeSubTy _ _ _ _ _ _ _ _ _ _ TExtSize = Refl
substPushSizeSubTy _ _ _ _ _ _ _ _ _ _ TSize0 = Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TSizeUp i) = case substParamsDUTy Zero c k0 e0 ur envA (TSizeUp i) of Refl -> Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TSizeMax i j) = case substParamsDUTy Zero c k0 e0 ur envA (TSizeMax i j) of Refl -> Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TSizeFin i) = case substParamsDUTy Zero c k0 e0 ur envA (TSizeFin i) of Refl -> Refl
substPushSizeSubTy _ _ _ _ _ _ _ _ _ _ TSizeInfty = Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TSizeLt s i j) = case substParamsDUTy Zero c k0 e0 ur envA (TSizeLt s i j) of Refl -> Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TSizeLe s i j) = case substParamsDUTy Zero c k0 e0 ur envA (TSizeLe s i j) of Refl -> Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TSizeSub a b) = case substParamsDUTy Zero c k0 e0 ur envA (TSizeSub a b) of Refl -> Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TSizeArr p b) = case substParamsDUTy Zero c k0 e0 ur envA (TSizeArr p b) of Refl -> Refl
substPushSizeSubTy _ _ _ _ _ _ _ _ _ _ TSort = Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TTypeHead s r) = case substParamsDUTy Zero c k0 e0 ur envA (TTypeHead s r) of Refl -> Refl
substPushSizeSubTy _ _ _ _ _ _ _ _ _ _ TLevity = Refl
substPushSizeSubTy _ _ _ _ _ _ _ _ _ _ (TLevVal _) = Refl
substPushSizeSubTy _ _ _ _ _ _ _ _ _ _ TRuntimeRep = Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TRepBoxed l) = case substParamsDUTy Zero c k0 e0 ur envA (TRepBoxed l) of Refl -> Refl
substPushSizeSubTy _ _ _ _ _ _ _ _ _ _ (TRepScalar _) = Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TRepTuple rs) = case substParamsDUTy Zero c k0 e0 ur envA (TRepTuple rs) of Refl -> Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TRepSum rs) = case substParamsDUTy Zero c k0 e0 ur envA (TRepSum rs) of Refl -> Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TStatePrim s) = case substParamsDUTy Zero c k0 e0 ur envA (TStatePrim s) of Refl -> Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TUnboxedTuple rs ts) = case substParamsDUTy Zero c k0 e0 ur envA (TUnboxedTuple rs ts) of Refl -> Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TUnboxedSum rs ts) = case substParamsDUTy Zero c k0 e0 ur envA (TUnboxedSum rs ts) of Refl -> Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TAll tm mf k b) = case substParamsDUTy Zero c k0 e0 ur envA (TAll tm mf k b) of Refl -> Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TExists fl k b) = case substParamsDUTy Zero c k0 e0 ur envA (TExists fl k b) of Refl -> Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TPi tm vis mp a b) = case substParamsDUTy Zero c k0 e0 ur envA (TPi tm vis mp a b) of Refl -> Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TCoArr k1 k2 a b d) = case substParamsDUTy Zero c k0 e0 ur envA (TCoArr k1 k2 a b d) of Refl -> Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TCoArrR a b d) = case substParamsDUTy Zero c k0 e0 ur envA (TCoArrR a b d) of Refl -> Refl
substPushSizeSubTy _ _ _ _ _ _ _ _ _ _ (TCon _) = Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TFam f as) = case substParamsDUTy Zero c k0 e0 ur envA (TFam f as) of Refl -> Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (THidden e) = case substParamsDUTy Zero c k0 e0 ur envA (THidden e) of Refl -> Refl
substPushSizeSubTy _ _ _ _ _ _ _ _ _ _ (TPrim _) = Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TSolo a) = case substParamsDUTy Zero c k0 e0 ur envA (TSolo a) of Refl -> Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TCast t kc) = case substParamsDUTy Zero c k0 e0 ur envA (TCast t kc) of Refl -> Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TCApp t co) = case substParamsDUTy Zero c k0 e0 ur envA (TCApp t co) of Refl -> Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TPro d j ps fs) = case substParamsDUTy Zero c k0 e0 ur envA (TPro d j ps fs) of Refl -> Refl
substPushSizeSubTy c k0 e0 ur _ _ _ envA _ _ (TTm e) = case substParamsDUTy Zero c k0 e0 ur envA (TTm e) of Refl -> Refl

-- | Shifting commutes with 'pushSizeSubKos'.
shiftPushSizeSubKos ::
    foreach (c :: Nat) (dir :: VarianceDir) (x :: Nat) (envA :: List Arg) (envB :: List Arg) (ev :: SizeOrdEv) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    shiftRArgs c (pushSizeSubKos dir x envA envB ev slots xs kos es)
        :~: pushSizeSubKos dir x (shiftArgs c envA) (shiftArgs c envB) (shiftSizeOrd c ev) slots (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es)
shiftPushSizeSubKos _ _ _ _ _ _ [] _ _ _ = Refl
shiftPushSizeSubKos c dir x envA envB ev (SEx _ : slots) (ty : xs) kos es =
    shiftPushSizeSubKos c dir (Succ x) (ArgTy ty : envA) (ArgTy ty : envB) ev slots xs kos es
shiftPushSizeSubKos c dir x envA envB ev (SEx _ : slots) [] kos es =
    shiftPushSizeSubKos c dir (Succ x) envA envB ev slots [] kos es
shiftPushSizeSubKos c dir x envA envB ev (SEq _ _ _ : slots) xs (RANom co : kos) es =
    case shiftPushSizeSubKos c dir (Succ x) (ArgCo co : envA) (ArgCo co : envB) ev slots xs kos es of Refl -> Refl
shiftPushSizeSubKos c dir x envA envB ev (SEq _ _ _ : slots) xs (RARep _ : kos) es =
    case shiftPushSizeSubKos c dir (Succ x) envA envB ev slots xs kos es of Refl -> Refl
shiftPushSizeSubKos c dir x envA envB ev (SEq _ _ _ : slots) xs (RAPhant _ _ : kos) es =
    case shiftPushSizeSubKos c dir (Succ x) envA envB ev slots xs kos es of Refl -> Refl
shiftPushSizeSubKos c dir x envA envB ev (SEq _ _ _ : slots) xs (RASizeOrd _ : kos) es =
    case shiftPushSizeSubKos c dir (Succ x) envA envB ev slots xs kos es of Refl -> Refl
shiftPushSizeSubKos c dir x envA envB ev (SEq _ _ _ : slots) xs (RASizeSub _ : kos) es =
    case shiftPushSizeSubKos c dir (Succ x) envA envB ev slots xs kos es of Refl -> Refl
shiftPushSizeSubKos _ _ _ _ _ _ (SEq _ _ _ : _) _ [] _ = Refl
shiftPushSizeSubKos c dir x envA envB ev (SEqR _ : slots) xs (_ : kos) es =
    case shiftPushSizeSubKos c dir x envA envB ev slots xs kos es of Refl -> Refl
shiftPushSizeSubKos _ _ _ _ _ _ (SEqR _ : _) _ [] _ = Refl
shiftPushSizeSubKos c dir x envA envB ev (SPrimField _ : slots) xs kos (_ : es) =
    shiftPushSizeSubKos c dir x envA envB ev slots xs kos es
shiftPushSizeSubKos c dir x envA envB ev (SPrimField _ : slots) xs kos [] =
    shiftPushSizeSubKos c dir x envA envB ev slots xs kos []
shiftPushSizeSubKos c dir x envA envB ev (SSizeOrd rel s l r : slots) xs (RASizeOrd ordEv : kos) es =
    case shiftPushSizeSubOrd c dir x envA envB ev rel s l r ordEv of
        Refl -> case shiftPushSizeSubKos c dir x envA envB ev slots xs kos es of Refl -> Refl
shiftPushSizeSubKos c dir x envA envB ev (SSizeOrd _ _ _ _ : slots) xs (RANom _ : kos) es =
    case shiftPushSizeSubKos c dir x envA envB ev slots xs kos es of Refl -> Refl
shiftPushSizeSubKos c dir x envA envB ev (SSizeOrd _ _ _ _ : slots) xs (RARep _ : kos) es =
    case shiftPushSizeSubKos c dir x envA envB ev slots xs kos es of Refl -> Refl
shiftPushSizeSubKos c dir x envA envB ev (SSizeOrd _ _ _ _ : slots) xs (RAPhant _ _ : kos) es =
    case shiftPushSizeSubKos c dir x envA envB ev slots xs kos es of Refl -> Refl
shiftPushSizeSubKos c dir x envA envB ev (SSizeOrd _ _ _ _ : slots) xs (RASizeSub _ : kos) es =
    case shiftPushSizeSubKos c dir x envA envB ev slots xs kos es of Refl -> Refl
shiftPushSizeSubKos _ _ _ _ _ _ (SSizeOrd _ _ _ _ : _) _ [] _ = Refl
shiftPushSizeSubKos c dir x envA envB ev (SField _ _ : slots) xs kos (e : es) =
    case shiftReflect c e of
        Refl -> shiftPushSizeSubKos c dir (Succ x) (ArgTy (reflect e) : envA) (ArgTy (reflect e) : envB) ev slots xs kos es
shiftPushSizeSubKos c dir x envA envB ev (SField _ _ : slots) xs kos [] =
    shiftPushSizeSubKos c dir (Succ x) envA envB ev slots xs kos []

-- | Coherent substitution commutes with 'pushSizeSubKos'.
substPushSizeSubKos ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (dir :: VarianceDir) (x :: Nat) (envA :: List Arg) (envB :: List Arg) (ev :: SizeOrdEv) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    substRArgs c (cohEvidence k0 e0) (pushSizeSubKos dir x envA envB ev slots xs kos es)
        :~: pushSizeSubKos dir x (substArgs c (cohEvidence k0 e0) envA) (substArgs c (cohEvidence k0 e0) envB) (substSizeOrd c (cohEvidence k0 e0) ev) slots (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es)
substPushSizeSubKos _ _ _ _ _ _ _ _ _ [] _ _ _ = Refl
substPushSizeSubKos c k0 e0 ur dir x envA envB ev (SEx _ : slots) (ty : xs) kos es =
    substPushSizeSubKos c k0 e0 ur dir (Succ x) (ArgTy ty : envA) (ArgTy ty : envB) ev slots xs kos es
substPushSizeSubKos c k0 e0 ur dir x envA envB ev (SEx _ : slots) [] kos es =
    substPushSizeSubKos c k0 e0 ur dir (Succ x) envA envB ev slots [] kos es
substPushSizeSubKos c k0 e0 ur dir x envA envB ev (SEq _ _ _ : slots) xs (RANom co : kos) es =
    case substPushSizeSubKos c k0 e0 ur dir (Succ x) (ArgCo co : envA) (ArgCo co : envB) ev slots xs kos es of Refl -> Refl
substPushSizeSubKos c k0 e0 ur dir x envA envB ev (SEq _ _ _ : slots) xs (RARep _ : kos) es =
    case substPushSizeSubKos c k0 e0 ur dir (Succ x) envA envB ev slots xs kos es of Refl -> Refl
substPushSizeSubKos c k0 e0 ur dir x envA envB ev (SEq _ _ _ : slots) xs (RAPhant _ _ : kos) es =
    case substPushSizeSubKos c k0 e0 ur dir (Succ x) envA envB ev slots xs kos es of Refl -> Refl
substPushSizeSubKos c k0 e0 ur dir x envA envB ev (SEq _ _ _ : slots) xs (RASizeOrd _ : kos) es =
    case substPushSizeSubKos c k0 e0 ur dir (Succ x) envA envB ev slots xs kos es of Refl -> Refl
substPushSizeSubKos c k0 e0 ur dir x envA envB ev (SEq _ _ _ : slots) xs (RASizeSub _ : kos) es =
    case substPushSizeSubKos c k0 e0 ur dir (Succ x) envA envB ev slots xs kos es of Refl -> Refl
substPushSizeSubKos _ _ _ _ _ _ _ _ _ (SEq _ _ _ : _) _ [] _ = Refl
substPushSizeSubKos c k0 e0 ur dir x envA envB ev (SEqR _ : slots) xs (_ : kos) es =
    case substPushSizeSubKos c k0 e0 ur dir x envA envB ev slots xs kos es of Refl -> Refl
substPushSizeSubKos _ _ _ _ _ _ _ _ _ (SEqR _ : _) _ [] _ = Refl
substPushSizeSubKos c k0 e0 ur dir x envA envB ev (SPrimField _ : slots) xs kos (_ : es) =
    substPushSizeSubKos c k0 e0 ur dir x envA envB ev slots xs kos es
substPushSizeSubKos c k0 e0 ur dir x envA envB ev (SPrimField _ : slots) xs kos [] =
    substPushSizeSubKos c k0 e0 ur dir x envA envB ev slots xs kos []
substPushSizeSubKos c k0 e0 ur dir x envA envB ev (SSizeOrd rel s l r : slots) xs (RASizeOrd ordEv : kos) es =
    case substPushSizeSubOrd c k0 e0 ur dir x envA envB ev rel s l r ordEv of
        Refl -> case substPushSizeSubKos c k0 e0 ur dir x envA envB ev slots xs kos es of Refl -> Refl
substPushSizeSubKos c k0 e0 ur dir x envA envB ev (SSizeOrd _ _ _ _ : slots) xs (RANom _ : kos) es =
    case substPushSizeSubKos c k0 e0 ur dir x envA envB ev slots xs kos es of Refl -> Refl
substPushSizeSubKos c k0 e0 ur dir x envA envB ev (SSizeOrd _ _ _ _ : slots) xs (RARep _ : kos) es =
    case substPushSizeSubKos c k0 e0 ur dir x envA envB ev slots xs kos es of Refl -> Refl
substPushSizeSubKos c k0 e0 ur dir x envA envB ev (SSizeOrd _ _ _ _ : slots) xs (RAPhant _ _ : kos) es =
    case substPushSizeSubKos c k0 e0 ur dir x envA envB ev slots xs kos es of Refl -> Refl
substPushSizeSubKos c k0 e0 ur dir x envA envB ev (SSizeOrd _ _ _ _ : slots) xs (RASizeSub _ : kos) es =
    case substPushSizeSubKos c k0 e0 ur dir x envA envB ev slots xs kos es of Refl -> Refl
substPushSizeSubKos _ _ _ _ _ _ _ _ _ (SSizeOrd _ _ _ _ : _) _ [] _ = Refl
substPushSizeSubKos c k0 e0 ur dir x envA envB ev (SField _ _ : slots) xs kos (e : es) =
    case substReflect c k0 e0 e of
        Refl -> substPushSizeSubKos c k0 e0 ur dir (Succ x) (ArgTy (reflect e) : envA) (ArgTy (reflect e) : envB) ev slots xs kos es
substPushSizeSubKos c k0 e0 ur dir x envA envB ev (SField _ _ : slots) xs kos [] =
    substPushSizeSubKos c k0 e0 ur dir (Succ x) envA envB ev slots xs kos []

-- | Shifting commutes with 'pushSizeSubEs'.
shiftPushSizeSubEs ::
    foreach (c :: Nat) (sig :: Sig) (dir :: VarianceDir) (x :: Nat) (envA :: List Arg) (envB :: List Arg) (ev :: SizeOrdEv) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    shiftEs c (pushSizeSubEs sig dir x envA envB ev slots xs kos es)
        :~: pushSizeSubEs sig dir x (shiftArgs c envA) (shiftArgs c envB) (shiftSizeOrd c ev) slots (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es)
shiftPushSizeSubEs _ _ _ _ _ _ _ [] _ _ _ = Refl
shiftPushSizeSubEs c sig dir x envA envB ev (SEx _ : slots) (ty : xs) kos es =
    shiftPushSizeSubEs c sig dir (Succ x) (ArgTy ty : envA) (ArgTy ty : envB) ev slots xs kos es
shiftPushSizeSubEs c sig dir x envA envB ev (SEx _ : slots) [] kos es =
    shiftPushSizeSubEs c sig dir (Succ x) envA envB ev slots [] kos es
shiftPushSizeSubEs c sig dir x envA envB ev (SEq _ _ _ : slots) xs (RANom co : kos) es =
    shiftPushSizeSubEs c sig dir (Succ x) (ArgCo co : envA) (ArgCo co : envB) ev slots xs kos es
shiftPushSizeSubEs c sig dir x envA envB ev (SEq _ _ _ : slots) xs (RARep _ : kos) es =
    shiftPushSizeSubEs c sig dir (Succ x) envA envB ev slots xs kos es
shiftPushSizeSubEs c sig dir x envA envB ev (SEq _ _ _ : slots) xs (RAPhant _ _ : kos) es =
    shiftPushSizeSubEs c sig dir (Succ x) envA envB ev slots xs kos es
shiftPushSizeSubEs c sig dir x envA envB ev (SEq _ _ _ : slots) xs (RASizeOrd _ : kos) es =
    shiftPushSizeSubEs c sig dir (Succ x) envA envB ev slots xs kos es
shiftPushSizeSubEs c sig dir x envA envB ev (SEq _ _ _ : slots) xs (RASizeSub _ : kos) es =
    shiftPushSizeSubEs c sig dir (Succ x) envA envB ev slots xs kos es
shiftPushSizeSubEs c sig dir x envA envB ev (SEq _ _ _ : slots) xs [] es =
    shiftPushSizeSubEs c sig dir (Succ x) envA envB ev slots xs [] es
shiftPushSizeSubEs c sig dir x envA envB ev (SEqR _ : slots) xs (_ : kos) es =
    shiftPushSizeSubEs c sig dir x envA envB ev slots xs kos es
shiftPushSizeSubEs c sig dir x envA envB ev (SEqR _ : slots) xs [] es =
    shiftPushSizeSubEs c sig dir x envA envB ev slots xs [] es
shiftPushSizeSubEs c sig dir x envA envB ev (SPrimField _ : slots) xs kos (_ : es) =
    case shiftPushSizeSubEs c sig dir x envA envB ev slots xs kos es of Refl -> Refl
shiftPushSizeSubEs _ _ _ _ _ _ _ (SPrimField _ : _) _ _ [] = Refl
shiftPushSizeSubEs c sig dir x envA envB ev (SSizeOrd _ _ _ _ : slots) xs (_ : kos) es =
    shiftPushSizeSubEs c sig dir x envA envB ev slots xs kos es
shiftPushSizeSubEs c sig dir x envA envB ev (SSizeOrd _ _ _ _ : slots) xs [] es =
    shiftPushSizeSubEs c sig dir x envA envB ev slots xs [] es
shiftPushSizeSubEs c sig dir x envA envB ev (SField _ f : slots) xs kos (e : es) =
    case freshFlagTy x f of
        True -> case shiftReflect c e of
            Refl -> case shiftPushSizeSubEs c sig dir (Succ x) (ArgTy (reflect e) : envA) (ArgTy (reflect e) : envB) ev slots xs kos es of Refl -> Refl
        False -> case shiftPushSizeSubTy c sig x dir envA envB ev f of
            Refl -> case shiftReflect c e of
                Refl -> case shiftPushSizeSubEs c sig dir (Succ x) (ArgTy (reflect e) : envA) (ArgTy (reflect e) : envB) ev slots xs kos es of Refl -> Refl
shiftPushSizeSubEs _ _ _ _ _ _ _ (SField _ _ : _) _ _ [] = Refl

-- | Coherent substitution commutes with 'pushSizeSubEs'.
substPushSizeSubEs ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (sig :: Sig) (dir :: VarianceDir) (x :: Nat) (envA :: List Arg) (envB :: List Arg) (ev :: SizeOrdEv) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    substEs c (cohEvidence k0 e0) (pushSizeSubEs sig dir x envA envB ev slots xs kos es)
        :~: pushSizeSubEs sig dir x (substArgs c (cohEvidence k0 e0) envA) (substArgs c (cohEvidence k0 e0) envB) (substSizeOrd c (cohEvidence k0 e0) ev) slots (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es)
substPushSizeSubEs _ _ _ _ _ _ _ _ _ _ [] _ _ _ = Refl
substPushSizeSubEs c k0 e0 ur sig dir x envA envB ev (SEx _ : slots) (ty : xs) kos es =
    substPushSizeSubEs c k0 e0 ur sig dir (Succ x) (ArgTy ty : envA) (ArgTy ty : envB) ev slots xs kos es
substPushSizeSubEs c k0 e0 ur sig dir x envA envB ev (SEx _ : slots) [] kos es =
    substPushSizeSubEs c k0 e0 ur sig dir (Succ x) envA envB ev slots [] kos es
substPushSizeSubEs c k0 e0 ur sig dir x envA envB ev (SEq _ _ _ : slots) xs (RANom co : kos) es =
    substPushSizeSubEs c k0 e0 ur sig dir (Succ x) (ArgCo co : envA) (ArgCo co : envB) ev slots xs kos es
substPushSizeSubEs c k0 e0 ur sig dir x envA envB ev (SEq _ _ _ : slots) xs (RARep _ : kos) es =
    substPushSizeSubEs c k0 e0 ur sig dir (Succ x) envA envB ev slots xs kos es
substPushSizeSubEs c k0 e0 ur sig dir x envA envB ev (SEq _ _ _ : slots) xs (RAPhant _ _ : kos) es =
    substPushSizeSubEs c k0 e0 ur sig dir (Succ x) envA envB ev slots xs kos es
substPushSizeSubEs c k0 e0 ur sig dir x envA envB ev (SEq _ _ _ : slots) xs (RASizeOrd _ : kos) es =
    substPushSizeSubEs c k0 e0 ur sig dir (Succ x) envA envB ev slots xs kos es
substPushSizeSubEs c k0 e0 ur sig dir x envA envB ev (SEq _ _ _ : slots) xs (RASizeSub _ : kos) es =
    substPushSizeSubEs c k0 e0 ur sig dir (Succ x) envA envB ev slots xs kos es
substPushSizeSubEs c k0 e0 ur sig dir x envA envB ev (SEq _ _ _ : slots) xs [] es =
    substPushSizeSubEs c k0 e0 ur sig dir (Succ x) envA envB ev slots xs [] es
substPushSizeSubEs c k0 e0 ur sig dir x envA envB ev (SEqR _ : slots) xs (_ : kos) es =
    substPushSizeSubEs c k0 e0 ur sig dir x envA envB ev slots xs kos es
substPushSizeSubEs c k0 e0 ur sig dir x envA envB ev (SEqR _ : slots) xs [] es =
    substPushSizeSubEs c k0 e0 ur sig dir x envA envB ev slots xs [] es
substPushSizeSubEs c k0 e0 ur sig dir x envA envB ev (SPrimField _ : slots) xs kos (_ : es) =
    case substPushSizeSubEs c k0 e0 ur sig dir x envA envB ev slots xs kos es of Refl -> Refl
substPushSizeSubEs _ _ _ _ _ _ _ _ _ _ (SPrimField _ : _) _ _ [] = Refl
substPushSizeSubEs c k0 e0 ur sig dir x envA envB ev (SSizeOrd _ _ _ _ : slots) xs (_ : kos) es =
    substPushSizeSubEs c k0 e0 ur sig dir x envA envB ev slots xs kos es
substPushSizeSubEs c k0 e0 ur sig dir x envA envB ev (SSizeOrd _ _ _ _ : slots) xs [] es =
    substPushSizeSubEs c k0 e0 ur sig dir x envA envB ev slots xs [] es
substPushSizeSubEs c k0 e0 ur sig dir x envA envB ev (SField _ f : slots) xs kos (e : es) =
    case freshFlagTy x f of
        True -> case substReflect c k0 e0 e of
            Refl -> case substPushSizeSubEs c k0 e0 ur sig dir (Succ x) (ArgTy (reflect e) : envA) (ArgTy (reflect e) : envB) ev slots xs kos es of Refl -> Refl
        False -> case substPushSizeSubTy c k0 e0 ur sig x dir envA envB ev f of
            Refl -> case substReflect c k0 e0 e of
                Refl -> case substPushSizeSubEs c k0 e0 ur sig dir (Succ x) (ArgTy (reflect e) : envA) (ArgTy (reflect e) : envB) ev slots xs kos es of Refl -> Refl
substPushSizeSubEs _ _ _ _ _ _ _ _ _ _ (SField _ _ : _) _ _ [] = Refl

-- | Shifting commutes with 'pushCloseCoXs'.
shiftPushCloseCoXs ::
    foreach (c :: Nat) (plan :: List CloseCoSlot) (ord :: List SlotTag) (xs :: List Ty) ->
    shiftTys c (pushCloseCoXs plan ord xs) :~: pushCloseCoXs (shiftCloseCoSlots c plan) ord (shiftTys (Succ c) xs)
shiftPushCloseCoXs _ [] _ _ = Refl
shiftPushCloseCoXs _ (_ : _) [] _ = Refl
shiftPushCloseCoXs c (_ : plan) (TagTy : ord) (x : xs) =
    case shiftInstTy Zero c LEZero (typeRepl TSize0) x of
        Refl -> case shiftPushCloseCoXs c plan ord xs of Refl -> Refl
shiftPushCloseCoXs c (_ : plan) (TagTy : ord) [] = shiftPushCloseCoXs c plan ord []
shiftPushCloseCoXs c (_ : plan) (TagTyK : ord) (x : xs) =
    case shiftInstTy Zero c LEZero (typeRepl TSize0) x of
        Refl -> case shiftPushCloseCoXs c plan ord xs of Refl -> Refl
shiftPushCloseCoXs c (_ : plan) (TagTyK : ord) [] = shiftPushCloseCoXs c plan ord []
shiftPushCloseCoXs c (_ : plan) (TagTyArr : ord) (x : xs) =
    case shiftInstTy Zero c LEZero (typeRepl TSize0) x of
        Refl -> case shiftPushCloseCoXs c plan ord xs of Refl -> Refl
shiftPushCloseCoXs c (_ : plan) (TagTyArr : ord) [] = shiftPushCloseCoXs c plan ord []
shiftPushCloseCoXs c (_ : plan) (TagCo : ord) xs = shiftPushCloseCoXs c plan ord xs
shiftPushCloseCoXs c (_ : plan) (TagTm : ord) xs = shiftPushCloseCoXs c plan ord xs
shiftPushCloseCoXs c (_ : plan) (TagPrim : ord) xs = shiftPushCloseCoXs c plan ord xs

-- | Substitution commutes with 'pushCloseCoXs'.
substPushCloseCoXs ::
    foreach (c :: Nat) (s :: Repl) (plan :: List CloseCoSlot) (ord :: List SlotTag) (xs :: List Ty) ->
    substTys c s (pushCloseCoXs plan ord xs) :~: pushCloseCoXs (substCloseCoSlots c s plan) ord (substTys (Succ c) (shiftRepl Zero s) xs)
substPushCloseCoXs _ _ [] _ _ = Refl
substPushCloseCoXs _ _ (_ : _) [] _ = Refl
substPushCloseCoXs c s (_ : plan) (TagTy : ord) (x : xs) =
    case substSubstTy Zero c LEZero s (typeRepl TSize0) x of
        Refl -> case substPushCloseCoXs c s plan ord xs of Refl -> Refl
substPushCloseCoXs c s (_ : plan) (TagTy : ord) [] = substPushCloseCoXs c s plan ord []
substPushCloseCoXs c s (_ : plan) (TagTyK : ord) (x : xs) =
    case substSubstTy Zero c LEZero s (typeRepl TSize0) x of
        Refl -> case substPushCloseCoXs c s plan ord xs of Refl -> Refl
substPushCloseCoXs c s (_ : plan) (TagTyK : ord) [] = substPushCloseCoXs c s plan ord []
substPushCloseCoXs c s (_ : plan) (TagTyArr : ord) (x : xs) =
    case substSubstTy Zero c LEZero s (typeRepl TSize0) x of
        Refl -> case substPushCloseCoXs c s plan ord xs of Refl -> Refl
substPushCloseCoXs c s (_ : plan) (TagTyArr : ord) [] = substPushCloseCoXs c s plan ord []
substPushCloseCoXs c s (_ : plan) (TagCo : ord) xs = substPushCloseCoXs c s plan ord xs
substPushCloseCoXs c s (_ : plan) (TagTm : ord) xs = substPushCloseCoXs c s plan ord xs
substPushCloseCoXs c s (_ : plan) (TagPrim : ord) xs = substPushCloseCoXs c s plan ord xs

-- | Shifting commutes with 'pushCloseCoKos'.
shiftPushCloseCoKos ::
    foreach (c :: Nat) (plan :: List CloseCoSlot) (ord :: List SlotTag) (kos :: List RArg) ->
    shiftRArgs c (pushCloseCoKos plan ord kos) :~: pushCloseCoKos (shiftCloseCoSlots c plan) ord (shiftRArgs (Succ c) kos)
shiftPushCloseCoKos _ [] _ _ = Refl
shiftPushCloseCoKos _ (_ : _) [] _ = Refl
shiftPushCloseCoKos c (_ : plan) (TagTy : ord) kos = shiftPushCloseCoKos c plan ord kos
shiftPushCloseCoKos c (_ : plan) (TagTyK : ord) kos = shiftPushCloseCoKos c plan ord kos
shiftPushCloseCoKos c (_ : plan) (TagTyArr : ord) kos = shiftPushCloseCoKos c plan ord kos
shiftPushCloseCoKos c (_ : plan) (TagCo : ord) (k : kos) =
    case shiftInstRArg Zero c LEZero (typeRepl TSize0) k of
        Refl -> case shiftPushCloseCoKos c plan ord kos of Refl -> Refl
shiftPushCloseCoKos c (_ : plan) (TagCo : ord) [] = shiftPushCloseCoKos c plan ord []
shiftPushCloseCoKos c (_ : plan) (TagTm : ord) kos = shiftPushCloseCoKos c plan ord kos
shiftPushCloseCoKos c (_ : plan) (TagPrim : ord) kos = shiftPushCloseCoKos c plan ord kos

-- | Substitution commutes with 'pushCloseCoKos'.
substPushCloseCoKos ::
    foreach (c :: Nat) (s :: Repl) (plan :: List CloseCoSlot) (ord :: List SlotTag) (kos :: List RArg) ->
    substRArgs c s (pushCloseCoKos plan ord kos) :~: pushCloseCoKos (substCloseCoSlots c s plan) ord (substRArgs (Succ c) (shiftRepl Zero s) kos)
substPushCloseCoKos _ _ [] _ _ = Refl
substPushCloseCoKos _ _ (_ : _) [] _ = Refl
substPushCloseCoKos c s (_ : plan) (TagTy : ord) kos = substPushCloseCoKos c s plan ord kos
substPushCloseCoKos c s (_ : plan) (TagTyK : ord) kos = substPushCloseCoKos c s plan ord kos
substPushCloseCoKos c s (_ : plan) (TagTyArr : ord) kos = substPushCloseCoKos c s plan ord kos
substPushCloseCoKos c s (_ : plan) (TagCo : ord) (k : kos) =
    case substSubstRArg Zero c LEZero s (typeRepl TSize0) k of
        Refl -> case substPushCloseCoKos c s plan ord kos of Refl -> Refl
substPushCloseCoKos c s (_ : plan) (TagCo : ord) [] = substPushCloseCoKos c s plan ord []
substPushCloseCoKos c s (_ : plan) (TagTm : ord) kos = substPushCloseCoKos c s plan ord kos
substPushCloseCoKos c s (_ : plan) (TagPrim : ord) kos = substPushCloseCoKos c s plan ord kos

-- | Shifting commutes with 'pushCloseCoEs'.
shiftPushCloseCoEs ::
    foreach (c :: Nat) (plan :: List CloseCoSlot) (ord :: List SlotTag) (es :: List Expr) ->
    shiftEs c (pushCloseCoEs plan ord es) :~: pushCloseCoEs (shiftCloseCoSlots c plan) ord (shiftEs (Succ c) es)
shiftPushCloseCoEs _ [] _ _ = Refl
shiftPushCloseCoEs _ (_ : _) [] _ = Refl
shiftPushCloseCoEs c (_ : plan) (TagTy : ord) es = shiftPushCloseCoEs c plan ord es
shiftPushCloseCoEs c (_ : plan) (TagTyK : ord) es = shiftPushCloseCoEs c plan ord es
shiftPushCloseCoEs c (_ : plan) (TagTyArr : ord) es = shiftPushCloseCoEs c plan ord es
shiftPushCloseCoEs c (_ : plan) (TagCo : ord) es = shiftPushCloseCoEs c plan ord es
shiftPushCloseCoEs c (_ : plan) (TagPrim : ord) (e : es) =
    case shiftInstE Zero c LEZero (typeRepl TSize0) e of
        Refl -> case shiftPushCloseCoEs c plan ord es of Refl -> Refl
shiftPushCloseCoEs c (_ : plan) (TagPrim : ord) [] = shiftPushCloseCoEs c plan ord []
shiftPushCloseCoEs c (CCSlotFresh : plan) (TagTm : ord) (e : es) =
    case shiftInstE Zero c LEZero (typeRepl TSize0) e of
        Refl -> case shiftPushCloseCoEs c plan ord es of Refl -> Refl
shiftPushCloseCoEs c (CCSlotClose _ : plan) (TagTm : ord) (_ : es) =
    case shiftPushCloseCoEs c plan ord es of Refl -> Refl
shiftPushCloseCoEs c (CCSlotFresh : plan) (TagTm : ord) [] = shiftPushCloseCoEs c plan ord []
shiftPushCloseCoEs c (CCSlotClose _ : plan) (TagTm : ord) [] = shiftPushCloseCoEs c plan ord []

-- | Substitution commutes with 'pushCloseCoEs'.
substPushCloseCoEs ::
    foreach (c :: Nat) (s :: Repl) (plan :: List CloseCoSlot) (ord :: List SlotTag) (es :: List Expr) ->
    substEs c s (pushCloseCoEs plan ord es) :~: pushCloseCoEs (substCloseCoSlots c s plan) ord (substEs (Succ c) (shiftRepl Zero s) es)
substPushCloseCoEs _ _ [] _ _ = Refl
substPushCloseCoEs _ _ (_ : _) [] _ = Refl
substPushCloseCoEs c s (_ : plan) (TagTy : ord) es = substPushCloseCoEs c s plan ord es
substPushCloseCoEs c s (_ : plan) (TagTyK : ord) es = substPushCloseCoEs c s plan ord es
substPushCloseCoEs c s (_ : plan) (TagTyArr : ord) es = substPushCloseCoEs c s plan ord es
substPushCloseCoEs c s (_ : plan) (TagCo : ord) es = substPushCloseCoEs c s plan ord es
substPushCloseCoEs c s (_ : plan) (TagPrim : ord) (e : es) =
    case substSubstE Zero c LEZero s (typeRepl TSize0) e of
        Refl -> case substPushCloseCoEs c s plan ord es of Refl -> Refl
substPushCloseCoEs c s (_ : plan) (TagPrim : ord) [] = substPushCloseCoEs c s plan ord []
substPushCloseCoEs c s (CCSlotFresh : plan) (TagTm : ord) (e : es) =
    case substSubstE Zero c LEZero s (typeRepl TSize0) e of
        Refl -> case substPushCloseCoEs c s plan ord es of Refl -> Refl
substPushCloseCoEs c s (CCSlotClose _ : plan) (TagTm : ord) (_ : es) =
    case substPushCloseCoEs c s plan ord es of Refl -> Refl
substPushCloseCoEs c s (CCSlotFresh : plan) (TagTm : ord) [] = substPushCloseCoEs c s plan ord []
substPushCloseCoEs c s (CCSlotClose _ : plan) (TagTm : ord) [] = substPushCloseCoEs c s plan ord []

-- | Shifting preserves 'Lookup' in a 'CCTCon' plan table.
lookupShiftCloseCoPlans ::
    foreach (c0 :: Nat) ->
    Lookup plans c plan ->
    Lookup (shiftCloseCoPlans c0 plans) c (shiftCloseCoSlots c0 plan)
lookupShiftCloseCoPlans _ LHere = LHere
lookupShiftCloseCoPlans c0 (LThere l) = LThere (lookupShiftCloseCoPlans c0 l)

-- | Substitution preserves 'Lookup' in a 'CCTCon' plan table.
lookupSubstCloseCoPlans ::
    foreach (c0 :: Nat) (s :: Repl) ->
    Lookup plans c plan ->
    Lookup (substCloseCoPlans c0 s plans) c (substCloseCoSlots c0 s plan)
lookupSubstCloseCoPlans _ _ LHere = LHere
lookupSubstCloseCoPlans c0 s (LThere l) = LThere (lookupSubstCloseCoPlans c0 s l)

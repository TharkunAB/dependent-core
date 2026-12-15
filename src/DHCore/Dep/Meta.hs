{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Lemmas about the judgments of "DHCore.Dep.Typing" that the substitution
and preservation proofs use: the kind of the type form of an expression,
and the types of the alternatives of a retained match.
-}
module DHCore.Dep.Meta (
    reflectKind (..),
    kindedCanon (..),
    unreflectTyping (..),
    typedCanon (..),
    fieldsOfAllTagTm (..),
    fieldsOfNoExCo (..),
    substAltTy (..),
    applyAlt (..),
    substGAltTy (..),
    substGAltTyEnv (..),
    applyGAlt (..),
    substGAltTyH (..),
    substGAltTyHEnv (..),
    applyGAltH (..),
    substGAltRTy (..),
    substGAltRTyEnv (..),
    applyGAltR (..),
    applyFunction (..),
    lookupUnique,
    substSizeSortKind (..),
    substSizeOrdPred (..),
    substPrimRepTy (..),
    kArgsToKind (..),
    kindToKArgs (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Context (Insert (..), algKinds, lookupRel)
import DHCore.Dep.Eq (eqTy)
import DHCore.Dep.Fresh (fTyTPrim)
import DHCore.Dep.Lemmas
import DHCore.Dep.Params (shiftCohRepl, shiftSubstArgs, shiftUR, substParamsDUK, substParamsDUTy, substParamsInstDK, substShiftArgs, substTyArgs)
import DHCore.Dep.Reflect (shiftCohEvidence)
import DHCore.Dep.Rel (relWk, relWkKArgs, relWkKRepTys, relWkKind, toIrrel)
import DHCore.Dep.Retained
import DHCore.Dep.Sig (GadtRetSlots (..), LookupAlg (..), galtRTy (..), galtTy (..), galtTyH (..), galtTyHead (..), lookupUnique, revAppendEs (..), revAppendRArgs (..), revEs (..), revRArgs (..), slotOrder (..), substFieldPis (..), substSlotPis (..))
import DHCore.Dep.Step (Eq2 (..), applySlots (..), kindUnique)
import DHCore.Dep.StepLemmas (substFieldMultsOk, substParamsU, substReflect, substReflectCon, substRevEs, substRevRArgs, substRevTys)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Dep.Weaken (algConsVal, tyWk)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Fields of an all-fields constructor whose tags are all 'TagTm'.
type AllTagTmSlots :: Sig -> List Entry -> List Slot -> List Expr -> List Arg -> Type
data AllTagTmSlots sig g slots es env where
    AllTagTmSlots ::
        FieldsOf slots mpis fts ->
        KFields sig g (reflects es) fts env ->
        AllTagTmSlots sig g slots es env

-- | Extract 'FieldsOf' and 'KFields' when every tag of a constructor is 'TagTm'.
allTagTmSlots ::
    foreach (sig :: Sig) (g :: List Entry) (slots :: List Slot) (es :: List Expr) (env :: List Arg) ->
    SlotsOkM m sig g slots [] [] es env ->
    allTagTmLen (slotOrder slots) es :~: True ->
    AllTagTmSlots sig g slots es env
allTagTmSlots _ _ [] [] _ SlotsNil Refl = AllTagTmSlots FieldsOfNil KFieldsNil
allTagTmSlots sig g (SField _ _ : slots) (e : es) env (SlotsField kf de rest) eq =
    case allTagTmSlots sig g slots es (ArgTy (reflect e) : env) rest eq of
        AllTagTmSlots fo kfs -> AllTagTmSlots (FieldsOfCons fo) (KFieldsCons kf (reflectKind sig g e de (liftedResult kf)) kfs)
allTagTmSlots _ _ (SPrimField _ : _) (_ : _) _ (SlotsPrim _ _) eq = case eq of {}
allTagTmSlots _ _ (SEx _ : _) _ _ ok _ = case ok of {}
allTagTmSlots _ _ (SEq _ _ _ : _) _ _ ok _ = case ok of {}
allTagTmSlots _ _ (SEqR _ : _) _ _ ok _ = case ok of {}
allTagTmSlots _ _ (SSizeOrd _ _ _ _ : _) _ _ ok _ = case ok of {}
allTagTmSlots _ _ [] (_ : _) _ ok _ = case ok of {}
allTagTmSlots _ _ (SField _ _ : _) [] _ ok _ = case ok of {}
allTagTmSlots _ _ (SPrimField _ : _) [] _ ok _ = case ok of {}

-- | Dispatch 'reflectKind' on a constructor with no existential types or coercions.
reflectKindConFlag ::
    forall ks cs slots m.
    foreach (sig :: Sig) (g :: List Entry) (b :: Bool) (d :: Nat) (i :: Nat) (ts :: List Ty) (es :: List Expr) ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    Lookup cs i (MkCon slots) ->
    SlotsOkM m sig g slots [] [] es (tyArgs (revTys ts)) ->
    HasTypeM m sig g (ECon d i ts (slotOrder slots) [] [] es) (tConApp d ts) ->
    RuntimeType sig (relCtx g) TypeHeadLifted (tConApp d ts) ->
    allTagTmLen (slotOrder slots) es :~: b ->
    HasKind sig g (reflectConFlag b d i ts (slotOrder slots) es) (KVal (tConApp d ts))
reflectKindConFlag sig g True _ _ ts es ld kts lc slotsOk _ _ eq = case algConsVal sig ld of
    Is cs' -> case lookupVal cs' lc of
        Is (MkCon slots) -> case allTagTmSlots sig g slots es (tyArgs (revTys ts)) slotsOk eq of
            AllTagTmSlots fo kfs -> KPro ld kts lc fo kfs
reflectKindConFlag _ g False _ _ _ _ _ _ _ _ de rt eq = case eq of
    Refl -> KTm (toIrrel (relWk g de)) rt Refl

{- | The type form of any well-typed expression is well kinded at @KTy (KClassVal h) a@.
See Note [Expressions in types and their kinds] in "DHCore.Dep.Typing".
-}
reflectKind ::
    forall h a m.
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    HasTypeM m sig g e a ->
    RuntimeType sig (relCtx g) h a ->
    HasKind sig g (reflect e) (KTy (KClassVal h) a)
reflectKind _ _ (EMatch _) TyMatch rt@(RuntimeType _ ha) = case kindUnique ha KMatchability of
    Refl -> KTm TyMatch rt Refl
reflectKind _ _ EMultOne TyMultOne (RuntimeType _ ha) = case kindUnique ha KMultiplicity of
    Refl -> KMultOne
reflectKind _ _ EMultMany TyMultMany (RuntimeType _ ha) = case kindUnique ha KMultiplicity of
    Refl -> KMultMany
reflectKind sig g (EMultMul p q) (TyMultMul dp dq) rt@(RuntimeType _ ha) = case kindUnique ha KMultiplicity of
    Refl -> KMultMul (reflectKind sig g p dp rt) (reflectKind sig g q dq rt)
reflectKind _ _ ESize0 TySize0 (RuntimeType _ ha) = case kindUnique ha KSize of
    Refl -> KSize0
reflectKind sig g (ESizeUp i) (TySizeUp di) rt@(RuntimeType _ ha) = case kindUnique ha KSize of
    Refl -> KSizeUp (reflectKind sig g i di rt)
reflectKind sig g (ESizeMax i j) (TySizeMax di dj) rt@(RuntimeType _ ha) = case kindUnique ha KSize of
    Refl -> KSizeMax (reflectKind sig g i di rt) (reflectKind sig g j dj rt)
reflectKind sig g (ESizeFin i) (TySizeFin di) (RuntimeType _ ha) = case kindUnique ha KExtSize of
    Refl -> KSizeFin (reflectKind sig g i di (liftedResult KSize))
reflectKind _ _ ESizeInfty TySizeInfty (RuntimeType _ ha) = case kindUnique ha KExtSize of
    Refl -> KSizeInfty
reflectKind _ _ (EVar _) (TyVar l) rt = KVarO l rt
reflectKind _ _ (EVar _) (TyVarR l) rt = KVarR l rt
reflectKind _ _ (EVar _) (TyVarTR l) rt = KVarTR l rt
reflectKind sig g (ECon d i ts ord [] [] es) de@(TyCon ld lc kts slotsOk) rt@(RuntimeType _ ha) =
    case algKinds sig ld of
        Is ks -> case ld of
            LookupAlg l alg -> case lookupAlgRigid alg of
                Refl -> case kindUnique ha (kArgsToKind d ts ks (lookupAlgParams alg) l (relWkKArgs g kts)) of
                    Refl -> reflectKindConFlag sig g (allTagTmLen ord es) d i ts es ld kts lc slotsOk de rt Refl
reflectKind _ g (ECon _ _ _ _ (_ : _) _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ECon _ _ _ _ [] (_ : _) _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (EAbsurd _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ELam _ _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ELit _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ELamR _ _ _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ESolo _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ECaseSolo _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (EIntAdd _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (EPrimOp1 _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (EPrimOp2 _ _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (EUTuple _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ECaseUTuple _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (EUSum _ _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ECaseUSum _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (EApp _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ETLam _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ETApp _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ECoLam _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ECoLamR _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (EPack _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (EUnpack _ _ _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (EPrivateField _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (EObservedCase _ _ _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (EObservedField _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (EUnpackNested _ _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (EUnpackCase _ _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (EUnpackPack _ _ _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ECoApp _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ECoAppR _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ECast _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ECastR _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ESubMult _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ESizeOrdLam _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ESizeSubLam _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ESizeOrdApp _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ESizeSubApp _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (EDelay _ _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (EForce _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ECoerceSize _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ECloseCo _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ECaseMatch _ _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ECaseLit _ _ _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ECase _ _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ECaseR _ _ _ _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (ELet _ _ _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ g (EFix _ _) de rt = KTm (toIrrel (relWk g de)) rt Refl
reflectKind _ _ (ETy _) (TyRepIndex iri hk) (RuntimeType _ ha) = case iri of
    IRILevVal -> case hk of KLevVal -> case kindUnique ha KLevity of Refl -> KLevVal
    IRIRepBoxed -> case hk of KRepBoxed kl -> case kindUnique ha KRuntimeRep of Refl -> KRepBoxed kl
    IRIRepScalar -> case hk of KRepScalar -> case kindUnique ha KRuntimeRep of Refl -> KRepScalar
    IRIRepTuple -> case hk of KRepTuple krs -> case kindUnique ha KRuntimeRep of Refl -> KRepTuple krs
    IRIRepSum -> case hk of KRepSum krs -> case kindUnique ha KRuntimeRep of Refl -> KRepSum krs
reflectKind _ g (ETy (TFam _ _)) (TyIdxFamily l ka kr) (RuntimeType _ ha) = case kindUnique ha (relWkKind g kr) of
    Refl -> KIdxFamily l ka kr

-- | 'allTagTmLen' holds on the tags and unreflected fields of a list of types.
allTagTmLenTags :: foreach (fs :: List Ty) -> allTagTmLen (tagsTmTys fs) (unreflects fs) :~: True
allTagTmLenTags [] = Refl
allTagTmLenTags (_ : fs) = allTagTmLenTags fs

-- | 'reflects' after 'unreflects' on kinded constructor fields.
reflectsUnreflects ::
    foreach (fs :: List Ty) ->
    KFields sig g fs fts env ->
    reflects (unreflects fs) :~: fs
reflectsUnreflects [] KFieldsNil = Refl
reflectsUnreflects (f : fs) (KFieldsCons _ k kfs) = case kindedCanon f k of
    Refl -> case reflectsUnreflects fs kfs of
        Refl -> Refl

{- | A kinded type is canonical: it is the type form of its canonical
expression. See Note [Type variables in expressions] in "DHCore.Dep.Syntax".
-}
kindedCanon :: foreach (t :: Ty) -> HasKind sig g t k -> reflect (unreflect t) :~: t
kindedCanon TSort _ = Refl
kindedCanon (TTypeHead _ _) _ = Refl
kindedCanon TLevity _ = Refl
kindedCanon (TLevVal _) _ = Refl
kindedCanon TRuntimeRep _ = Refl
kindedCanon (TRepBoxed _) _ = Refl
kindedCanon (TRepScalar _) _ = Refl
kindedCanon (TRepTuple _) _ = Refl
kindedCanon (TRepSum _) _ = Refl
kindedCanon (TStatePrim _) _ = Refl
kindedCanon (TUnboxedTuple _ _) _ = Refl
kindedCanon (TUnboxedSum _ _) _ = Refl
kindedCanon TMatchability _ = Refl
kindedCanon TMultiplicity _ = Refl
kindedCanon TMultOne _ = Refl
kindedCanon TMultMany _ = Refl
kindedCanon (TMultMul p q) (KMultMul hp hq) = case kindedCanon p hp of
    Refl -> case kindedCanon q hq of
        Refl -> Refl
kindedCanon TSize _ = Refl
kindedCanon TExtSize _ = Refl
kindedCanon TSize0 _ = Refl
kindedCanon (TSolo _) KSolo{} = Refl
kindedCanon (TSizeUp i) (KSizeUp hi) = case kindedCanon i hi of Refl -> Refl
kindedCanon (TSizeMax i j) (KSizeMax hi hj) = case kindedCanon i hi of
    Refl -> case kindedCanon j hj of Refl -> Refl
kindedCanon (TSizeFin i) (KSizeFin hi) = case kindedCanon i hi of Refl -> Refl
kindedCanon TSizeInfty _ = Refl
kindedCanon (TSizeLt _ _ _) _ = Refl
kindedCanon (TSizeLe _ _ _) _ = Refl
kindedCanon (TSizeSub _ _) _ = Refl
kindedCanon (TDelayed _ _ _ _) _ = Refl
kindedCanon (TSizeArr _ _) _ = Refl
kindedCanon (TVar _) _ = Refl
kindedCanon (TPro _ _ _ fs) (KPro _ _ _ _ kfs) = case allTagTmLenTags fs of
    Refl -> case reflectsUnreflects fs kfs of
        Refl -> Refl
kindedCanon (TTm _) (KTm _ _ eq) = eq
kindedCanon (TArr _ _ _ _ _ _ _) _ = Refl
kindedCanon (TAll _ _ _ _) _ = Refl
kindedCanon (TExists _ _ _) _ = Refl
kindedCanon (TPi _ _ _ _ _) _ = Refl
kindedCanon (TCoArr _ _ _ _ _) _ = Refl
kindedCanon (TCoArrR _ _ _) _ = Refl
kindedCanon (TCon _) _ = Refl
kindedCanon (TPrim _) _ = Refl
kindedCanon (THidden _) _ = Refl
kindedCanon (TFam _ _) _ = Refl
kindedCanon (TApp _ _) _ = Refl
kindedCanon (TCast _ _) _ = Refl
kindedCanon (TCApp _ _) _ = Refl

-- | The tags of an all-fields telescope at the index terms of a promoted constructor.
fieldsOfTagsT ::
    FieldsOf slots mpis fts ->
    KFields sig g fs fts env ->
    slotOrder slots :~: tagsTmTys fs
fieldsOfTagsT FieldsOfNil KFieldsNil = Refl
fieldsOfTagsT (FieldsOfCons fo) (KFieldsCons _ _ kfs) =
    case fieldsOfTagsT fo kfs of
        Refl -> Refl

-- | An all-fields telescope has all 'TagTm' tags matching the length of its fields.
fieldsOfAllTagTm ::
    FieldsOf slots mpis fts ->
    SlotsOkM m sig g slots [] [] es env ->
    allTagTmLen (slotOrder slots) es :~: True
fieldsOfAllTagTm FieldsOfNil SlotsNil = Refl
fieldsOfAllTagTm (FieldsOfCons fo) (SlotsField _ _ rest) = fieldsOfAllTagTm fo rest

-- | An all-fields telescope accepts no existential type or coercion arguments.
fieldsOfNoExCo ::
    FieldsOf slots mpis fts ->
    SlotsOkM m sig g slots xs kos es env ->
    Eq2 xs [] kos []
fieldsOfNoExCo FieldsOfNil SlotsNil = Eq2 Refl Refl
fieldsOfNoExCo (FieldsOfCons fo) (SlotsField _ _ rest) = fieldsOfNoExCo fo rest

{- | The canonical expression of a type of kind @KTy (KClassVal h) a@ has type @a@ in
@Rel(Γ)@: a type variable is then relevant. See Note [Relevance in types]
in "DHCore.Dep.Typing".
-}
unreflectTyping :: foreach (g :: List Entry) (t :: Ty) -> HasKind sig g t (KTy (KClassVal h) a) -> HasTypeM Irrel sig (relCtx g) (unreflect t) a
unreflectTyping _ (TLevVal _) KLevVal = TyRepIndex IRILevVal KLevVal
unreflectTyping g (TRepBoxed _) (KRepBoxed kl) = TyRepIndex IRIRepBoxed (KRepBoxed (relWkKind g kl))
unreflectTyping _ (TRepScalar _) KRepScalar = TyRepIndex IRIRepScalar KRepScalar
unreflectTyping g (TRepTuple _) (KRepTuple krs) = TyRepIndex IRIRepTuple (KRepTuple (relWkKRepTys g krs))
unreflectTyping g (TRepSum _) (KRepSum krs) = TyRepIndex IRIRepSum (KRepSum (relWkKRepTys g krs))
unreflectTyping _ TMultOne KMultOne = TyMultOne
unreflectTyping _ TMultMany KMultMany = TyMultMany
unreflectTyping g (TMultMul p q) (KMultMul hp hq) = TyMultMul (unreflectTyping g p hp) (unreflectTyping g q hq)
unreflectTyping _ TSize0 KSize0 = TySize0
unreflectTyping g (TSizeUp i) (KSizeUp hi) = TySizeUp (unreflectTyping g i hi)
unreflectTyping g (TSizeMax i j) (KSizeMax hi hj) = TySizeMax (unreflectTyping g i hi) (unreflectTyping g j hj)
unreflectTyping g (TSizeFin i) (KSizeFin hi) = TySizeFin (unreflectTyping g i hi)
unreflectTyping _ TSizeInfty KSizeInfty = TySizeInfty
unreflectTyping g (TVar _) (KVarT l _) = TyVarTR (lookupRel g l)
unreflectTyping g (TVar _) (KVarTR l _) = TyVarTR (lookupRel g l)
unreflectTyping g (TVar _) (KVarR l _) = TyVarR (lookupRel g l)
unreflectTyping g (TVar _) (KVarO l _) = TyVar (lookupRel g l)
unreflectTyping g (TPro _ _ ts fs) (KPro ld kts lc fo kfs) = case fieldsOfTagsT fo kfs of
    Refl -> TyCon ld lc (relWkKArgs g kts) (unreflectsTyping g fs (tyArgs (revTys ts)) fo kfs)
unreflectTyping g (TFam _ _) (KIdxFamily l ka kr) = TyIdxFamily l (relWkKArgs g ka) (relWkKind g kr)
unreflectTyping _ (THidden _) (KHidden trk _) = case trk of {}
unreflectTyping _ (TTm _) (KTm de _ _) = de
unreflectTyping _ (TApp _ _) (KApp _ _ trk) = case trk of {}
unreflectTyping _ (TCApp _ _) (KCApp _ _ trk) = case trk of {}
unreflectTyping _ (TCast _ _) (KCast shk _ _) = case shk of {}

-- | 'unreflectTyping' on the index terms of a promoted constructor.
unreflectsTyping ::
    forall sig mpis fts slots.
    foreach (g :: List Entry) (fs :: List Ty) (env :: List Arg) ->
    FieldsOf slots mpis fts ->
    KFields sig g fs fts env ->
    SlotsOkM Irrel sig (relCtx g) slots [] [] (unreflects fs) env
unreflectsTyping _ [] _ FieldsOfNil KFieldsNil = SlotsNil
unreflectsTyping g (f : fs) env (FieldsOfCons fo) (KFieldsCons kf k ks) =
    case kindedCanon f k of
        Refl -> SlotsField (relWkKind (relCtx g) kf) (unreflectTyping g f k) (unreflectsTyping g fs (ArgTy f : env) fo ks)

{- | A typed expression is the canonical expression of its type form: it is
not 'ETy', and neither is a field of a vanilla constructor.
-}
typedCanon :: foreach (sig :: Sig) (e :: Expr) -> HasTypeM m sig g e a -> unreflect (reflect e) :~: e
typedCanon _ (EMatch _) _ = Refl
typedCanon _ EMultOne _ = Refl
typedCanon _ EMultMany _ = Refl
typedCanon sig (EMultMul p q) (TyMultMul dp dq) = case typedCanon sig p dp of
    Refl -> case typedCanon sig q dq of
        Refl -> Refl
typedCanon _ ESize0 _ = Refl
typedCanon sig (ESizeUp i) (TySizeUp di) = case typedCanon sig i di of Refl -> Refl
typedCanon sig (ESizeMax i j) (TySizeMax di dj) = case typedCanon sig i di of
    Refl -> case typedCanon sig j dj of Refl -> Refl
typedCanon sig (ESizeFin i) (TySizeFin di) = case typedCanon sig i di of Refl -> Refl
typedCanon _ ESizeInfty _ = Refl
typedCanon _ (EVar _) _ = Refl
typedCanon sig (ECon d i ts _ xs kos es) (TyCon _ _ _ slotsOk) = typedCanonCon sig d i ts xs kos es slotsOk
typedCanon _ (ELam _ _ _ _) _ = Refl
typedCanon _ (ELit _) _ = Refl
typedCanon _ (ELamR _ _ _ _ _) _ = Refl
typedCanon _ (ESolo _) _ = Refl
typedCanon _ (ECaseSolo _ _) _ = Refl
typedCanon _ (EIntAdd _ _ _) _ = Refl
typedCanon _ (EPrimOp1 _ _ _) _ = Refl
typedCanon _ (EPrimOp2 _ _ _ _) _ = Refl
typedCanon _ (EUTuple _ _ _) _ = Refl
typedCanon _ (ECaseUTuple _ _ _) _ = Refl
typedCanon _ (EUSum _ _ _ _) _ = Refl
typedCanon _ (ECaseUSum _ _ _) _ = Refl
typedCanon _ (EApp _ _) _ = Refl
typedCanon _ (ETLam _ _ _) _ = Refl
typedCanon _ (ETApp _ _) _ = Refl
typedCanon _ (ECoLam _ _ _) _ = Refl
typedCanon _ (ECoLamR _ _ _) _ = Refl
typedCanon _ (EPack _ _ _) _ = Refl
typedCanon _ (EUnpack _ _ _ _ _) _ = Refl
typedCanon _ (EPrivateField _ _ _) _ = Refl
typedCanon _ (EObservedCase _ _ _ _ _) _ = Refl
typedCanon _ (EObservedField _ _ _) _ = Refl
typedCanon _ (EUnpackNested _ _ _ _) _ = Refl
typedCanon _ (EUnpackCase _ _ _ _) _ = Refl
typedCanon _ (EUnpackPack _ _ _ _ _) _ = Refl
typedCanon _ (ECoApp _ _) _ = Refl
typedCanon _ (ECoAppR _ _) _ = Refl
typedCanon _ (ECast _ _) _ = Refl
typedCanon _ (ECastR _ _) _ = Refl
typedCanon _ (ESubMult _ _) _ = Refl
typedCanon _ (ESizeOrdLam _ _) _ = Refl
typedCanon _ (ESizeSubLam _ _ _) _ = Refl
typedCanon _ (ESizeOrdApp _ _) _ = Refl
typedCanon _ (ESizeSubApp _ _) _ = Refl
typedCanon _ (EDelay _ _ _ _) _ = Refl
typedCanon _ (EForce _ _ _) _ = Refl
typedCanon _ (ECoerceSize _ _) _ = Refl
typedCanon _ (ECloseCo _ _) _ = Refl
typedCanon _ (ECaseMatch _ _ _ _) _ = Refl
typedCanon _ (ECaseLit _ _ _ _ _) _ = Refl
typedCanon _ (ECase _ _ _ _) _ = Refl
typedCanon _ (ECaseR _ _ _ _ _ _) _ = Refl
typedCanon _ (ELet _ _ _ _) _ = Refl
typedCanon _ (EFix _ _) _ = Refl
typedCanon _ (ETy _) (TyRepIndex iri _) = case iri of
    IRILevVal -> Refl
    IRIRepBoxed -> Refl
    IRIRepScalar -> Refl
    IRIRepTuple -> Refl
    IRIRepSum -> Refl
typedCanon _ (ETy (TFam _ _)) (TyIdxFamily _ _ _) = Refl
typedCanon _ (EAbsurd _ _) _ = Refl

-- | If 'allTagTmLen' holds, @tagsTmTys (reflects es)@ recovers the tag list.
allTagTmTags ::
    foreach (ord :: List SlotTag) (es :: List Expr) ->
    allTagTmLen ord es :~: True ->
    tagsTmTys (reflects es) :~: ord
allTagTmTags [] [] Refl = Refl
allTagTmTags (TagTm : ord) (_ : es) eq = case allTagTmTags ord es eq of
    Refl -> Refl
allTagTmTags [] (_ : _) eq = case eq of {}
allTagTmTags (TagTm : _) [] eq = case eq of {}
allTagTmTags (TagTy : _) _ eq = case eq of {}
allTagTmTags (TagTyK : _) _ eq = case eq of {}
allTagTmTags (TagTyArr : _) _ eq = case eq of {}
allTagTmTags (TagCo : _) _ eq = case eq of {}
allTagTmTags (TagPrim : _) _ eq = case eq of {}

-- | Dispatch 'typedCanonCon' on 'allTagTmLen'.
typedCanonConFlag ::
    forall slots g m.
    foreach (sig :: Sig) (b :: Bool) (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (es :: List Expr) ->
    ord :~: slotOrder slots ->
    allTagTmLen ord es :~: b ->
    SlotsOkM m sig g slots [] [] es (tyArgs (revTys ts)) ->
    unreflect (reflectConFlag b d i ts ord es) :~: ECon d i ts ord [] [] es
typedCanonConFlag sig True _ _ _ ord es _ eq slotsOk = case slotsCanons sig es slotsOk of
    Refl -> case allTagTmTags ord es eq of
        Refl -> Refl
typedCanonConFlag _ False _ _ _ _ _ _ _ _ = Refl

-- | 'typedCanon' for a constructor.
typedCanonCon ::
    forall slots g m.
    foreach (sig :: Sig) (d :: Nat) (i :: Nat) (ts :: List Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    SlotsOkM m sig g slots xs kos es (tyArgs (revTys ts)) ->
    unreflect (reflectCon d i ts (slotOrder slots) xs kos es) :~: ECon d i ts (slotOrder slots) xs kos es
typedCanonCon sig d i ts [] [] es slotsOk = case slotsOkOrder slotsOk of
    Is ord -> typedCanonConFlag sig (allTagTmLen ord es) d i ts ord es Refl Refl slotsOk
typedCanonCon _ _ _ _ (_ : _) _ _ _ = Refl
typedCanonCon _ _ _ _ [] (_ : _) _ _ = Refl

-- | Reconstruct @slotOrder slots@ from 'SlotsOk' with no existentials or equations.
slotsOkOrder :: SlotsOkM m sig g slots [] [] es env -> Is (slotOrder slots)
slotsOkOrder SlotsNil = Is []
slotsOkOrder (SlotsField _ _ rest) = case slotsOkOrder rest of
    Is ord -> Is (TagTm : ord)
slotsOkOrder (SlotsPrim _ rest) = case slotsOkOrder rest of
    Is ord -> Is (TagPrim : ord)

-- | 'typedCanon' on the fields of a vanilla constructor.
slotsCanons :: foreach (sig :: Sig) (es :: List Expr) -> SlotsOkM m sig g slots [] [] es env -> unreflects (reflects es) :~: es
slotsCanons _ [] SlotsNil = Refl
slotsCanons sig (e : es) (SlotsField _ d ds) = case typedCanon sig e d of
    Refl -> case slotsCanons sig es ds of
        Refl -> Refl
slotsCanons sig (e : es) (SlotsPrim d ds) = case typedCanon sig e d of
    Refl -> case slotsCanons sig es ds of
        Refl -> Refl

-- | A coherent substitution moves into the type of an alternative of a retained match.
substAltTy ::
    forall d j.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (pis :: List Ty) (fs :: List Ty) (env :: List Arg) (i :: Ty) (ts :: List Ty) (r :: Ty) (acc :: List Ty) ->
    substTy c (cohEvidence k0 e0) (altTy pis fs env i d j ts r acc)
        :~: altTy (substFieldPis c (cohEvidence k0 e0) pis) fs (substArgs c (cohEvidence k0 e0) env) (substTy c (cohEvidence k0 e0) i) d j (substTys c (cohEvidence k0 e0) ts) (substTy c (cohEvidence k0 e0) r) (substTys c (cohEvidence k0 e0) acc)
substAltTy c k0 e0 _ [] [] _ _ ts r acc = case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
    Refl -> case substTConAppE @d c (cohEvidence k0 e0) ts of
        Refl -> case substRevTys c (cohEvidence k0 e0) acc of
            Refl -> Refl
substAltTy c k0 e0 ur (_ : pis) (f : fs) env i ts r acc = case shiftCohEvidence Zero k0 e0 of
    Refl ->
        case substAltTy @d @j
            (Succ c)
            (shiftRArg Zero k0)
            (shiftE Zero e0)
            (shiftUR Zero e0 ur)
            pis
            fs
            (ArgTy (TVar Zero) : shiftArgs Zero env)
            (shiftTy Zero i)
            (shiftTys Zero ts)
            (shiftTy Zero r)
            (TVar Zero : shiftTys Zero acc) of
            Refl -> case substParamsDUTy Zero c k0 e0 ur env f of
                Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                    Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) i of
                        Refl -> case shiftSubstTys Zero c LEZero (cohEvidence k0 e0) ts of
                            Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                                Refl -> case shiftSubstTys Zero c LEZero (cohEvidence k0 e0) acc of
                                    Refl -> Refl
substAltTy _ _ _ _ [] (_ : _) _ _ _ _ _ = Refl
substAltTy _ _ _ _ (_ : _) [] _ _ _ _ _ = Refl

{- | An alternative of a retained match, applied to the fields of a
constructor, has the type of a function of the refinement coercion. The
retained match step uses this lemma with an empty @acc@.
-}
applyAlt ::
    forall g slots m.
    foreach (sig :: Sig) (q :: Ty) (mpis :: List Ty) (pis :: List Ty) (fts :: List Ty) ->
    FieldsOf slots mpis fts ->
    foreach (alt :: Expr) (env :: List Arg) (i :: Ty) (d :: Nat) (j :: Nat) (ts :: List Ty) (r :: Ty) (acc :: List Ty) (es :: List Expr) ->
    FieldMultsOk q mpis env pis ->
    HasTypeM m sig g alt (altTy pis fts env i d j ts r acc) ->
    SlotsOkM m sig g slots [] [] es env ->
    HasTypeM m sig g (applyArgs alt es) (TCoArr (KVal (tConApp d ts)) (KVal (tConApp d ts)) i (TPro d j ts (revAppendTys acc (reflects es))) (shiftTy Zero r))
applyAlt _ _ [] [] [] FieldsOfNil _ _ _ _ _ _ _ _ [] FieldMultsNil dalt SlotsNil = dalt
applyAlt sig q (_ : mpis) (_ : pis) (_ : fts) (FieldsOfCons fo) alt env i d j ts r acc (e : es) (FieldMultsCons _ fmRest) dalt (SlotsField _ de des) =
    case substAltTy @d @j
        Zero
        (RANom (CoRefl unitBody))
        e
        (typedCanon sig e de)
        pis
        fts
        (ArgTy (TVar Zero) : shiftArgs Zero env)
        (shiftTy Zero i)
        (shiftTys Zero ts)
        (shiftTy Zero r)
        (TVar Zero : shiftTys Zero acc) of
        Refl -> case substShiftArgs Zero (termRepl e) env of
            Refl -> case substShiftTy Zero (termRepl e) q of
                Refl -> case substShiftTy Zero (termRepl e) i of
                    Refl -> case substShiftTys Zero (termRepl e) ts of
                        Refl -> case substShiftTy Zero (termRepl e) r of
                            Refl -> case substShiftTys Zero (termRepl e) acc of
                                Refl ->
                                    applyAlt
                                        sig
                                        q
                                        mpis
                                        (substFieldPis Zero (termRepl e) pis)
                                        fts
                                        fo
                                        (EApp alt e)
                                        (ArgTy (reflect e) : env)
                                        i
                                        d
                                        j
                                        ts
                                        r
                                        (reflect e : acc)
                                        es
                                        (substFieldMultsOk Zero (RANom (CoRefl unitBody)) e (typedCanon sig e de) (shiftTy Zero q) mpis (ArgTy (TVar Zero) : shiftArgs Zero env) fmRest)
                                        (TyAppR dalt de)
                                        des
applyAlt _ _ [] [] [] FieldsOfNil _ _ _ _ _ _ _ _ (_ : _) _ _ ok = case ok of {}
applyAlt _ _ (_ : _) [] (_ : _) (FieldsOfCons _) _ _ _ _ _ _ _ _ _ fm _ _ = case fm of {}
applyAlt _ _ [] (_ : _) [] FieldsOfNil _ _ _ _ _ _ _ _ _ fm _ _ = case fm of {}
applyAlt _ _ (_ : _) (_ : _) (_ : _) (FieldsOfCons _) _ _ _ _ _ _ _ _ [] _ _ ok = case ok of {}

-- | Substitution leaves a size sort kind unchanged.
substSizeSortKind :: foreach (c :: Nat) (s :: Repl) (sz :: SizeSort) -> substKind c s (sizeSortKind sz) :~: sizeSortKind sz
substSizeSortKind _ _ SortSize = Refl
substSizeSortKind _ _ SortExtSize = Refl

-- | Substitution moves into 'sizeOrdPred'.
substSizeOrdPred ::
    foreach (c :: Nat) (s :: Repl) (rel :: SizeOrdRel) (sz :: SizeSort) (l :: Ty) (r :: Ty) ->
    substTy c s (sizeOrdPred rel sz l r) :~: sizeOrdPred rel sz (substTy c s l) (substTy c s r)
substSizeOrdPred _ _ SizeLt _ _ _ = Refl
substSizeOrdPred _ _ SizeLe _ _ _ = Refl

-- | Substitution leaves the closed runtime representation of a primitive type unchanged.
substPrimRepTy :: foreach (c :: Nat) (s :: Repl) (p :: PrimTy) -> substTy c s (primRepTy p) :~: primRepTy p
substPrimRepTy _ _ PInt = Refl
substPrimRepTy _ _ PChar = Refl
substPrimRepTy _ _ PWord = Refl
substPrimRepTy _ _ PFloat = Refl
substPrimRepTy _ _ PDouble = Refl
substPrimRepTy _ _ PByteArray = Refl
substPrimRepTy _ _ PUnit = Refl
substPrimRepTy _ _ PAddr = Refl
substPrimRepTy _ _ PInt8 = Refl
substPrimRepTy _ _ PInt16 = Refl
substPrimRepTy _ _ PInt32 = Refl
substPrimRepTy _ _ PInt64 = Refl
substPrimRepTy _ _ PWord8 = Refl
substPrimRepTy _ _ PWord16 = Refl
substPrimRepTy _ _ PWord32 = Refl
substPrimRepTy _ _ PWord64 = Refl

-- | Substituting an empty field-multiplicity list is empty for every telescope.
substSlotPisNil :: foreach (c :: Nat) (s :: Repl) (slots :: List Slot) -> substSlotPis c s slots [] :~: []
substSlotPisNil _ _ [] = Refl
substSlotPisNil c s (SEx _ : slots) = substSlotPisNil (Succ c) (shiftRepl Zero s) slots
substSlotPisNil c s (SEq _ _ _ : slots) = substSlotPisNil (Succ c) (shiftRepl Zero s) slots
substSlotPisNil c s (SEqR _ : slots) = substSlotPisNil (Succ c) (shiftRepl Zero s) slots
substSlotPisNil c s (SPrimField _ : slots) = substSlotPisNil c s slots
substSlotPisNil c s (SSizeOrd _ _ _ _ : slots) = substSlotPisNil c s slots
substSlotPisNil _ _ (SField _ _ : _) = Refl

-- | A coherent substitution moves into the type of an alternative of an ordinary match.
substGAltTyEnv ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (slots :: List Slot) (pis :: List Ty) (env :: List Arg) (r :: Ty) ->
    substTy c (cohEvidence k0 e0) (galtTy slots pis env r) :~: galtTy slots (substSlotPis c (cohEvidence k0 e0) slots pis) (substArgs c (cohEvidence k0 e0) env) (substTy c (cohEvidence k0 e0) r)
substGAltTyEnv _ _ _ _ [] _ _ _ = Refl
substGAltTyEnv c k0 e0 ur (SEx k : slots) pis env r = case shiftCohEvidence Zero k0 e0 of
    Refl ->
        case substGAltTyEnv (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r) of
            Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                    Refl -> case substParamsDUK Zero c k0 e0 ur env k of
                        Refl -> Refl
substGAltTyEnv c k0 e0 ur (SEq k1 k2 (MkEqn l rt) : slots) pis env r = case shiftCohEvidence Zero k0 e0 of
    Refl ->
        case substGAltTyEnv (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) slots pis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero r) of
            Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                    Refl -> case substParamsDUK Zero c k0 e0 ur env k1 of
                        Refl -> case substParamsDUK Zero c k0 e0 ur env k2 of
                            Refl -> case substParamsDUTy Zero c k0 e0 ur env l of
                                Refl -> case substParamsDUTy Zero c k0 e0 ur env rt of
                                    Refl -> Refl
substGAltTyEnv c k0 e0 ur (SEqR (MkEqn l rt) : slots) pis env r = case shiftCohEvidence Zero k0 e0 of
    Refl ->
        case substGAltTyEnv (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) slots pis (shiftArgs Zero env) (shiftTy Zero r) of
            Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                    Refl -> case substParamsDUTy Zero c k0 e0 ur env l of
                        Refl -> case substParamsDUTy Zero c k0 e0 ur env rt of
                            Refl -> Refl
substGAltTyEnv c k0 e0 ur (SPrimField p : slots) pis env r = case substPrimRepTy c (cohEvidence k0 e0) p of
    Refl -> case substGAltTyEnv c k0 e0 ur slots pis env r of Refl -> Refl
substGAltTyEnv c k0 e0 ur (SSizeOrd rel s l rt : slots) pis env r =
    case substSizeOrdPred c (cohEvidence k0 e0) rel s (substParamsD Zero env l) (substParamsD Zero env rt) of
        Refl -> case substParamsDUTy Zero c k0 e0 ur env l of
            Refl -> case substParamsDUTy Zero c k0 e0 ur env rt of
                Refl -> case substGAltTyEnv c k0 e0 ur slots pis env r of
                    Refl -> Refl
substGAltTyEnv c k0 e0 ur (SField _ f : slots) (altPi : pis) env r =
    case substRetFun c (cohEvidence k0 e0) ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)) of
        Refl -> case shiftCohEvidence Zero k0 e0 of
            Refl ->
                case substGAltTyEnv (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r) of
                    Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                        Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                            Refl -> case substParamsDUTy Zero c k0 e0 ur env f of
                                Refl -> Refl
substGAltTyEnv c k0 e0 ur (SField _ f : slots) [] env r =
    case shiftCohEvidence Zero k0 e0 of
        Refl -> case substSlotPisNil (Succ c) (cohEvidence (shiftRArg Zero k0) (shiftE Zero e0)) slots of
            Refl -> case substRetFun c (cohEvidence k0 e0) ModeP Required TMultMany (substParamsD Zero env f) (galtTy slots [] (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)) of
                Refl ->
                    case substGAltTyEnv (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) slots [] (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r) of
                        Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                            Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                                Refl -> case substParamsDUTy Zero c k0 e0 ur env f of
                                    Refl -> Refl

-- | 'substGAltTyEnv' at an environment of type entries.
substGAltTy ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (slots :: List Slot) (pis :: List Ty) (env :: List Ty) (r :: Ty) ->
    substTy c (cohEvidence k0 e0) (galtTy slots pis (tyArgs env) r) :~: galtTy slots (substSlotPis c (cohEvidence k0 e0) slots pis) (tyArgs (substTys c (cohEvidence k0 e0) env)) (substTy c (cohEvidence k0 e0) r)
substGAltTy c k0 e0 ur slots pis env r =
    case eqTy
        (substTy c (cohEvidence k0 e0) (galtTy slots pis (tyArgs env) r))
        (galtTy slots (substSlotPis c (cohEvidence k0 e0) slots pis) (tyArgs (substTys c (cohEvidence k0 e0) env)) (substTy c (cohEvidence k0 e0) r)) of
        Just Refl -> Refl
        Nothing -> case substTyArgs c (cohEvidence k0 e0) env of
            Refl -> substGAltTyEnv c k0 e0 ur slots pis (tyArgs env) r

{- | An alternative of an ordinary match, applied to the arguments of a
construction in telescope order, has the result type of the match. See
Note [Constructor telescopes] in "DHCore.Dep.Sig".
-}
applyGAlt ::
    foreach (sig :: Sig) (g :: List Entry) (alt :: Expr) (slots :: List Slot) (pis :: List Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) (r :: Ty) ->
    HasTypeM m sig g alt (galtTy slots pis env r) ->
    SlotsOkM m sig g slots xs kos es env ->
    HasTypeM m sig g (applySlots slots alt xs kos es) r
applyGAlt _ _ _ [] _ [] [] [] _ _ dalt SlotsNil = dalt
applyGAlt sig g alt (SEx _ : slots) pis (x : xs) kos es env r dalt (SlotsEx kx rest) = case kindedCanon x kx of
    Refl ->
        case substGAltTyEnv
            Zero
            (RANom (CoRefl unitBody))
            (unreflect x)
            Refl
            slots
            pis
            (ArgTy (TVar Zero) : shiftArgs Zero env)
            (shiftTy Zero r) of
            Refl -> case substShiftArgs Zero (typeRepl x) env of
                Refl -> case substShiftTy Zero (typeRepl x) r of
                    Refl -> applyGAlt sig g (ETApp alt x) slots (substSlotPis Zero (typeRepl x) slots pis) xs kos es (ArgTy x : env) r (TyTApp dalt kx) rest
applyGAlt sig g alt (SEq _ _ _ : slots) pis xs (RANom k : kos) es env r dalt (SlotsEq dk rest) =
    case substGAltTyEnv
        Zero
        (RANom k)
        (ETy unitBody)
        Refl
        slots
        pis
        (ArgCo (CoVar Zero) : shiftArgs Zero env)
        (shiftTy Zero r) of
        Refl -> case substShiftArgs Zero (coerRepl k) env of
            Refl -> case substShiftTy Zero (coerRepl k) r of
                Refl -> applyGAlt sig g (ECoApp alt k) slots (substSlotPis Zero (coerRepl k) slots pis) xs kos es (ArgCo k : env) r (TyCoApp dalt dk) rest
applyGAlt sig g alt (SEqR _ : slots) pis xs (RARep k : kos) es env r dalt (SlotsEqR dk rest) =
    case substGAltTyEnv
        Zero
        (RARep k)
        (ETy unitBody)
        Refl
        slots
        pis
        (shiftArgs Zero env)
        (shiftTy Zero r) of
        Refl -> case substShiftArgs Zero (repRepl k) env of
            Refl -> case substShiftTy Zero (repRepl k) r of
                Refl -> applyGAlt sig g (ECoAppR alt k) slots (substSlotPis Zero (repRepl k) slots pis) xs kos es env r (TyCoAppR dalt dk) rest
applyGAlt sig g alt (SPrimField p : slots) pis xs kos (e : es) env r dalt (SlotsPrim de rest) =
    applyGAlt
        sig
        g
        (EApp alt (ELam ModeP TMultMany TMatchability (shiftE Zero e)))
        slots
        pis
        xs
        kos
        es
        env
        r
        (TyApp dalt (TyLam KMultMany icrLifted KMatchability (tyWk sig Zero g e InsZ de) (fTyTPrim p) (primitiveResult p)))
        rest
applyGAlt sig g alt (SSizeOrd _ _ _ _ : slots) pis xs (RASizeOrd ev : kos) es env r dalt (SlotsSizeOrd dev rest) =
    applyGAlt sig g (ESizeOrdApp alt ev) slots pis xs kos es env r (TySizeOrdApp dalt dev) rest
applyGAlt sig g alt (SField _ f : slots) (altPi : pis) xs kos (e : es) env r dalt (SlotsField _ de rest) =
    case substGAltTyEnv
        Zero
        (RANom (CoRefl unitBody))
        e
        (typedCanon sig e de)
        slots
        pis
        (ArgTy (TVar Zero) : shiftArgs Zero env)
        (shiftTy Zero r) of
        Refl -> case substShiftArgs Zero (termRepl e) env of
            Refl -> case substShiftTy Zero (termRepl e) r of
                Refl ->
                    applyGAlt
                        sig
                        g
                        (EApp alt e)
                        slots
                        (substSlotPis Zero (termRepl e) slots pis)
                        xs
                        kos
                        es
                        (ArgTy (reflect e) : env)
                        r
                        (applyFunction (mkRetFun ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))) e (retFunction ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))) dalt de)
                        rest
applyGAlt sig g alt (SField _ f : slots) [] xs kos (e : es) env r dalt (SlotsField _ de rest) =
    case substGAltTyEnv
        Zero
        (RANom (CoRefl unitBody))
        e
        (typedCanon sig e de)
        slots
        []
        (ArgTy (TVar Zero) : shiftArgs Zero env)
        (shiftTy Zero r) of
        Refl -> case substShiftArgs Zero (termRepl e) env of
            Refl -> case substShiftTy Zero (termRepl e) r of
                Refl ->
                    applyGAlt
                        sig
                        g
                        (EApp alt e)
                        slots
                        (substSlotPis Zero (termRepl e) slots [])
                        xs
                        kos
                        es
                        (ArgTy (reflect e) : env)
                        r
                        (applyFunction (mkRetFun ModeP Required TMultMany (substParamsD Zero env f) (galtTy slots [] (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))) e (retFunction ModeP Required TMultMany (substParamsD Zero env f) (galtTy slots [] (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))) dalt de)
                        rest

-- | Substitution commutes with 'galtTyHead'.
substGAltTyHead :: foreach (c :: Nat) (s :: Repl) (slots :: List Slot) (hr :: Ty) -> substTy c s (galtTyHead slots hr) :~: galtTyHead slots (substTy c s hr)
substGAltTyHead _ _ [] _ = Refl
substGAltTyHead _ _ (_ : _) _ = Refl

-- | A coherent substitution moves into the representation-polymorphic type of an alternative of an ordinary match.
substGAltTyHEnv ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (slots :: List Slot) (pis :: List Ty) (env :: List Arg) (hr :: Ty) (r :: Ty) ->
    substTy c (cohEvidence k0 e0) (galtTyH slots pis env hr r) :~: galtTyH slots (substSlotPis c (cohEvidence k0 e0) slots pis) (substArgs c (cohEvidence k0 e0) env) (substTy c (cohEvidence k0 e0) hr) (substTy c (cohEvidence k0 e0) r)
substGAltTyHEnv _ _ _ _ [] _ _ _ _ = Refl
substGAltTyHEnv c k0 e0 ur (SEx k : slots) pis env hr r = case shiftCohEvidence Zero k0 e0 of
    Refl ->
        case substGAltTyHEnv (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero hr) (shiftTy Zero r) of
            Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) hr of
                    Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                        Refl -> case substParamsDUK Zero c k0 e0 ur env k of
                            Refl -> Refl
substGAltTyHEnv c k0 e0 ur (SEq k1 k2 (MkEqn l rt) : slots) pis env hr r = case shiftCohEvidence Zero k0 e0 of
    Refl ->
        case substGAltTyHEnv (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) slots pis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero hr) (shiftTy Zero r) of
            Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) hr of
                    Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                        Refl -> case substParamsDUK Zero c k0 e0 ur env k1 of
                            Refl -> case substParamsDUK Zero c k0 e0 ur env k2 of
                                Refl -> case substParamsDUTy Zero c k0 e0 ur env l of
                                    Refl -> case substParamsDUTy Zero c k0 e0 ur env rt of
                                        Refl -> Refl
substGAltTyHEnv c k0 e0 ur (SEqR (MkEqn l rt) : slots) pis env hr r = case shiftCohEvidence Zero k0 e0 of
    Refl ->
        case substGAltTyHEnv (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) slots pis (shiftArgs Zero env) (shiftTy Zero hr) (shiftTy Zero r) of
            Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) hr of
                    Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                        Refl -> case substParamsDUTy Zero c k0 e0 ur env l of
                            Refl -> case substParamsDUTy Zero c k0 e0 ur env rt of
                                Refl -> Refl
substGAltTyHEnv c k0 e0 ur (SPrimField p : slots) pis env hr r =
    case substPrimRepTy c (cohEvidence k0 e0) p of
        Refl -> case substGAltTyHead c (cohEvidence k0 e0) slots hr of
            Refl -> case substGAltTyHEnv c k0 e0 ur slots pis env hr r of Refl -> Refl
substGAltTyHEnv c k0 e0 ur (SSizeOrd rel s l rt : slots) pis env hr r =
    case substSizeOrdPred c (cohEvidence k0 e0) rel s (substParamsD Zero env l) (substParamsD Zero env rt) of
        Refl -> case substParamsDUTy Zero c k0 e0 ur env l of
            Refl -> case substParamsDUTy Zero c k0 e0 ur env rt of
                Refl -> case substGAltTyHEnv c k0 e0 ur slots pis env hr r of
                    Refl -> Refl
substGAltTyHEnv c k0 e0 ur (SField _ f : slots) (altPi : pis) env hr r =
    case substGAltTyHead c (cohEvidence k0 e0) slots hr of
        Refl -> case substRetFunH c (cohEvidence k0 e0) ModeP Required altPi (galtTyHead slots hr) (substParamsD Zero env f) (galtTyH slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero hr) (shiftTy Zero r)) of
            Refl -> case shiftCohEvidence Zero k0 e0 of
                Refl ->
                    case substGAltTyHEnv (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero hr) (shiftTy Zero r) of
                        Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                            Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) hr of
                                Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                                    Refl -> case substParamsDUTy Zero c k0 e0 ur env f of
                                        Refl -> Refl
substGAltTyHEnv c k0 e0 ur (SField _ f : slots) [] env hr r =
    case shiftCohEvidence Zero k0 e0 of
        Refl -> case substSlotPisNil (Succ c) (cohEvidence (shiftRArg Zero k0) (shiftE Zero e0)) slots of
            Refl -> case substGAltTyHead c (cohEvidence k0 e0) slots hr of
                Refl -> case substRetFunH c (cohEvidence k0 e0) ModeP Required TMultMany (galtTyHead slots hr) (substParamsD Zero env f) (galtTyH slots [] (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero hr) (shiftTy Zero r)) of
                    Refl ->
                        case substGAltTyHEnv (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) slots [] (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero hr) (shiftTy Zero r) of
                            Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                                Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) hr of
                                    Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                                        Refl -> case substParamsDUTy Zero c k0 e0 ur env f of
                                            Refl -> Refl

-- | 'substGAltTyHEnv' at an environment of type entries.
substGAltTyH ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (slots :: List Slot) (pis :: List Ty) (env :: List Ty) (hr :: Ty) (r :: Ty) ->
    substTy c (cohEvidence k0 e0) (galtTyH slots pis (tyArgs env) hr r) :~: galtTyH slots (substSlotPis c (cohEvidence k0 e0) slots pis) (tyArgs (substTys c (cohEvidence k0 e0) env)) (substTy c (cohEvidence k0 e0) hr) (substTy c (cohEvidence k0 e0) r)
substGAltTyH c k0 e0 ur slots pis env hr r = case substTyArgs c (cohEvidence k0 e0) env of
    Refl -> substGAltTyHEnv c k0 e0 ur slots pis (tyArgs env) hr r

-- | Representation-polymorphic 'applyGAlt' for alternatives typed by 'galtTyH'.
applyGAltH ::
    foreach (sig :: Sig) (g :: List Entry) (alt :: Expr) (slots :: List Slot) (pis :: List Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) (hr :: Ty) (r :: Ty) ->
    HasTypeM m sig g alt (galtTyH slots pis env hr r) ->
    SlotsOkM m sig g slots xs kos es env ->
    HasTypeM m sig g (applySlots slots alt xs kos es) r
applyGAltH _ _ _ [] _ [] [] [] _ _ _ dalt SlotsNil = dalt
applyGAltH sig g alt (SEx _ : slots) pis (x : xs) kos es env hr r dalt (SlotsEx kx rest) = case kindedCanon x kx of
    Refl ->
        case substGAltTyHEnv
            Zero
            (RANom (CoRefl unitBody))
            (unreflect x)
            Refl
            slots
            pis
            (ArgTy (TVar Zero) : shiftArgs Zero env)
            (shiftTy Zero hr)
            (shiftTy Zero r) of
            Refl -> case substShiftArgs Zero (typeRepl x) env of
                Refl -> case substShiftTy Zero (typeRepl x) hr of
                    Refl -> case substShiftTy Zero (typeRepl x) r of
                        Refl -> applyGAltH sig g (ETApp alt x) slots (substSlotPis Zero (typeRepl x) slots pis) xs kos es (ArgTy x : env) hr r (TyTApp dalt kx) rest
applyGAltH sig g alt (SEq _ _ _ : slots) pis xs (RANom k : kos) es env hr r dalt (SlotsEq dk rest) =
    case substGAltTyHEnv
        Zero
        (RANom k)
        (ETy unitBody)
        Refl
        slots
        pis
        (ArgCo (CoVar Zero) : shiftArgs Zero env)
        (shiftTy Zero hr)
        (shiftTy Zero r) of
        Refl -> case substShiftArgs Zero (coerRepl k) env of
            Refl -> case substShiftTy Zero (coerRepl k) hr of
                Refl -> case substShiftTy Zero (coerRepl k) r of
                    Refl -> applyGAltH sig g (ECoApp alt k) slots (substSlotPis Zero (coerRepl k) slots pis) xs kos es (ArgCo k : env) hr r (TyCoApp dalt dk) rest
applyGAltH sig g alt (SEqR _ : slots) pis xs (RARep k : kos) es env hr r dalt (SlotsEqR dk rest) =
    case substGAltTyHEnv
        Zero
        (RARep k)
        (ETy unitBody)
        Refl
        slots
        pis
        (shiftArgs Zero env)
        (shiftTy Zero hr)
        (shiftTy Zero r) of
        Refl -> case substShiftArgs Zero (repRepl k) env of
            Refl -> case substShiftTy Zero (repRepl k) hr of
                Refl -> case substShiftTy Zero (repRepl k) r of
                    Refl -> applyGAltH sig g (ECoAppR alt k) slots (substSlotPis Zero (repRepl k) slots pis) xs kos es env hr r (TyCoAppR dalt dk) rest
applyGAltH sig g alt (SPrimField p : slots) pis xs kos (e : es) env hr r dalt (SlotsPrim de rest) =
    applyGAltH
        sig
        g
        (EApp alt (ELam ModeP TMultMany TMatchability (shiftE Zero e)))
        slots
        pis
        xs
        kos
        es
        env
        hr
        r
        (TyApp dalt (TyLam KMultMany icrLifted KMatchability (tyWk sig Zero g e InsZ de) (fTyTPrim p) (primitiveResult p)))
        rest
applyGAltH sig g alt (SSizeOrd _ _ _ _ : slots) pis xs (RASizeOrd ev : kos) es env hr r dalt (SlotsSizeOrd dev rest) =
    applyGAltH sig g (ESizeOrdApp alt ev) slots pis xs kos es env hr r (TySizeOrdApp dalt dev) rest
applyGAltH sig g alt (SField _ f : slots) (altPi : pis) xs kos (e : es) env hr r dalt (SlotsField _ de rest) =
    case substGAltTyHEnv
        Zero
        (RANom (CoRefl unitBody))
        e
        (typedCanon sig e de)
        slots
        pis
        (ArgTy (TVar Zero) : shiftArgs Zero env)
        (shiftTy Zero hr)
        (shiftTy Zero r) of
        Refl -> case substShiftArgs Zero (termRepl e) env of
            Refl -> case substShiftTy Zero (termRepl e) hr of
                Refl -> case substShiftTy Zero (termRepl e) r of
                    Refl ->
                        applyGAltH
                            sig
                            g
                            (EApp alt e)
                            slots
                            (substSlotPis Zero (termRepl e) slots pis)
                            xs
                            kos
                            es
                            (ArgTy (reflect e) : env)
                            hr
                            r
                            (applyFunction (mkRetFunH ModeP Required altPi (galtTyHead slots hr) (substParamsD Zero env f) (galtTyH slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero hr) (shiftTy Zero r))) e (retFunctionH ModeP Required altPi (galtTyHead slots hr) (substParamsD Zero env f) (galtTyH slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero hr) (shiftTy Zero r))) dalt de)
                            rest
applyGAltH sig g alt (SField _ f : slots) [] xs kos (e : es) env hr r dalt (SlotsField _ de rest) =
    case substGAltTyHEnv
        Zero
        (RANom (CoRefl unitBody))
        e
        (typedCanon sig e de)
        slots
        []
        (ArgTy (TVar Zero) : shiftArgs Zero env)
        (shiftTy Zero hr)
        (shiftTy Zero r) of
        Refl -> case substShiftArgs Zero (termRepl e) env of
            Refl -> case substShiftTy Zero (termRepl e) hr of
                Refl -> case substShiftTy Zero (termRepl e) r of
                    Refl ->
                        applyGAltH
                            sig
                            g
                            (EApp alt e)
                            slots
                            (substSlotPis Zero (termRepl e) slots [])
                            xs
                            kos
                            es
                            (ArgTy (reflect e) : env)
                            hr
                            r
                            (applyFunction (mkRetFunH ModeP Required TMultMany (galtTyHead slots hr) (substParamsD Zero env f) (galtTyH slots [] (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero hr) (shiftTy Zero r))) e (retFunctionH ModeP Required TMultMany (galtTyHead slots hr) (substParamsD Zero env f) (galtTyH slots [] (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero hr) (shiftTy Zero r))) dalt de)
                            rest

-- | A coherent substitution moves into the type of an alternative of a GADT retained match.
substGAltRTyEnv ::
    forall d j.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (slots :: List Slot) (pis :: List Ty) (env :: List Arg) (i :: Ty) (ts :: List Ty) (ord :: List SlotTag) (r :: Ty) (accXs :: List Ty) (accKos :: List RArg) (accEs :: List Expr) ->
    substTy c (cohEvidence k0 e0) (galtRTy slots pis env i d j ts ord r accXs accKos accEs)
        :~: galtRTy slots (substSlotPis c (cohEvidence k0 e0) slots pis) (substArgs c (cohEvidence k0 e0) env) (substTy c (cohEvidence k0 e0) i) d j (substTys c (cohEvidence k0 e0) ts) ord (substTy c (cohEvidence k0 e0) r) (substTys c (cohEvidence k0 e0) accXs) (substRArgs c (cohEvidence k0 e0) accKos) (substEs c (cohEvidence k0 e0) accEs)
substGAltRTyEnv c k0 e0 _ [] _ _ _ ts ord r accXs accKos accEs =
    case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
        Refl -> case substTConAppE @d c (cohEvidence k0 e0) ts of
            Refl -> case substReflectCon @d @j c k0 e0 ts ord (revTys accXs) (revRArgs accKos) (revEs accEs) of
                Refl -> case substRevTys c (cohEvidence k0 e0) accXs of
                    Refl -> case substRevRArgs c (cohEvidence k0 e0) accKos of
                        Refl -> case substRevEs c (cohEvidence k0 e0) accEs of
                            Refl -> Refl
substGAltRTyEnv c k0 e0 ur (SEx k : slots) pis env i ts ord r accXs accKos accEs =
    case shiftCohEvidence Zero k0 e0 of
        Refl ->
            case substGAltRTyEnv @d @j (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero i) (shiftTys Zero ts) ord (shiftTy Zero r) (TVar Zero : shiftTys Zero accXs) (shiftRArgs Zero accKos) (shiftEs Zero accEs) of
                Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                    Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) i of
                        Refl -> case shiftSubstTys Zero c LEZero (cohEvidence k0 e0) ts of
                            Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                                Refl -> case shiftSubstTys Zero c LEZero (cohEvidence k0 e0) accXs of
                                    Refl -> case shiftSubstRArgs Zero c LEZero (cohEvidence k0 e0) accKos of
                                        Refl -> case shiftSubstEs Zero c LEZero (cohEvidence k0 e0) accEs of
                                            Refl -> case substParamsDUK Zero c k0 e0 ur env k of
                                                Refl -> Refl
substGAltRTyEnv c k0 e0 ur (SEq k1 k2 (MkEqn l rt) : slots) pis env i ts ord r accXs accKos accEs =
    case shiftCohEvidence Zero k0 e0 of
        Refl ->
            case substGAltRTyEnv @d @j (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) slots pis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero i) (shiftTys Zero ts) ord (shiftTy Zero r) (shiftTys Zero accXs) (RANom (CoVar Zero) : shiftRArgs Zero accKos) (shiftEs Zero accEs) of
                Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                    Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) i of
                        Refl -> case shiftSubstTys Zero c LEZero (cohEvidence k0 e0) ts of
                            Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                                Refl -> case shiftSubstTys Zero c LEZero (cohEvidence k0 e0) accXs of
                                    Refl -> case shiftSubstRArgs Zero c LEZero (cohEvidence k0 e0) accKos of
                                        Refl -> case shiftSubstEs Zero c LEZero (cohEvidence k0 e0) accEs of
                                            Refl -> case substParamsDUK Zero c k0 e0 ur env k1 of
                                                Refl -> case substParamsDUK Zero c k0 e0 ur env k2 of
                                                    Refl -> case substParamsDUTy Zero c k0 e0 ur env l of
                                                        Refl -> case substParamsDUTy Zero c k0 e0 ur env rt of
                                                            Refl -> Refl
substGAltRTyEnv c k0 e0 ur (SEqR (MkEqn l rt) : slots) pis env i ts ord r accXs accKos accEs =
    case shiftCohEvidence Zero k0 e0 of
        Refl ->
            case substGAltRTyEnv @d @j (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) slots pis (shiftArgs Zero env) (shiftTy Zero i) (shiftTys Zero ts) ord (shiftTy Zero r) (shiftTys Zero accXs) (RARep (RCoVar Zero) : shiftRArgs Zero accKos) (shiftEs Zero accEs) of
                Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                    Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) i of
                        Refl -> case shiftSubstTys Zero c LEZero (cohEvidence k0 e0) ts of
                            Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                                Refl -> case shiftSubstTys Zero c LEZero (cohEvidence k0 e0) accXs of
                                    Refl -> case shiftSubstRArgs Zero c LEZero (cohEvidence k0 e0) accKos of
                                        Refl -> case shiftSubstEs Zero c LEZero (cohEvidence k0 e0) accEs of
                                            Refl -> case substParamsDUTy Zero c k0 e0 ur env l of
                                                Refl -> case substParamsDUTy Zero c k0 e0 ur env rt of
                                                    Refl -> Refl
substGAltRTyEnv _ _ _ _ (SPrimField _ : _) _ _ _ _ _ _ _ _ _ = Refl
substGAltRTyEnv _ _ _ _ (SSizeOrd _ _ _ _ : _) _ _ _ _ _ _ _ _ _ = Refl
substGAltRTyEnv c k0 e0 ur (SField _ f : slots) (_ : pis) env i ts ord r accXs accKos accEs =
    case shiftCohEvidence Zero k0 e0 of
        Refl ->
            case substGAltRTyEnv @d @j (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero i) (shiftTys Zero ts) ord (shiftTy Zero r) (shiftTys Zero accXs) (shiftRArgs Zero accKos) (EVar Zero : shiftEs Zero accEs) of
                Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                    Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) i of
                        Refl -> case shiftSubstTys Zero c LEZero (cohEvidence k0 e0) ts of
                            Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                                Refl -> case shiftSubstTys Zero c LEZero (cohEvidence k0 e0) accXs of
                                    Refl -> case shiftSubstRArgs Zero c LEZero (cohEvidence k0 e0) accKos of
                                        Refl -> case shiftSubstEs Zero c LEZero (cohEvidence k0 e0) accEs of
                                            Refl -> case substParamsDUTy Zero c k0 e0 ur env f of
                                                Refl -> Refl
substGAltRTyEnv c k0 e0 ur (SField _ f : slots) [] env i ts ord r accXs accKos accEs =
    case shiftCohEvidence Zero k0 e0 of
        Refl -> case substSlotPisNil (Succ c) (cohEvidence (shiftRArg Zero k0) (shiftE Zero e0)) slots of
            Refl ->
                case substGAltRTyEnv @d @j (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) slots [] (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero i) (shiftTys Zero ts) ord (shiftTy Zero r) (shiftTys Zero accXs) (shiftRArgs Zero accKos) (EVar Zero : shiftEs Zero accEs) of
                    Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                        Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) i of
                            Refl -> case shiftSubstTys Zero c LEZero (cohEvidence k0 e0) ts of
                                Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                                    Refl -> case shiftSubstTys Zero c LEZero (cohEvidence k0 e0) accXs of
                                        Refl -> case shiftSubstRArgs Zero c LEZero (cohEvidence k0 e0) accKos of
                                            Refl -> case shiftSubstEs Zero c LEZero (cohEvidence k0 e0) accEs of
                                                Refl -> case substParamsDUTy Zero c k0 e0 ur env f of
                                                    Refl -> Refl

-- | 'substGAltRTyEnv' at an environment of type entries.
substGAltRTy ::
    forall d j.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (slots :: List Slot) (pis :: List Ty) (env :: List Ty) (i :: Ty) (ts :: List Ty) (ord :: List SlotTag) (r :: Ty) (accXs :: List Ty) (accKos :: List RArg) (accEs :: List Expr) ->
    substTy c (cohEvidence k0 e0) (galtRTy slots pis (tyArgs env) i d j ts ord r accXs accKos accEs)
        :~: galtRTy slots (substSlotPis c (cohEvidence k0 e0) slots pis) (tyArgs (substTys c (cohEvidence k0 e0) env)) (substTy c (cohEvidence k0 e0) i) d j (substTys c (cohEvidence k0 e0) ts) ord (substTy c (cohEvidence k0 e0) r) (substTys c (cohEvidence k0 e0) accXs) (substRArgs c (cohEvidence k0 e0) accKos) (substEs c (cohEvidence k0 e0) accEs)
substGAltRTy c k0 e0 ur slots pis env i ts ord r accXs accKos accEs = case substTyArgs c (cohEvidence k0 e0) env of
    Refl -> substGAltRTyEnv @d @j c k0 e0 ur slots pis (tyArgs env) i ts ord r accXs accKos accEs

{- | An alternative of a GADT retained match, applied to the constructor
arguments in telescope order, has the type of a function of the refinement
coercion @i ~ reflect (ECon d j ts ord xs kos es)@.
-}
applyGAltR ::
    forall m.
    foreach (sig :: Sig) (g :: List Entry) (alt :: Expr) (slots :: List Slot) (pis :: List Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) (i :: Ty) (d :: Nat) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (r :: Ty) (accXs :: List Ty) (accKos :: List RArg) (accEs :: List Expr) ->
    GadtRetSlots slots ->
    HasTypeM m sig g alt (galtRTy slots pis env i d j ts ord r accXs accKos accEs) ->
    SlotsOkM m sig g slots xs kos es env ->
    HasTypeM m sig g (applySlots slots alt xs kos es) (TCoArr (KVal (tConApp d ts)) (KVal (tConApp d ts)) i (reflect (ECon d j ts ord (revAppendTys accXs xs) (revAppendRArgs accKos kos) (revAppendEs accEs es))) (shiftTy Zero r))
applyGAltR _ _ _ [] _ [] [] [] _ _ _ _ _ _ _ _ _ _ GRSNil dalt SlotsNil = dalt
applyGAltR sig g alt (SEx _ : slots) pis (x : xs) kos es env i d j ts ord r accXs accKos accEs (GRSEx grs) dalt (SlotsEx kx rest) =
    case kindedCanon x kx of
        Refl ->
            case substGAltRTyEnv @d @j Zero (RANom (CoRefl unitBody)) (unreflect x) Refl slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero i) (shiftTys Zero ts) ord (shiftTy Zero r) (TVar Zero : shiftTys Zero accXs) (shiftRArgs Zero accKos) (shiftEs Zero accEs) of
                Refl -> case substShiftArgs Zero (typeRepl x) env of
                    Refl -> case substShiftTy Zero (typeRepl x) i of
                        Refl -> case substShiftTys Zero (typeRepl x) ts of
                            Refl -> case substShiftTy Zero (typeRepl x) r of
                                Refl -> case substShiftTys Zero (typeRepl x) accXs of
                                    Refl -> case substShiftRArgs Zero (typeRepl x) accKos of
                                        Refl -> case substShiftEs Zero (typeRepl x) accEs of
                                            Refl ->
                                                applyGAltR
                                                    sig
                                                    g
                                                    (ETApp alt x)
                                                    slots
                                                    (substSlotPis Zero (typeRepl x) slots pis)
                                                    xs
                                                    kos
                                                    es
                                                    (ArgTy x : env)
                                                    i
                                                    d
                                                    j
                                                    ts
                                                    ord
                                                    r
                                                    (x : accXs)
                                                    accKos
                                                    accEs
                                                    grs
                                                    (TyTApp dalt kx)
                                                    rest
applyGAltR sig g alt (SEq _ _ _ : slots) pis xs (RANom k : kos) es env i d j ts ord r accXs accKos accEs (GRSEq grs) dalt (SlotsEq dk rest) =
    case substGAltRTyEnv @d @j Zero (RANom k) (ETy unitBody) Refl slots pis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero i) (shiftTys Zero ts) ord (shiftTy Zero r) (shiftTys Zero accXs) (RANom (CoVar Zero) : shiftRArgs Zero accKos) (shiftEs Zero accEs) of
        Refl -> case substShiftArgs Zero (coerRepl k) env of
            Refl -> case substShiftTy Zero (coerRepl k) i of
                Refl -> case substShiftTys Zero (coerRepl k) ts of
                    Refl -> case substShiftTy Zero (coerRepl k) r of
                        Refl -> case substShiftTys Zero (coerRepl k) accXs of
                            Refl -> case substShiftRArgs Zero (coerRepl k) accKos of
                                Refl -> case substShiftEs Zero (coerRepl k) accEs of
                                    Refl ->
                                        applyGAltR
                                            sig
                                            g
                                            (ECoApp alt k)
                                            slots
                                            (substSlotPis Zero (coerRepl k) slots pis)
                                            xs
                                            kos
                                            es
                                            (ArgCo k : env)
                                            i
                                            d
                                            j
                                            ts
                                            ord
                                            r
                                            accXs
                                            (RANom k : accKos)
                                            accEs
                                            grs
                                            (TyCoApp dalt dk)
                                            rest
applyGAltR sig g alt (SEqR _ : slots) pis xs (RARep k : kos) es env i d j ts ord r accXs accKos accEs (GRSEqR grs) dalt (SlotsEqR dk rest) =
    case substGAltRTyEnv @d @j Zero (RARep k) (ETy unitBody) Refl slots pis (shiftArgs Zero env) (shiftTy Zero i) (shiftTys Zero ts) ord (shiftTy Zero r) (shiftTys Zero accXs) (RARep (RCoVar Zero) : shiftRArgs Zero accKos) (shiftEs Zero accEs) of
        Refl -> case substShiftArgs Zero (repRepl k) env of
            Refl -> case substShiftTy Zero (repRepl k) i of
                Refl -> case substShiftTys Zero (repRepl k) ts of
                    Refl -> case substShiftTy Zero (repRepl k) r of
                        Refl -> case substShiftTys Zero (repRepl k) accXs of
                            Refl -> case substShiftRArgs Zero (repRepl k) accKos of
                                Refl -> case substShiftEs Zero (repRepl k) accEs of
                                    Refl ->
                                        applyGAltR
                                            sig
                                            g
                                            (ECoAppR alt k)
                                            slots
                                            (substSlotPis Zero (repRepl k) slots pis)
                                            xs
                                            kos
                                            es
                                            env
                                            i
                                            d
                                            j
                                            ts
                                            ord
                                            r
                                            accXs
                                            (RARep k : accKos)
                                            accEs
                                            grs
                                            (TyCoAppR dalt dk)
                                            rest
applyGAltR sig g alt (SField _ _ : slots) (_ : pis) xs kos (e : es) env i d j ts ord r accXs accKos accEs (GRSField grs) dalt (SlotsField _ de rest) =
    case substGAltRTyEnv @d @j Zero (RANom (CoRefl unitBody)) e (typedCanon sig e de) slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero i) (shiftTys Zero ts) ord (shiftTy Zero r) (shiftTys Zero accXs) (shiftRArgs Zero accKos) (EVar Zero : shiftEs Zero accEs) of
        Refl -> case substShiftArgs Zero (termRepl e) env of
            Refl -> case substShiftTy Zero (termRepl e) i of
                Refl -> case substShiftTys Zero (termRepl e) ts of
                    Refl -> case substShiftTy Zero (termRepl e) r of
                        Refl -> case substShiftTys Zero (termRepl e) accXs of
                            Refl -> case substShiftRArgs Zero (termRepl e) accKos of
                                Refl -> case substShiftEs Zero (termRepl e) accEs of
                                    Refl ->
                                        applyGAltR
                                            sig
                                            g
                                            (EApp alt e)
                                            slots
                                            (substSlotPis Zero (termRepl e) slots pis)
                                            xs
                                            kos
                                            es
                                            (ArgTy (reflect e) : env)
                                            i
                                            d
                                            j
                                            ts
                                            ord
                                            r
                                            accXs
                                            accKos
                                            (e : accEs)
                                            grs
                                            (TyAppR dalt de)
                                            rest
applyGAltR sig g alt (SField _ _ : slots) [] xs kos (e : es) env i d j ts ord r accXs accKos accEs (GRSField grs) dalt (SlotsField _ de rest) =
    case substGAltRTyEnv @d @j Zero (RANom (CoRefl unitBody)) e (typedCanon sig e de) slots [] (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero i) (shiftTys Zero ts) ord (shiftTy Zero r) (shiftTys Zero accXs) (shiftRArgs Zero accKos) (EVar Zero : shiftEs Zero accEs) of
        Refl -> case substShiftArgs Zero (termRepl e) env of
            Refl -> case substShiftTy Zero (termRepl e) i of
                Refl -> case substShiftTys Zero (termRepl e) ts of
                    Refl -> case substShiftTy Zero (termRepl e) r of
                        Refl -> case substShiftTys Zero (termRepl e) accXs of
                            Refl -> case substShiftRArgs Zero (termRepl e) accKos of
                                Refl -> case substShiftEs Zero (termRepl e) accEs of
                                    Refl ->
                                        applyGAltR
                                            sig
                                            g
                                            (EApp alt e)
                                            slots
                                            (substSlotPis Zero (termRepl e) slots [])
                                            xs
                                            kos
                                            es
                                            (ArgTy (reflect e) : env)
                                            i
                                            d
                                            j
                                            ts
                                            ord
                                            r
                                            accXs
                                            accKos
                                            (e : accEs)
                                            grs
                                            (TyAppR dalt de)
                                            rest

-- | Build a curried kinding derivation for @applyTyArgs f ts@ from 'KArgs'.
kArgsToKindAcc ::
    forall sig g.
    foreach (f :: Ty) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    HasKind sig g f (substParamsKind env (declKind ks)) ->
    KArgs sig g ts ks env ->
    HasKind sig g (applyTyArgs f ts) KType
kArgsToKindAcc _ [] [] _ hf KArgsNil = hf
kArgsToKindAcc f (t : ts) (_ : ks) env hf (KArgsCons ht ka) =
    case kindedCanon t ht of
        Refl -> case substParamsInstDK Zero (unreflect t) Refl (ArgTy (TVar Zero) : shiftArgs Zero (tyArgs env)) Refl (declKind ks) of
            Refl -> case substShiftArgs Zero (typeRepl t) (tyArgs env) of
                Refl -> kArgsToKindAcc (TApp f t) ts ks (t : env) (KApp hf ht (substParamsKindDTRK @(Succ Zero) @(ArgTy (TVar Zero) : shiftArgs Zero (tyArgs env)) (declKindTRK ks))) ka
kArgsToKindAcc _ [] (_ : _) _ _ ka = case ka of {}
kArgsToKindAcc _ (_ : _) [] _ _ ka = case ka of {}

-- | Build a curried kinding derivation @HasKind sig g (tConApp d ts) KType@ from 'KArgs'.
kArgsToKind ::
    forall sig g decl.
    (rigidDecl decl ~ True) =>
    foreach (d :: Nat) (ts :: List Ty) (ks :: List Kind) ->
    declParams decl :~: ks ->
    Lookup sig d decl ->
    KArgs sig g ts ks [] ->
    HasKind sig g (tConApp d ts) KType
kArgsToKind d ts ks Refl ld ka = kArgsToKindAcc (TCon d) ts ks [] (KCon ld) ka

-- | A prefix of 'KArgs' accumulated from left to right.
type KArgsRev :: Sig -> List Entry -> List Ty -> List Kind -> List Ty -> List Kind -> Type
data KArgsRev sig g revTs ksRest env ksAll where
    KARStart :: KArgsRev sig g [] ks [] ks
    KARSnoc ::
        KArgsRev sig g revTs (k : ksRest) env ksAll ->
        HasKind sig g t (substParamsKind env k) ->
        KArgsRev sig g (t : revTs) ksRest (t : env) ksAll

-- | Reverse a 'KArgsRev' prefix onto a 'KArgs' suffix.
kArgsRevToKArgs ::
    KArgsRev sig g revTs ksRest env ksAll ->
    KArgs sig g suf ksRest env ->
    KArgs sig g (revAppendTys revTs suf) ksAll []
kArgsRevToKArgs KARStart ka = ka
kArgsRevToKArgs (KARSnoc kar ht) ka = kArgsRevToKArgs kar (KArgsCons ht ka)

-- | Result of walking a constructor-headed kinding spine.
type SpineKindRes :: Sig -> List Entry -> List Ty -> List Ty -> List Kind -> Kind -> Type
data SpineKindRes sig g acc allTs ksAll kOut where
    SpineKindRes ::
        Is2 revTs env ->
        Is ksRest ->
        KArgsRev sig g revTs ksRest env ksAll ->
        kOut :~: substParamsKind env (declKind ksRest) ->
        revAppendTys revTs acc :~: allTs ->
        SpineKindRes sig g acc allTs ksAll kOut

-- | Walk a constructor-headed kinding derivation to collect its 'KArgsRev'.
kindSpineWalk ::
    forall sig g decl d allTs ksAll kOut.
    foreach (u :: Ty) (acc :: List Ty) ->
    declParams decl :~: ksAll ->
    Is ksAll ->
    Lookup sig d decl ->
    HasKind sig g u kOut ->
    tConSpineAcc u acc :~: IsConSpine d allTs ->
    SpineKindRes sig g acc allTs ksAll kOut
kindSpineWalk (TCon _) _ Refl (Is ksAll) ld (KCon ld') Refl =
    case lookupUnique ld' ld of
        Refl -> SpineKindRes (Is2 [] []) (Is ksAll) KARStart Refl Refl
kindSpineWalk (TApp f a) acc eqKs iks ld (KApp hf ha _) eqSp =
    case kindSpineWalk f (a : acc) eqKs iks ld hf eqSp of
        SpineKindRes (Is2 revTs env) (Is ksRest) kar eqK eqRev -> case ksRest of
            [] -> case eqK of {}
            _ : ksRest' -> case eqK of
                Refl -> case kindedCanon a ha of
                    Refl -> case substParamsInstDK Zero (unreflect a) Refl (ArgTy (TVar Zero) : shiftArgs Zero (tyArgs env)) Refl (declKind ksRest') of
                        Refl -> case substShiftArgs Zero (typeRepl a) (tyArgs env) of
                            Refl -> SpineKindRes (Is2 (a : revTs) (a : env)) (Is ksRest') (KARSnoc kar ha) Refl eqRev
kindSpineWalk (TVar _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk TSort _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TTypeHead _ _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk TLevity _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TLevVal _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk TRuntimeRep _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TRepBoxed _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TRepScalar _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TRepTuple _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TRepSum _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TStatePrim _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TUnboxedTuple _ _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TUnboxedSum _ _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk TMatchability _ _ _ _ _ eq = case eq of {}
kindSpineWalk TMultiplicity _ _ _ _ _ eq = case eq of {}
kindSpineWalk TMultOne _ _ _ _ _ eq = case eq of {}
kindSpineWalk TMultMany _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TMultMul _ _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk TSize _ _ _ _ _ eq = case eq of {}
kindSpineWalk TExtSize _ _ _ _ _ eq = case eq of {}
kindSpineWalk TSize0 _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TSizeUp _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TSizeMax _ _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TSizeFin _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk TSizeInfty _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TSizeLt _ _ _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TSizeLe _ _ _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TSizeSub _ _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TDelayed _ _ _ _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TSizeArr _ _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TArr _ _ _ _ _ _ _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TPrim _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TSolo _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (THidden _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TFam _ _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TAll _ _ _ _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TExists _ _ _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TPi _ _ _ _ _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TCoArr _ _ _ _ _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TCoArrR _ _ _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TCast _ _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TCApp _ _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TPro _ _ _ _) _ _ _ _ _ eq = case eq of {}
kindSpineWalk (TTm _) _ _ _ _ _ eq = case eq of {}

-- | Extract 'KArgs' from a curried kinding derivation @HasKind sig g u KType@ on a constructor spine.
kindToKArgs ::
    forall sig g decl d ts ks.
    foreach (u :: Ty) ->
    declParams decl :~: ks ->
    Is ks ->
    Lookup sig d decl ->
    HasKind sig g u KType ->
    tConSpine u :~: IsConSpine d ts ->
    KArgs sig g ts ks []
kindToKArgs u eqKs iks ld hk eqSp =
    case kindSpineWalk u [] eqKs iks ld hk eqSp of
        SpineKindRes _ (Is ksRest) kar eqK eqRev -> case ksRest of
            [] -> case eqRev of
                Refl -> kArgsRevToKArgs kar KArgsNil
            _ : _ -> case eqK of {}

-- | Apply either endpoint representation at its instantiated scoped codomain.
applyFunction :: foreach (t :: Ty) (e :: Expr) -> FunView t tm mp a b -> HasTypeM m sig g f t -> HasTypeM m sig g e a -> HasTypeM m sig g (EApp f e) (instTm b e)
applyFunction (TArr _ _ _ _ _ _ b) e OrdinaryFun df de = case substShiftTy Zero (termRepl e) b of Refl -> TyApp df de
applyFunction (TPi _ _ _ _ _) _ RetainedFun df de = TyAppR df de

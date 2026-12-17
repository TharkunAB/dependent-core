{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Progress for the second kernel: a closed typed expression is a value or
takes a step. The step relation is in "DHCore.Dep.Step". The push of a cast
into a constructor needs consistency ("DHCore.Dep.Complete"): the right
type of the coercion is a datatype type, and its coercion derivation supplies
the target spine.
-}
module DHCore.Dep.Eval (
    Progress (..),
    SoloSelection (..),
    selectSoloValue,
    VisiblePackage (..),
    observePackage (..),
    progress (..),
    Picked (..),
    pickAlt,
    pickAltR,
) where

import DHCore.Dep.Complete (
    JoinCon (..),
    NonMatchHead (..),
    NonMultHead (..),
    NonPrimHead (..),
    OpenFunSpine (..),
    RigidNodeHead (..),
    absurdOpenWith,
    openConWith,
    openFunSpine,
    rOpenAllNotCoArr,
    rOpenAllNotCoArrR,
    rOpenAllNotPi,
    rOpenAllSameKind,
    rOpenArrNotAll,
    rOpenArrNotCoArr,
    rOpenArrNotCoArrR,
    rOpenCoArrRoles,
    rOpenDataEq,
    rOpenDataNotAll,
    rOpenDataNotArr,
    rOpenDataNotCoArr,
    rOpenDataNotCoArrR,
    rOpenDataNotExists,
    rOpenDataNotMatch,
    rOpenDataNotMult,
    rOpenDataNotPi,
    rOpenDataNotPrim,
    rOpenDataNotRigid,
    rOpenDataNotVarApp,
    rOpenDelayedSortEq,
    rOpenExistsNotAll,
    rOpenExistsNotArr,
    rOpenExistsNotCoArr,
    rOpenExistsNotCoArrR,
    rOpenExistsNotPi,
    rOpenMatchNotHead,
    rOpenMultNotHead,
    rOpenPiNotCoArr,
    rOpenPiNotCoArrR,
    rOpenPrimEq,
    rOpenPrimNotHead,
    rOpenRigidDisjoint,
    rOpenSizeArrLeNotSub,
    rOpenSizeArrLeSortEq,
    rOpenSizeArrLtNotLe,
    rOpenSizeArrLtNotSub,
    rOpenSizeArrLtSortEq,
    rOpenUSumSameLen,
    rOpenUTupleSameLen,
    tConSpineAccCast,
 )
import DHCore.Dep.Context
import DHCore.Dep.ContextRelevance (relWfCtx)
import DHCore.Dep.Ends (allFreshPlan (..), conPushTy (..), kpushEs (..), kpushKos (..), kpushParams (..), kpushXs (..), planMatchesArgs (..), pushCloseCoEs (..), pushCloseCoKos (..), pushCloseCoXs (..), pushEsOrdR (..), pushKosOrdR (..), pushSizeSubEs (..), pushSizeSubKos (..), pushXsOrdR (..))
import DHCore.Dep.Fresh (Neq (..), neqIrrefl)
import DHCore.Dep.LocalContext (WfCtx, sizeOnlyWfCtx)
import DHCore.Dep.Preserve.Inversion (SplitAppKind (..), splitAppKind)
import DHCore.Dep.Prim.IntAdd (addMachineInt (..))
import DHCore.Dep.Prim.Ops (Op1LitEval (..), Op2LitEval (..), evalPrimOp1Lit (..), evalPrimOp1LitOk, evalPrimOp2Lit (..), evalPrimOp2LitOk)
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Rel (relWkRCo, toIrrel)
import DHCore.Dep.Retained (retFunction)
import DHCore.Dep.Roles (HasLeastRoles (..), LeastRoles, inferLeastRoles)
import DHCore.Dep.Sig (AlgDecl (..), AlgEq (..), FieldsOf (..), LookupAlg (..), RoleTable, lookupAlgUnique, lookupUnique, slotOrder (..))
import DHCore.Dep.Step
import DHCore.Dep.StrictFields
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (Tri (..), tri, triGtToLt)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A closed typed expression is a value or takes a step.
data Progress (sig :: Sig) (e :: Expr) where
    Done :: Value sig [] e -> Progress sig e
    Next :: foreach (e' :: Expr) -> Step sig [] e e' -> Progress sig e

-- | Progress in a context containing only size type variables ('SizeOnlyCtx').
data ProgressIn (sig :: Sig) (g :: List Entry) (e :: Expr) where
    DoneIn :: Value sig g e -> ProgressIn sig g e
    NextIn :: foreach (e' :: Expr) -> Step sig g e e' -> ProgressIn sig g e

-- | Every entry in a 'SizeOnlyCtx' is a size type binder.
sizeOnlyEntry :: SizeOnlyCtx g -> LookupEntry g x en -> en :~: EType (KVal TSize)
sizeOnlyEntry SCNil l = case l of {}
sizeOnlyEntry (SCCons _) EHere = Refl
sizeOnlyEntry (SCCons sc) (EThere l) = case sizeOnlyEntry sc l of Refl -> Refl

-- | A 'SizeOnlyCtx' binds no size-ordering assumptions.
sizeOnlyNoSizeOrd :: SizeOnlyCtx g -> LookupEntry g x (ESizeOrd p) -> r
sizeOnlyNoSizeOrd sc l = case sizeOnlyEntry sc l of {}

-- | A 'SizeOnlyCtx' binds no size-subtyping assumptions.
sizeOnlyNoSizeSub :: SizeOnlyCtx g -> LookupEntry g x (ESizeSub a b) -> r
sizeOnlyNoSizeSub sc l = case sizeOnlyEntry sc l of {}

-- | Type shape of a 'VCloseCo' value (always 'TDelayed' or 'TArr').
type CloseCoValTy :: Ty -> Type
data CloseCoValTy t where
    CCVTDelay :: CloseCoValTy (TDelayed SortExtSize mf TSizeInfty fn)
    CCVTArr :: CloseCoValTy (TArr tm mf mp h1 h2 a b)

closeCoValHasTy :: IsCloseCoVal tgt -> HasType sig g (ECloseCo tgt v) ty -> CloseCoValTy ty
closeCoValHasTy ICCVDelay (TyCloseCo _ _) = CCVTDelay
closeCoValHasTy ICCVArr (TyCloseCo _ _) = CCVTArr

-- | Progress for closed well-typed expressions.
progress ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    Progress sig e
progress sig ws e d = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> case progressIn sig ws rt lr [] SCNil e d of
        DoneIn v -> Done v
        NextIn e' st -> Next e' st

-- | Progress given the signature's inferred least sound role table in a size-only context.
progressIn ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (rt :: RoleTable) ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) ->
    SizeOnlyCtx g ->
    foreach (e :: Expr) ->
    HasType sig g e a ->
    ProgressIn sig g e
progressIn _ _ _ _ _ scCtx (EVar _) (TyVar l) = case sizeOnlyEntry scCtx l of {}
progressIn _ _ _ _ _ scCtx (EVar _) (TyVarR l) = case sizeOnlyEntry scCtx l of {}
progressIn _ _ _ _ _ scCtx (EVar _) (TyVarTR l) = case sizeOnlyEntry scCtx l of {}
progressIn _ _ _ _ _ _ (EMatch _) TyMatch = DoneIn VMatch
progressIn _ _ _ _ _ _ EMultOne TyMultOne = DoneIn VMultOne
progressIn _ _ _ _ _ _ EMultMany TyMultMany = DoneIn VMultMany
progressIn _ _ _ _ _ _ (EMultMul _ _) (TyMultMul _ _) = DoneIn VMultMul
progressIn _ _ _ _ _ _ ESize0 TySize0 = DoneIn VSize0
progressIn _ _ _ _ _ _ (ESizeUp _) (TySizeUp _) = DoneIn VSizeUp
progressIn _ _ _ _ _ _ (ESizeMax _ _) (TySizeMax _ _) = DoneIn VSizeMax
progressIn _ _ _ _ _ _ (ESizeFin _) (TySizeFin _) = DoneIn VSizeFin
progressIn _ _ _ _ _ _ ESizeInfty TySizeInfty = DoneIn VSizeInfty
progressIn _ _ _ _ _ _ (ELam _ _ _ _) _ = DoneIn VLam
progressIn _ _ _ _ _ _ (ESolo _) TySolo{} = DoneIn VSolo
progressIn _ _ _ _ _ _ (EUTuple _ _ _) TyUTuple{} = DoneIn VUTuple
progressIn _ _ _ _ _ _ (EUSum _ _ _ _) TyUSum{} = DoneIn VUSum
progressIn _ _ _ _ _ _ (ELit _) TyLit = DoneIn VLit
progressIn _ _ _ _ _ _ (ELamR _ _ _ _ _) _ = DoneIn VLamR
progressIn _ _ _ _ _ _ (ETLam _ _ _) _ = DoneIn VTLam
progressIn _ _ _ _ _ _ (ECoLam _ _ _) _ = DoneIn VCoLam
progressIn _ _ _ _ _ _ (ECoLamR _ _ _) _ = DoneIn VCoLamR
progressIn _ _ _ _ _ _ (ESizeOrdLam _ _) _ = DoneIn VSizeOrdLam
progressIn _ _ _ _ _ _ (ESizeSubLam _ _ _) _ = DoneIn VSizeSubLam
progressIn _ _ _ _ _ _ (EDelay _ _ _ _) _ = DoneIn VDelay
progressIn sig ws rt lr g scCtx (ECon d i ts ord xs kos es) (TyCon (LookupAlg ld alg) lc _ ok) = case lookupVal sig ld of
    Is decl -> case alg of
        AlgInd -> case decl of
            MkDecl _ cs -> case lookupVal cs lc of
                Is (MkCon slots) -> case strictFieldProgress sig ws rt lr g scCtx slots es ok of
                    AllReady ready -> DoneIn (VCon ready)
                    NextField (Is fs) st -> NextIn (ECon d i ts ord xs kos fs) (SConField st)
        AlgCo -> case decl of
            MkCoDecl _ cs -> case lookupVal cs lc of
                Is (MkCon slots) -> case strictFieldProgress sig ws rt lr g scCtx slots es ok of
                    AllReady ready -> DoneIn (VCon ready)
                    NextField (Is fs) st -> NextIn (ECon d i ts ord xs kos fs) (SConField st)
progressIn _ _ _ _ _ _ (EUnpack _ schema@(TExists _ _ _) p _ body) (TyUnpack _ trk _ _ _) = NextIn (openPackBody (THidden p) (EPrivateField schema p p) body) (SUnpack trk)
progressIn sig ws rt lr g scCtx (EPrivateField schema@(TExists h k b) orig cur) (TyPrivateField trk _ _ dq _) = case progressIn sig ws rt lr g scCtx cur dq of
    NextIn q' st -> NextIn (EPrivateField schema orig q') (SSuspendScrut st)
    DoneIn v -> case observePackageIn sig rt g ws lr scCtx h k b cur v dq of
        VisiblePackageIn (BareWitness fieldValue) -> case cur of
            EPack _ w field -> NextIn (ECastR field (RCoReplay (instTy b w) (instTy b (THidden orig)) orig cur)) (SSuspendPack trk fieldValue)
        VisiblePackageIn (CastWitness fieldValue tags) -> case cur of
            ECastR (EPack source w field) gamma -> case dq of
                TyCastR TyPack{} _ _ -> case source of
                    TExists f k1 b1 -> case pushedParts f k1 b1 k b w field gamma of
                        Is2 w2 e2 -> NextIn (ECastR e2 (RCoReplay (instTy b w2) (instTy b (THidden orig)) orig cur)) (SSuspendCast trk fieldValue tags)
progressIn sig ws rt lr g scCtx (EObservedCase schema@(TExists h k2 b2) orig p r arms) (TyObservedCase _ _ _ _ dp _ _ _ _ _) =
    case progressIn sig ws rt lr g scCtx p dp of
        NextIn p2 st -> NextIn (EObservedCase schema orig p2 r arms) (SObservedScrut st)
        DoneIn val -> case observePackageIn sig rt g ws lr scCtx h k2 b2 p val dp of
            VisiblePackageIn (BareWitness v) -> case p of EPack _ w e -> NextIn (ECase TMultMany e r (openPackArms w (EObservedField schema orig p) arms)) (SObservedPack v)
            VisiblePackageIn (CastWitness v tags) -> case p of
                ECastR (EPack (TExists f k1 b1) w e) co -> case pushedParts f k1 b1 k2 b2 w e co of
                    Is2 w2 e2 -> NextIn (ECase TMultMany e2 r (openPackArms w2 (EObservedField schema orig p) arms)) (SObservedCast v tags)
progressIn sig _ _ _ g _ (EObservedField schema@(TExists _ k2 b2) p end) (TyObservedField obs _ _ tr) =
    case tr of
        StarStep st _ -> case stepTarget sig g p st of Is q -> NextIn (EObservedField schema q end) (SObservedFieldScrut st)
        StarRefl -> case obs of
            BareWitness v -> case p of EPack _ _ e -> NextIn e (SObservedFieldPack v)
            CastWitness v tags -> case p of
                ECastR (EPack (TExists f k1 b1) w e) co -> case pushedParts f k1 b1 k2 b2 w e co of
                    Is2 _ e2 -> NextIn e2 (SObservedFieldCast v tags)
progressIn sig ws rt lr g scCtx (EUnpackNested schema@(TExists h k2 b2) p r arms) (TyUnpackNested _ _ _ dp _ _ _ _) =
    case progressIn sig ws rt lr g scCtx p dp of
        NextIn p' st -> NextIn (EUnpackNested schema p' r arms) (SNestedScrut st)
        DoneIn v -> openNestedPackage sig rt g ws lr scCtx h k2 b2 p r arms v dp
progressIn sig ws rt lr g scCtx (EUnpackCase schema@(TExists h k2 b2) p r arms) (TyUnpackCase _ _ _ dp _ _ _ _) =
    case progressIn sig ws rt lr g scCtx p dp of
        NextIn p' st -> NextIn (EUnpackCase schema p' r arms) (SOpenCaseScrut st)
        DoneIn v -> openPackageCase sig rt g ws lr scCtx h k2 b2 p r arms v dp
progressIn _ _ _ _ _ _ (EUnpackPack _ _ w payload body) _ = NextIn (openPackBody w payload body) SUnpackPack
progressIn sig ws rt lr g scCtx (EPack schema w e) (TyPack _ _ de) = case progressIn sig ws rt lr g scCtx e de of
    NextIn e' st -> NextIn (EPack schema w e') (SPackCong st)
    DoneIn v -> DoneIn (VPack v)
progressIn sig ws rt lr g scCtx (EApp f e) (TyApp df _) = case progressIn sig ws rt lr g scCtx f df of
    NextIn f' s -> NextIn (EApp f' e) (SAppL s)
    DoneIn v -> appStep sig rt g ws lr scCtx f e OrdinaryArrow v df
progressIn sig ws rt lr g scCtx (EApp f e) (TyAppR df _) = case progressIn sig ws rt lr g scCtx f df of
    NextIn f' s -> NextIn (EApp f' e) (SAppL s)
    DoneIn v -> appStep sig rt g ws lr scCtx f e RetainedArrow v df
progressIn sig ws rt lr g scCtx (ETApp e t) (TyTApp de _) = case progressIn sig ws rt lr g scCtx e de of
    NextIn e' s -> NextIn (ETApp e' t) (STAppL s)
    DoneIn v -> tappStep sig rt g ws lr scCtx e t v de
progressIn sig ws rt lr g scCtx (ECoApp f co) (TyCoApp df _) = case progressIn sig ws rt lr g scCtx f df of
    NextIn f' s -> NextIn (ECoApp f' co) (SCoAppL s)
    DoneIn v -> coappStep sig rt g ws lr scCtx f co v df
progressIn sig ws rt lr g scCtx (ECoAppR f co) (TyCoAppR df _) = case progressIn sig ws rt lr g scCtx f df of
    NextIn f' s -> NextIn (ECoAppR f' co) (SCoAppLR s)
    DoneIn v -> rcoappStep sig rt g ws lr scCtx f co v df
progressIn sig ws rt lr g scCtx (ECast e co) (TyCast de dco rt2) = case castView e of
    NotCast eq -> case progressIn sig ws rt lr g scCtx e de of
        NextIn e' s -> NextIn (ECast e' co) (SCastCong eq s)
        DoneIn v -> castStep sig rt g ws lr scCtx e co v de dco rt2
    IsNomCast v c1 -> NextIn (ECast v (CoTrans c1 co)) SCastTrans
    IsRepCast v r1 -> NextIn (ECastR v (RCoTrans r1 (RCoSub co))) SCastNomR
progressIn sig ws rt lr g scCtx (ECastR e rco) (TyCastR de drco rt2) = case castView e of
    NotCast eq -> case progressIn sig ws rt lr g scCtx e de of
        NextIn e' s -> NextIn (ECastR e' rco) (SCastRCong eq s)
        DoneIn v -> castRStep sig rt g ws lr scCtx e rco v de drco rt2
    IsNomCast v c1 -> NextIn (ECastR v (RCoTrans (RCoSub c1) rco)) SCastRNom
    IsRepCast v r1 -> NextIn (ECastR v (RCoTrans r1 rco)) SCastRTrans
progressIn sig ws rt lr g scCtx (ESubMult e sc) (TySubMult de _) = case sc of
    SMCoRefl _ -> NextIn e SSubMultRefl
    SMCoTrans c1 c2 -> NextIn (ESubMult (ESubMult e c1) c2) SSubMultTrans
    SMCoOne _ _ _ _ _ _ _ -> case progressIn sig ws rt lr g scCtx e de of
        NextIn e' s -> NextIn (ESubMult e' sc) (SSubMultCong Refl s)
        DoneIn v -> DoneIn (VSubMult Refl v)
    SMCoArr _ _ _ _ _ _ _ -> case progressIn sig ws rt lr g scCtx e de of
        NextIn e' s -> NextIn (ESubMult e' sc) (SSubMultCong Refl s)
        DoneIn v -> DoneIn (VSubMult Refl v)
    SMCoAll _ _ _ _ -> case progressIn sig ws rt lr g scCtx e de of
        NextIn e' s -> NextIn (ESubMult e' sc) (SSubMultCong Refl s)
        DoneIn v -> DoneIn (VSubMult Refl v)
    SMCoPi _ _ _ _ _ -> case progressIn sig ws rt lr g scCtx e de of
        NextIn e' s -> NextIn (ESubMult e' sc) (SSubMultCong Refl s)
        DoneIn v -> DoneIn (VSubMult Refl v)
progressIn sig ws rt lr g scCtx (ECaseSolo producer arm) (TyCaseSolo _ d _ _) =
    case progressIn sig ws rt lr g scCtx producer d of
        NextIn producer' st -> NextIn (ECaseSolo producer' arm) (SCaseSoloScrut st)
        DoneIn v -> case selectSoloValue sig rt g ws lr (relWfCtx g (sizeOnlyWfCtx scCtx)) (sizeOnlyNoCoer scCtx) producer arm v d of
            SoloSelection selected step -> NextIn selected step
progressIn sig ws rt lr g scCtx (EIntAdd w a b) (TyIntAdd da db) =
    case progressIn sig ws rt lr g scCtx a da of
        NextIn a' s -> NextIn (EIntAdd w a' b) (SIntAddLeft (FieldReduces s))
        DoneIn va -> case primitiveObservation sig rt g ws lr scCtx a va da of
            Reduces (Is a') s -> NextIn (EIntAdd w a' b) (SIntAddLeft s)
            Observed (Is l) -> case da of
                TyLit -> case l of
                    LInt x -> case progressIn sig ws rt lr g scCtx b db of
                        NextIn b' s -> NextIn (EIntAdd w (ELit (LInt x)) b') (SIntAddRight (FieldReduces s))
                        DoneIn vb -> case primitiveObservation sig rt g ws lr scCtx b vb db of
                            Reduces (Is b') s -> NextIn (EIntAdd w (ELit (LInt x)) b') (SIntAddRight s)
                            Observed (Is r) -> case db of
                                TyLit -> case r of
                                    LInt y -> NextIn (ELit (LInt (addMachineInt w x y))) SIntAddValues
progressIn sig ws rt lr g scCtx (EPrimOp1 w op a) (TyPrimOp1 da) =
    case progressIn sig ws rt lr g scCtx a da of
        NextIn a' s -> NextIn (EPrimOp1 w op a') (SPrimOp1Arg (FieldReduces s))
        DoneIn va -> case primitiveObservation sig rt g ws lr scCtx a va da of
            Reduces (Is a') s -> NextIn (EPrimOp1 w op a') (SPrimOp1Arg s)
            Observed (Is l) -> case da of
                TyLit -> case evalPrimOp1LitOk w op l Refl of
                    MkOp1LitEval eqEval _ -> stepPrimOp1Val w op l (evalPrimOp1Lit w op l) Refl eqEval
progressIn sig ws rt lr g scCtx (EPrimOp2 w op a b) (TyPrimOp2 da db) =
    case progressIn sig ws rt lr g scCtx a da of
        NextIn a' s -> NextIn (EPrimOp2 w op a' b) (SPrimOp2Left (FieldReduces s))
        DoneIn va -> case primitiveObservation sig rt g ws lr scCtx a va da of
            Reduces (Is a') s -> NextIn (EPrimOp2 w op a' b) (SPrimOp2Left s)
            Observed (Is l1) -> case da of
                TyLit -> case progressIn sig ws rt lr g scCtx b db of
                    NextIn b' s -> NextIn (EPrimOp2 w op (ELit l1) b') (SPrimOp2Right (FieldReduces s))
                    DoneIn vb -> case primitiveObservation sig rt g ws lr scCtx b vb db of
                        Reduces (Is b') s -> NextIn (EPrimOp2 w op (ELit l1) b') (SPrimOp2Right s)
                        Observed (Is l2) -> case db of
                            TyLit -> case evalPrimOp2LitOk w op l1 l2 Refl Refl of
                                MkOp2LitEval eqEval _ -> stepPrimOp2Val w op l1 l2 (evalPrimOp2Lit w op l1 l2) Refl eqEval
progressIn sig ws rt lr g scCtx (ECaseUTuple e r arm) (TyCaseUTuple de _ _ _) =
    case progressIn sig ws rt lr g scCtx e de of
        NextIn e' s -> NextIn (ECaseUTuple e' r arm) (SCaseUTupleScrut s)
        DoneIn v -> caseUTupleStep sig rt g ws lr scCtx e r arm v de
progressIn sig ws rt lr g scCtx (ECaseUSum e r arms) (TyCaseUSum de _ _ darms) =
    case progressIn sig ws rt lr g scCtx e de of
        NextIn e' s -> NextIn (ECaseUSum e' r arms) (SCaseUSumScrut s)
        DoneIn v -> caseUSumStep sig rt g ws lr scCtx e r arms v de darms
progressIn sig ws rt lr g scCtx (ECaseLit e r keys arms def) (TyCaseLit de _ _ _ _) = case progressIn sig ws rt lr g scCtx e de of
    NextIn e' st -> NextIn (ECaseLit e' r keys arms def) (SCaseLitScrut st)
    DoneIn v -> literalStep sig rt g ws lr scCtx e keys arms def v de
progressIn sig ws rt lr g scCtx (ECaseMatch e r m u) (TyCaseMatch de _ _ _) = case progressIn sig ws rt lr g scCtx e de of
    NextIn e' st -> NextIn (ECaseMatch e' r m u) (SCaseMatchScrut st)
    DoneIn v -> matchStep sig rt g ws lr scCtx e m u v de
progressIn sig ws rt lr g scCtx (ECase q e r alts) (TyCase _ de l@(LookupAlg l0 _) ka _ ok) = case progressIn sig ws rt lr g scCtx e de of
    NextIn e' s -> NextIn (ECase q e' r alts) (SCaseScrut s)
    DoneIn v -> case conPartsKArgs l0 (typeOfD sig g e de) ka of
        Is2 d ts -> caseStep sig rt g ws lr scCtx q d ts e r alts v de l ok
progressIn sig ws rt lr g scCtx (ECaseR q i e co r alts) (TyCaseR _ de _ _ l@(LookupAlg l0 _) ka _ ok) = case progressIn sig ws rt lr g scCtx e de of
    NextIn e' s -> NextIn (ECaseR q i e' (CoTrans co (CoStep e e')) r alts) (SCaseRScrut s)
    DoneIn v -> case conPartsKArgs l0 (typeOfD sig g e de) ka of
        Is2 d ts -> caseRStep sig rt g ws lr scCtx q d ts i e co r alts v de l ok
progressIn _ _ _ _ _ _ (ELet _ _ e b) _ = NextIn (substE Zero (termRepl e) b) SLet
progressIn _ _ _ _ _ _ (EFix a e) _ = NextIn (substE Zero (termRepl (EFix a e)) e) SFix
progressIn sig ws rt lr g scCtx (EAbsurd _ co) (TyAbsurd dco ap _) = absurdOpenWith sig rt g ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) co dco ap
progressIn sig ws rt lr g scCtx (ESizeOrdApp f ev) (TySizeOrdApp df dev) = case progressIn sig ws rt lr g scCtx f df of
    NextIn f' s -> NextIn (ESizeOrdApp f' ev) (SSizeOrdAppL s)
    DoneIn v -> sizeOrdAppStep sig rt g ws lr scCtx f ev v df dev
progressIn sig ws rt lr g scCtx (ESizeSubApp f sc) (TySizeSubApp df _) = case progressIn sig ws rt lr g scCtx f df of
    NextIn f' s -> NextIn (ESizeSubApp f' sc) (SSizeSubAppL s)
    DoneIn v -> sizeSubAppStep sig rt g ws lr scCtx f sc v df
progressIn sig ws rt lr g scCtx (EForce j ev d0) (TyForce dd _ _) = case progressIn sig ws rt lr g scCtx d0 dd of
    NextIn d' s -> NextIn (EForce j ev d') (SForceCong s)
    DoneIn v -> forceStep sig rt g ws lr scCtx j ev d0 v dd
progressIn sig ws rt lr g scCtx (ECoerceSize e sc) (TyCoerceSize de dsc) = case sc of
    SSubVar _ -> case dsc of
        SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
    SubRefl _ -> NextIn e SCoerceSizeRefl
    SubTrans s1 s2 -> NextIn (ECoerceSize (ECoerceSize e s1) s2) SCoerceSizeTrans
    SubCast sc' co -> NextIn (ECast (ECoerceSize (ECast e (CoSym (CoSizeSubL co))) sc') (CoSizeSubR co)) SCoerceSizeCast
    SubFun _ _ _ _ _ -> case progressIn sig ws rt lr g scCtx e de of
        NextIn e' s -> NextIn (ECoerceSize e' sc) (SCoerceSizeCong Refl s)
        DoneIn v -> DoneIn (VCoerceSize Refl v)
    SubDelay _ _ _ _ _ _ _ -> case progressIn sig ws rt lr g scCtx e de of
        NextIn e' s -> NextIn (ECoerceSize e' sc) (SCoerceSizeCong Refl s)
        DoneIn v -> DoneIn (VCoerceSize Refl v)
    SubCov s d pre post i j ev -> case progressIn sig ws rt lr g scCtx e de of
        NextIn e' st -> NextIn (ECoerceSize e' sc) (SCoerceSizeCong Refl st)
        DoneIn v -> case dsc of
            SSubCov ld _ _ _ _ _ _ _ _ -> coerceSizeConStepCov sig rt g ws lr scCtx s d pre post i j ev e v de ld
    SubContra s d pre post i j ev -> case progressIn sig ws rt lr g scCtx e de of
        NextIn e' st -> NextIn (ECoerceSize e' sc) (SCoerceSizeCong Refl st)
        DoneIn v -> case dsc of
            SSubContra ld _ _ _ _ _ _ _ _ -> coerceSizeConStepContra sig rt g ws lr scCtx s d pre post i j ev e v de ld
progressIn sig ws rt lr g scCtx (ECloseCo tgt body) (TyCloseCo tok db) =
    case progressIn sig ws rt lr (EType (kVal TSize) : g) (SCCons scCtx) body db of
        NextIn body' st -> NextIn (ECloseCo tgt body') (SCloseCoCong st)
        DoneIn vv -> case tok of
            CCTOkDelay _ _ -> DoneIn (VCloseCo ICCVDelay vv)
            CCTOkArr _ _ _ _ -> DoneIn (VCloseCo ICCVArr vv)
            CCTOkCon ld _ _ _ _ consOk -> case tgt of
                CCTCon d pre post plans -> closeCoConStep sig rt g ws lr scCtx d pre post plans body vv db ld consOk
progressIn _ _ _ _ _ _ (ETy _) d = case d of {}

-- | Select the arm for a closed matchability value.
matchStep ::
    forall r.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (e :: Expr) (m :: Expr) (u :: Expr) ->
    Value sig g e -> HasType sig g e TMatchability -> ProgressIn sig g (ECaseMatch e r m u)
matchStep _ _ _ _ _ scCtx (EMatch Matchable) m _ VMatch TyMatch = NextIn m SCaseMatchM
matchStep _ _ _ _ _ scCtx (EMatch Unmatchable) _ u VMatch TyMatch = NextIn u SCaseMatchU
matchStep _ _ _ _ _ scCtx _ _ _ VMultOne d = case d of {}
matchStep _ _ _ _ _ scCtx _ _ _ VMultMany d = case d of {}
matchStep _ _ _ _ _ scCtx _ _ _ VMultMul d = case d of {}
matchStep _ _ _ _ _ scCtx _ _ _ VSize0 d = case d of {}
matchStep _ _ _ _ _ scCtx _ _ _ VSizeUp d = case d of {}
matchStep _ _ _ _ _ scCtx _ _ _ VSizeMax d = case d of {}
matchStep _ _ _ _ _ scCtx _ _ _ VSizeFin d = case d of {}
matchStep _ _ _ _ _ scCtx _ _ _ VSizeInfty d = case d of {}
matchStep _ _ _ _ _ scCtx _ _ _ VSizeOrdLam d = case d of {}
matchStep _ _ _ _ _ scCtx _ _ _ VSizeSubLam d = case d of {}
matchStep _ _ _ _ _ scCtx _ _ _ VDelay d = case d of {}
matchStep _ _ _ _ _ scCtx _ _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
matchStep _ _ _ _ _ _ _ _ _ (VCloseCo iccv _) d@TyCloseCo{} = case closeCoValHasTy iccv d of {}
matchStep _ _ _ _ _ scCtx _ _ _ VLit d = case d of {}
matchStep _ _ _ _ _ scCtx _ _ _ VSolo d = case d of {}
matchStep _ _ _ _ _ scCtx _ _ _ VUTuple d = case d of {}
matchStep _ _ _ _ _ scCtx _ _ _ VUSum d = case d of {}
matchStep _ _ _ _ _ scCtx _ _ _ VLam d = case d of {}
matchStep sig _ g _ _ _ (ELamR tm vis mp a body) _ _ VLamR d = case retainedLambdaHeadIn sig g tm vis mp a body d of {}
matchStep _ _ _ _ _ scCtx _ _ _ VTLam d = case d of {}
matchStep _ _ _ _ _ scCtx _ _ _ VCoLam d = case d of {}
matchStep _ _ _ _ _ scCtx _ _ _ VCoLamR d = case d of {}
matchStep _ _ _ _ _ scCtx _ _ _ (VPack _) d = case d of {}
matchStep _ _ _ _ _ scCtx _ _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
matchStep _ _ _ _ _ scCtx (ECon d _ ts _ _ _ _) _ _ (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
matchStep sig rt g ws lr scCtx (ECastR v rco) m u (VCastR crv) (TyCastR dv d _) = case crv of
    CRVSolo -> case dv of TySolo{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) d RNHSolo RNHMatch Refl
    CRVUTuple -> case dv of TyUTuple{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) d RNHUTuple RNHMatch Refl
    CRVUSum -> case dv of TyUSum{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) d RNHUSum RNHMatch Refl
    CRVLit -> case dv of TyLit -> rOpenPrimNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) d NPMatchability
    CRVMatch -> case v of
        EMatch Matchable -> NextIn m SCaseMatchCastM
        EMatch Unmatchable -> NextIn u SCaseMatchCastU
    CRVMultOne -> case dv of TyMultOne -> rOpenMultNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) d NMuMatchability
    CRVMultMany -> case dv of TyMultMany -> rOpenMultNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) d NMuMatchability
    CRVMultMul -> case dv of TyMultMul{} -> rOpenMultNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) d NMuMatchability
    CRVSize0 -> case dv of TySize0 -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NMSize
    CRVSizeUp -> case dv of TySizeUp{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NMSize
    CRVSizeMax -> case dv of TySizeMax{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NMSize
    CRVSizeFin -> case dv of TySizeFin{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NMExtSize
    CRVSizeInfty -> case dv of TySizeInfty -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NMExtSize
    CRVDelay -> case dv of TyDelay{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NMDelayed
    CRVCoerceSize eq _ -> case dv of
        TyCoerceSize _ dsc -> case dsc of
            SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
            SSubRefl _ -> case eq of {}
            SSubTrans _ _ -> case eq of {}
            SSubCast{} -> case eq of {}
            SSubCov{} -> case eq of {}
            SSubContra{} -> case eq of {}
            SSubFun{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NMArr
            SSubDelay{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NMDelayed
    CRVCloseCo iccv _ -> case dv of
        TyCloseCo _ _ -> case iccv of
            ICCVDelay -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NMDelayed
            ICCVArr -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NMArr
    CRVSubMult eq _ -> case dv of
        TySubMult _ dsc -> case dsc of
            SMRefl -> case eq of {}
            SMTrans _ _ -> case eq of {}
            SMOne{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NMArr
            SMArr{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NMArr
            SMAll{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NMAll
            SMPi{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NMPi
    CRVLam LVLam -> case dv of TyLam{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NMArr
    CRVLam LVLamR -> case v of
        ELamR tm vis mp a body -> case retainedLambdaHeadIn sig g tm vis mp a body dv of
            OrdinaryArrow -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NMArr
            RetainedArrow -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NMPi
    CRVLam LVTLam -> case dv of TyTLam{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NMAll
    CRVLam LVCoLam -> case dv of TyCoLam{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NMCoArr
    CRVLam LVCoLamR -> case dv of TyCoLamR{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NMCoArrR
    CRVLam LVSizeOrdLam -> case dv of TySizeOrdLam{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NMSizeArr
    CRVLam LVSizeSubLam -> case dv of TySizeSubLam{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NMSizeArr
    CRVPack _ -> case dv of TyPack{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NMExists
    CRVNew _ _ _ _ -> case v of
        ECon tc _ ts _ _ _ _ -> case dv of
            TyCon l _ _ _ -> rOpenDataNotMatch sig rt g rco tc ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l d
    CRVCast _ _ _ -> case v of
        ECon tc _ ts _ _ _ _ -> case dv of
            TyCon l _ _ _ -> rOpenDataNotMatch sig rt g rco tc ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l d

-- | Extract the computed result literal for a unary primop step.
stepPrimOp1Val ::
    forall sig g r.
    foreach (w :: IntWidth) (op :: PrimOp1) (l :: PrimLit) (m :: Maybe PrimLit) ->
    evalPrimOp1Lit w op l :~: m ->
    m :~: Just r ->
    ProgressIn sig g (EPrimOp1 w op (ELit l))
stepPrimOp1Val _ _ _ Nothing _ eq = case eq of {}
stepPrimOp1Val _ _ _ (Just res) eq1 eq2 = case eq1 of
    Refl -> case eq2 of
        Refl -> NextIn (ELit res) (SPrimOp1Val Refl)

-- | Extract the computed result literal for a binary primop step.
stepPrimOp2Val ::
    forall sig g r.
    foreach (w :: IntWidth) (op :: PrimOp2) (l1 :: PrimLit) (l2 :: PrimLit) (m :: Maybe PrimLit) ->
    evalPrimOp2Lit w op l1 l2 :~: m ->
    m :~: Just r ->
    ProgressIn sig g (EPrimOp2 w op (ELit l1) (ELit l2))
stepPrimOp2Val _ _ _ _ Nothing _ eq = case eq of {}
stepPrimOp2Val _ _ _ _ (Just res) eq1 eq2 = case eq1 of
    Refl -> case eq2 of
        Refl -> NextIn (ELit res) (SPrimOp2Val Refl)

-- | A closed primitive value exposes its literal, including through a cast.
literalStep ::
    forall r p.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (e :: Expr) (keys :: List PrimLit) (arms :: List Expr) (def :: Expr) ->
    Value sig g e -> HasType sig g e (TPrim p) -> ProgressIn sig g (ECaseLit e r keys arms def)
literalStep sig rt g ws lr scCtx e keys arms def v de = case primitiveObservation sig rt g ws lr scCtx e v de of
    Observed (Is l) -> NextIn (substE Zero (termRepl (ELit l)) (branchAt (findLit l keys) arms def)) SLitCase
    Reduces _ (FieldReduces st) -> valueNoStep v st
    Reduces (Is (ELit l)) (FieldDropsCast drco) -> NextIn (substE Zero (termRepl (ELit l)) (branchAt (findLit l keys) arms def)) (SLitCaseCast drco)

-- | Closed primitive values have a literal observation.
primitiveObservation ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (e :: Expr) -> Value sig g e -> HasType sig g e (TPrim p) -> Observation ELit (PrimFieldReduction sig g) e
primitiveObservation _ _ _ _ _ scCtx _ VSolo d = case d of {}
primitiveObservation _ _ _ _ _ scCtx _ VUTuple d = case d of {}
primitiveObservation _ _ _ _ _ scCtx _ VUSum d = case d of {}
primitiveObservation _ _ _ _ _ scCtx (ELit l) VLit TyLit = Observed (Is l)
primitiveObservation _ _ _ _ _ scCtx _ VMatch d = case d of {}
primitiveObservation _ _ _ _ _ scCtx _ VMultOne d = case d of {}
primitiveObservation _ _ _ _ _ scCtx _ VMultMany d = case d of {}
primitiveObservation _ _ _ _ _ scCtx _ VMultMul d = case d of {}
primitiveObservation _ _ _ _ _ scCtx _ VSize0 d = case d of {}
primitiveObservation _ _ _ _ _ scCtx _ VSizeUp d = case d of {}
primitiveObservation _ _ _ _ _ scCtx _ VSizeMax d = case d of {}
primitiveObservation _ _ _ _ _ scCtx _ VSizeFin d = case d of {}
primitiveObservation _ _ _ _ _ scCtx _ VSizeInfty d = case d of {}
primitiveObservation _ _ _ _ _ scCtx _ VSizeOrdLam d = case d of {}
primitiveObservation _ _ _ _ _ scCtx _ VSizeSubLam d = case d of {}
primitiveObservation _ _ _ _ _ scCtx _ VDelay d = case d of {}
primitiveObservation _ _ _ _ _ scCtx _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
primitiveObservation _ _ _ _ _ _ _ (VCloseCo iccv _) d@TyCloseCo{} = case closeCoValHasTy iccv d of {}
primitiveObservation _ _ _ _ _ scCtx _ VLam d = case d of {}
primitiveObservation sig _ g _ _ _ (ELamR tm vis mp a body) VLamR d = case retainedLambdaHeadIn sig g tm vis mp a body d of {}
primitiveObservation _ _ _ _ _ scCtx _ VTLam d = case d of {}
primitiveObservation _ _ _ _ _ scCtx _ VCoLam d = case d of {}
primitiveObservation _ _ _ _ _ scCtx _ VCoLamR d = case d of {}
primitiveObservation _ _ _ _ _ scCtx _ (VPack _) d = case d of {}
primitiveObservation _ _ _ _ _ scCtx _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
primitiveObservation _ _ _ _ _ scCtx (ECon d _ ts _ _ _ _) (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
primitiveObservation sig rt g ws lr scCtx (ECastR v rco) (VCastR crv) (TyCastR dv d _) = case crv of
    CRVMatch -> case dv of TyMatch -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPMatchability
    CRVMultOne -> case dv of TyMultOne -> rOpenMultNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) d NMuPrim
    CRVMultMany -> case dv of TyMultMany -> rOpenMultNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) d NMuPrim
    CRVMultMul -> case dv of TyMultMul{} -> rOpenMultNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) d NMuPrim
    CRVSize0 -> case dv of TySize0 -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPSize
    CRVSizeUp -> case dv of TySizeUp{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPSize
    CRVSizeMax -> case dv of TySizeMax{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPSize
    CRVSizeFin -> case dv of TySizeFin{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPExtSize
    CRVSizeInfty -> case dv of TySizeInfty -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPExtSize
    CRVDelay -> case dv of TyDelay{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPDelayed
    CRVCoerceSize eq _ -> case dv of
        TyCoerceSize _ dsc -> case dsc of
            SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
            SSubRefl _ -> case eq of {}
            SSubTrans _ _ -> case eq of {}
            SSubCast{} -> case eq of {}
            SSubCov{} -> case eq of {}
            SSubContra{} -> case eq of {}
            SSubFun{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPArr
            SSubDelay{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPDelayed
    CRVCloseCo iccv _ -> case dv of
        TyCloseCo _ _ -> case iccv of
            ICCVDelay -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPDelayed
            ICCVArr -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPArr
    CRVSubMult eq _ -> case dv of
        TySubMult _ dsc -> case dsc of
            SMRefl -> case eq of {}
            SMTrans _ _ -> case eq of {}
            SMOne{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPArr
            SMArr{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPArr
            SMAll{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPAll
            SMPi{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPPi
    CRVSolo -> case dv of TySolo{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) d RNHSolo RNHPrim Refl
    CRVUTuple -> case dv of TyUTuple{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) d RNHUTuple RNHPrim Refl
    CRVUSum -> case dv of TyUSum{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) d RNHUSum RNHPrim Refl
    CRVLit -> case v of
        ELit l -> case dv of
            TyLit -> case rOpenPrimEq sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) d of
                Refl -> Reduces (Is (ELit l)) (FieldDropsCast d)
    CRVLam LVLam -> case dv of TyLam{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPArr
    CRVLam LVLamR -> case v of
        ELamR tm vis mp a body -> case retainedLambdaHeadIn sig g tm vis mp a body dv of
            OrdinaryArrow -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPArr
            RetainedArrow -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPPi
    CRVLam LVTLam -> case dv of TyTLam{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPAll
    CRVLam LVCoLam -> case dv of TyCoLam{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPCoArr
    CRVLam LVCoLamR -> case dv of TyCoLamR{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPCoArrR
    CRVLam LVSizeOrdLam -> case dv of TySizeOrdLam{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPSizeArr
    CRVLam LVSizeSubLam -> case dv of TySizeSubLam{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPSizeArr
    CRVPack _ -> case dv of TyPack{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym d) NPExists
    CRVNew _ _ _ _ -> case v of
        ECon tc _ ts _ _ _ _ -> case dv of
            TyCon l _ _ _ -> rOpenDataNotPrim sig rt g rco tc ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l d
    CRVCast _ _ _ -> case v of
        ECon tc _ ts _ _ _ _ -> case dv of
            TyCon l _ _ _ -> rOpenDataNotPrim sig rt g rco tc ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l d

-- | The step after observing a singleton producer.
data SoloSelection (sig :: Sig) (g :: List Entry) (producer :: Expr) (arm :: Expr) where
    SoloSelection :: foreach (e' :: Expr) -> Step sig g (ECaseSolo producer arm) e' -> SoloSelection sig g producer arm

-- | Select the one lifted field after the singleton producer reaches a value.
selectSoloValue ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig (relCtx g) ->
    NoCoer g ->
    foreach (producer :: Expr) (arm :: Expr) ->
    Value sig g producer ->
    HasType sig g producer (TSolo a) ->
    SoloSelection sig g producer arm
selectSoloValue _ _ _ _ _ _ _ (ESolo field) arm VSolo TySolo{} = SoloSelection (EApp arm field) SCaseSolo
selectSoloValue _ _ _ _ _ _ _ _ _ VUTuple d = case d of {}
selectSoloValue _ _ _ _ _ _ _ _ _ VUSum d = case d of {}
selectSoloValue _ _ _ _ _ _ _ _ _ VLit d = case d of {}
selectSoloValue _ _ _ _ _ _ _ _ _ VMatch d = case d of {}
selectSoloValue _ _ _ _ _ _ _ _ _ VMultOne d = case d of {}
selectSoloValue _ _ _ _ _ _ _ _ _ VMultMany d = case d of {}
selectSoloValue _ _ _ _ _ _ _ _ _ VMultMul d = case d of {}
selectSoloValue _ _ _ _ _ _ _ _ _ VSize0 d = case d of {}
selectSoloValue _ _ _ _ _ _ _ _ _ VSizeUp d = case d of {}
selectSoloValue _ _ _ _ _ _ _ _ _ VSizeMax d = case d of {}
selectSoloValue _ _ _ _ _ _ _ _ _ VSizeFin d = case d of {}
selectSoloValue _ _ _ _ _ _ _ _ _ VSizeInfty d = case d of {}
selectSoloValue _ _ _ _ _ _ _ _ _ VSizeOrdLam d = case d of {}
selectSoloValue _ _ _ _ _ _ _ _ _ VSizeSubLam d = case d of {}
selectSoloValue _ _ _ _ _ _ _ _ _ VDelay d = case d of {}
selectSoloValue _ _ g _ _ _ nc _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
selectSoloValue _ _ _ _ _ _ _ _ _ (VCloseCo iccv _) d@TyCloseCo{} = case closeCoValHasTy iccv d of {}
selectSoloValue _ _ _ _ _ _ _ _ _ VLam d = case d of {}
selectSoloValue sig _ g _ _ _ _ (ELamR tm vis mp a body) _ VLamR d = case retainedLambdaHeadIn sig g tm vis mp a body d of {}
selectSoloValue _ _ _ _ _ _ _ _ _ VTLam d = case d of {}
selectSoloValue _ _ _ _ _ _ _ _ _ VCoLam d = case d of {}
selectSoloValue _ _ _ _ _ _ _ _ _ VCoLamR d = case d of {}
selectSoloValue _ _ _ _ _ _ _ _ _ (VPack _) d = case d of {}
selectSoloValue _ _ _ _ _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
selectSoloValue _ _ _ _ _ _ _ (ECon d _ ts _ _ _ _) _ (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
selectSoloValue sig rt g ws lr wg nc (ECastR v rco) arm (VCastR crv) (TyCastR dv d _) = case crv of
    CRVMatch -> case dv of TyMatch -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHMatch RNHSolo Refl
    CRVMultOne -> case dv of TyMultOne -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHMult RNHSolo Refl
    CRVMultMany -> case dv of TyMultMany -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHMult RNHSolo Refl
    CRVMultMul -> case dv of TyMultMul{} -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHMult RNHSolo Refl
    CRVSize0 -> case dv of TySize0 -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHSize RNHSolo Refl
    CRVSizeUp -> case dv of TySizeUp{} -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHSize RNHSolo Refl
    CRVSizeMax -> case dv of TySizeMax{} -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHSize RNHSolo Refl
    CRVSizeFin -> case dv of TySizeFin{} -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHExtSize RNHSolo Refl
    CRVSizeInfty -> case dv of TySizeInfty -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHExtSize RNHSolo Refl
    CRVDelay -> case dv of TyDelay{} -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHDelayed RNHSolo Refl
    CRVCoerceSize eq _ -> case dv of
        TyCoerceSize _ dsc -> case dsc of
            SSubVarEv l -> noSizeSubLookup g nc l
            SSubRefl _ -> case eq of {}
            SSubTrans _ _ -> case eq of {}
            SSubCast{} -> case eq of {}
            SSubCov{} -> case eq of {}
            SSubContra{} -> case eq of {}
            SSubFun{} -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHArr RNHSolo Refl
            SSubDelay{} -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHDelayed RNHSolo Refl
    CRVCloseCo iccv _ -> case dv of
        TyCloseCo _ _ -> case iccv of
            ICCVDelay -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHDelayed RNHSolo Refl
            ICCVArr -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHArr RNHSolo Refl
    CRVSubMult eq _ -> case dv of
        TySubMult _ dsc -> case dsc of
            SMRefl -> case eq of {}
            SMTrans _ _ -> case eq of {}
            SMOne{} -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHArr RNHSolo Refl
            SMArr{} -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHArr RNHSolo Refl
            SMAll{} -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHAll RNHSolo Refl
            SMPi{} -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHPi RNHSolo Refl
    CRVSolo -> case v of
        ESolo field -> case dv of
            TySolo{} -> SoloSelection (EApp arm (ECastR field (RCoSoloField rco))) (SCaseSoloCast d)
    CRVUTuple -> case dv of TyUTuple{} -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHUTuple RNHSolo Refl
    CRVUSum -> case dv of TyUSum{} -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHUSum RNHSolo Refl
    CRVLit -> case dv of TyLit -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHPrim RNHSolo Refl
    CRVLam LVLam -> case dv of TyLam{} -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHArr RNHSolo Refl
    CRVLam LVLamR -> case v of
        ELamR tm vis mp a body -> case retainedLambdaHeadIn sig g tm vis mp a body dv of
            OrdinaryArrow -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHArr RNHSolo Refl
            RetainedArrow -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHPi RNHSolo Refl
    CRVLam LVTLam -> case dv of TyTLam{} -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHAll RNHSolo Refl
    CRVLam LVCoLam -> case dv of TyCoLam{} -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHCoArr RNHSolo Refl
    CRVLam LVCoLamR -> case dv of TyCoLamR{} -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHCoArrR RNHSolo Refl
    CRVLam LVSizeOrdLam -> case dv of TySizeOrdLam{} -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHSizeArr RNHSolo Refl
    CRVLam LVSizeSubLam -> case dv of TySizeSubLam{} -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHSizeArr RNHSolo Refl
    CRVPack _ -> case dv of TyPack{} -> rOpenRigidDisjoint sig rt (relCtx g) rco ws lr wg (relNoCoer g nc) (relWkRCo g d) RNHExists RNHSolo Refl
    CRVNew _ _ _ _ -> case v of
        ECon tc _ ts _ _ _ _ -> case dv of
            TyCon l _ _ _ -> rOpenDataNotRigid sig rt (relCtx g) rco tc ts ws lr wg (relNoCoer g nc) l (relWkRCo g d) RNHSolo
    CRVCast _ _ _ -> case v of
        ECon tc _ ts _ _ _ _ -> case dv of
            TyCon l _ _ _ -> rOpenDataNotRigid sig rt (relCtx g) rco tc ts ws lr wg (relNoCoer g nc) l (relWkRCo g d) RNHSolo

-- | Evaluate the first strict primitive field before the constructor is observed.
strictFieldProgress ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (rt :: RoleTable) ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) ->
    SizeOnlyCtx g ->
    foreach (slots :: List Slot) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es env ->
    FieldProgress ELit (PrimFieldReduction sig g) (slotOrder slots) es
strictFieldProgress _ _ _ _ _ _ [] [] SlotsNil = AllReady ReadyEnd
strictFieldProgress sig ws rt lr g scCtx (SEx k : slots) es (SlotsEx _ rest) = case k of
    KTy KClassSort h -> case isLiftedTypeHead h of
        True -> skipErased EraseTy (strictFieldProgress sig ws rt lr g scCtx slots es rest)
        False -> skipErased EraseTyArr (strictFieldProgress sig ws rt lr g scCtx slots es rest)
    KTy (KClassVal _) _ -> skipErased EraseTyK (strictFieldProgress sig ws rt lr g scCtx slots es rest)
    KFun _ _ _ -> skipErased EraseTyArr (strictFieldProgress sig ws rt lr g scCtx slots es rest)
    KCoFun _ _ _ -> skipErased EraseTyArr (strictFieldProgress sig ws rt lr g scCtx slots es rest)
strictFieldProgress sig ws rt lr g scCtx (SEq _ _ _ : slots) es (SlotsEq _ rest) = skipErased EraseCo (strictFieldProgress sig ws rt lr g scCtx slots es rest)
strictFieldProgress sig ws rt lr g scCtx (SEqR _ : slots) es (SlotsEqR _ rest) = skipErased EraseCo (strictFieldProgress sig ws rt lr g scCtx slots es rest)
strictFieldProgress sig ws rt lr g scCtx (SSizeOrd _ _ _ _ : slots) es (SlotsSizeOrd _ rest) = skipErased EraseCo (strictFieldProgress sig ws rt lr g scCtx slots es rest)
strictFieldProgress sig ws rt lr g scCtx (SField _ _ : slots) (e : es) (SlotsField _ _ rest) = skipLazy e LazyTm (strictFieldProgress sig ws rt lr g scCtx slots es rest)
strictFieldProgress sig ws rt lr g scCtx (SPrimField _ : slots) (e : es) (SlotsPrim de rest) =
    case progressIn sig ws rt lr g scCtx e de of
        NextIn v st -> NextField (Is (v : es)) (FieldHere (FieldReduces st))
        DoneIn value -> case primitiveObservation sig rt g ws lr scCtx e value de of
            Observed (Is l) -> skipLiteral l e Refl (strictFieldProgress sig ws rt lr g scCtx slots es rest)
            Reduces (Is v) st -> NextField (Is (v : es)) (FieldHere st)

-- | 'NoConSpine' cannot equal 'IsConSpine'.
absurdConSpine :: NoConSpine :~: IsConSpine d ts -> a
absurdConSpine eq = case eq of {}

-- | The function types eliminated by a term application.
type FunctionHead :: Ty -> Type
data FunctionHead t where
    OrdinaryArrow :: FunctionHead (TArr tm mf mp h1 h2 a b)
    RetainedArrow :: FunctionHead (TPi tm vis mp a b)

-- | Recover the normalized function head of a closed retained lambda.
retainedLambdaHead ::
    foreach (sig :: Sig) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (body :: Expr) ->
    HasType sig [] (ELamR tm vis mp a body) t ->
    FunctionHead t
retainedLambdaHead sig = retainedLambdaHeadIn sig []

-- | Recover the normalized function head in an arbitrary context.
retainedLambdaHeadIn ::
    foreach (sig :: Sig) (g :: List Entry) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (body :: Expr) ->
    HasType sig g (ELamR tm vis mp a body) t ->
    FunctionHead t
retainedLambdaHeadIn sig g tm vis mp a body (TyLamR _ _ _ db) = case typeOfD sig (ERet a : g) body db of
    Is b -> case retFunction tm vis mp a b of
        OrdinaryFun -> OrdinaryArrow
        RetainedFun -> RetainedArrow

-- | Apply a function value. The runtime lambda determines its beta rule.
appStep ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (f :: Expr) (e :: Expr) ->
    FunctionHead t ->
    Value sig g f ->
    HasType sig g f t ->
    ProgressIn sig g (EApp f e)
appStep _ _ _ _ _ scCtx (ELam _ _ _ body) e _ VLam _ = NextIn (substE Zero (termRepl e) body) SBeta
appStep _ _ _ _ _ scCtx (ELamR _ _ _ _ body) e _ VLamR _ = NextIn (substE Zero (termRepl e) body) SBetaR
appStep _ _ _ _ _ scCtx _ _ target VTLam TyTLam{} = case target of {}
appStep _ _ _ _ _ scCtx _ _ target VCoLam TyCoLam{} = case target of {}
appStep _ _ _ _ _ scCtx _ _ target VCoLamR TyCoLamR{} = case target of {}
appStep _ _ _ _ _ scCtx _ _ target (VPack _) TyPack{} = case target of {}
appStep _ _ _ _ _ scCtx _ _ target VMatch TyMatch = case target of {}
appStep _ _ _ _ _ scCtx _ _ target VMultOne TyMultOne = case target of {}
appStep _ _ _ _ _ scCtx _ _ target VMultMany TyMultMany = case target of {}
appStep _ _ _ _ _ scCtx _ _ target VMultMul TyMultMul{} = case target of {}
appStep _ _ _ _ _ scCtx _ _ target VSize0 TySize0 = case target of {}
appStep _ _ _ _ _ scCtx _ _ target VSizeUp TySizeUp{} = case target of {}
appStep _ _ _ _ _ scCtx _ _ target VSizeMax TySizeMax{} = case target of {}
appStep _ _ _ _ _ scCtx _ _ target VSizeFin TySizeFin{} = case target of {}
appStep _ _ _ _ _ scCtx _ _ target VSizeInfty TySizeInfty = case target of {}
appStep _ _ _ _ _ scCtx _ _ target VSizeOrdLam TySizeOrdLam{} = case target of {}
appStep _ _ _ _ _ scCtx _ _ target VSizeSubLam TySizeSubLam{} = case target of {}
appStep _ _ _ _ _ scCtx _ _ target VDelay TyDelay{} = case target of {}
appStep _ _ _ _ _ scCtx (ECoerceSize v sc) e target (VCoerceSize eq vv) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
    SSubFun{} -> case sc of SubFun _ _ _ s1 s2 -> NextIn (ECoerceSize (EApp v (ECoerceSize e s1)) s2) (SCoerceSizeAppFun vv)
    SSubDelay{} -> case target of {}
appStep _ _ _ _ _ _ (ECloseCo tgt v) e target (VCloseCo iccv vv) (TyCloseCo _ _) = case iccv of
    ICCVDelay -> case target of {}
    ICCVArr -> case tgt of
        CCTArr _ _ _ _ tgt' -> NextIn (ECloseCo tgt' (EApp v (shiftE Zero e))) (SAppCloseCo vv)
appStep _ _ _ _ _ scCtx _ _ target VLit TyLit = case target of {}
appStep _ _ _ _ _ scCtx _ _ target VSolo TySolo{} = case target of {}
appStep _ _ _ _ _ scCtx _ _ target VUTuple TyUTuple{} = case target of {}
appStep _ _ _ _ _ scCtx _ _ target VUSum TyUSum{} = case target of {}
appStep _ _ _ _ _ scCtx (ESubMult v sc) e target (VSubMult eq vv) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> NextIn (EApp v e) (SSubMultAppOne vv)
    SMArr{} -> case sc of SMCoArr _ _ _ _ _ sc1 sc2 -> NextIn (ESubMult (EApp v (ESubMult e sc1)) sc2) (SSubMultAppArr vv)
    SMPi{} -> case sc of SMCoPi _ _ _ _ sc2 -> NextIn (ESubMult (EApp v e) (substSubMultCo Zero (termRepl e) sc2)) (SSubMultAppPi vv)
    SMAll{} -> case target of {}
appStep _ _ _ _ _ scCtx (ECon d _ ts _ _ _ _) _ target (VCon _) TyCon{} = case target of
    OrdinaryArrow -> absurdConSpine (tConSpineConApp d ts)
    RetainedArrow -> absurdConSpine (tConSpineConApp d ts)
appStep sig rt g ws lr scCtx (ECastR v rco) e target (VCastR crv) (TyCastR dv drco _) =
    appCastRStep sig rt g ws lr scCtx v rco e target crv dv drco

{- | Push an application through a cast of a lambda. A cast of a different
value cannot have a function target in a closed, well-formed signature.
-}
appCastRStep ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (v :: Expr) (rco :: RCo) (e :: Expr) ->
    FunctionHead t2 ->
    CastRValue sig g v rco ->
    HasType sig g v t1 ->
    RCoHas sig g rco t1 t2 ->
    ProgressIn sig g (EApp (ECastR v rco) e)
appCastRStep _ _ _ _ _ scCtx v rco e _ (CRVLam LVLam) _ _ =
    NextIn (ECastR (EApp v (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) SPushRApp
appCastRStep _ _ _ _ _ scCtx v rco e _ (CRVLam LVLamR) _ _ =
    NextIn (ECastR (EApp v (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) SPushRAppR
appCastRStep sig rt g ws lr scCtx v rco e target (CRVSubMult eq vv) (TySubMult _ dsc) drco = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> NextIn (ECastR (EApp v (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) (SPushRAppSM FSMOne vv)
    SMArr{} -> NextIn (ECastR (EApp v (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) (SPushRAppSM FSMArr vv)
    SMPi{} -> NextIn (ECastR (EApp v (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) (SPushRAppSM FSMPi vv)
    SMAll{} -> case rcoEnds sig g rco drco of
        Is2 (TAll _ _ k b1) t2 -> case target of
            OrdinaryArrow -> case t2 of TArr _ _ _ _ _ a b -> rOpenArrNotAll sig rt g (RCoSym rco) a b k b1 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym drco)
            RetainedArrow -> case t2 of TPi _ _ _ a b -> rOpenAllNotPi sig rt g rco k b1 a b ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
appCastRStep sig rt g ws lr scCtx _ rco _ target (CRVLam LVTLam) TyTLam{} drco = case rcoEnds sig g rco drco of
    Is2 (TAll _ _ k b1) t2 -> case target of
        OrdinaryArrow -> case t2 of TArr _ _ _ _ _ a b -> rOpenArrNotAll sig rt g (RCoSym rco) a b k b1 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym drco)
        RetainedArrow -> case t2 of TPi _ _ _ a b -> rOpenAllNotPi sig rt g rco k b1 a b ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
appCastRStep sig rt g ws lr scCtx _ rco _ target (CRVLam LVCoLam) TyCoLam{} drco = case rcoEnds sig g rco drco of
    Is2 (TCoArr _ _ x y b1) t2 -> case target of
        OrdinaryArrow -> case t2 of TArr _ _ _ _ _ a b -> rOpenArrNotCoArr sig rt g (RCoSym rco) a b x y b1 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym drco)
        RetainedArrow -> case t2 of TPi _ _ _ a b -> rOpenPiNotCoArr sig rt g (RCoSym rco) a b x y b1 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym drco)
appCastRStep sig rt g ws lr scCtx _ rco _ target (CRVLam LVCoLamR) TyCoLamR{} drco = case rcoEnds sig g rco drco of
    Is2 (TCoArrR x y b1) t2 -> case target of
        OrdinaryArrow -> case t2 of TArr _ _ _ _ _ a b -> rOpenArrNotCoArrR sig rt g (RCoSym rco) a b x y b1 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym drco)
        RetainedArrow -> case t2 of TPi _ _ _ a b -> rOpenPiNotCoArrR sig rt g (RCoSym rco) a b x y b1 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym drco)
appCastRStep sig rt g ws lr scCtx _ rco _ target (CRVLam LVSizeOrdLam) TySizeOrdLam{} drco = case target of
    OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSizeArr RNHArr Refl
    RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSizeArr RNHPi Refl
appCastRStep sig rt g ws lr scCtx _ rco _ target (CRVLam LVSizeSubLam) TySizeSubLam{} drco = case target of
    OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSizeArr RNHArr Refl
    RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSizeArr RNHPi Refl
appCastRStep sig rt g ws lr scCtx _ rco _ target CRVSize0 TySize0 drco = case target of
    OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHArr Refl
    RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHPi Refl
appCastRStep sig rt g ws lr scCtx _ rco _ target CRVSizeUp TySizeUp{} drco = case target of
    OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHArr Refl
    RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHPi Refl
appCastRStep sig rt g ws lr scCtx _ rco _ target CRVSizeMax TySizeMax{} drco = case target of
    OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHArr Refl
    RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHPi Refl
appCastRStep sig rt g ws lr scCtx _ rco _ target CRVSizeFin TySizeFin{} drco = case target of
    OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExtSize RNHArr Refl
    RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExtSize RNHPi Refl
appCastRStep sig rt g ws lr scCtx _ rco _ target CRVSizeInfty TySizeInfty drco = case target of
    OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExtSize RNHArr Refl
    RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExtSize RNHPi Refl
appCastRStep sig rt g ws lr scCtx _ rco _ target CRVDelay TyDelay{} drco = case target of
    OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHArr Refl
    RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHPi Refl
appCastRStep sig rt g ws lr scCtx v rco e target (CRVCoerceSize eq vv) (TyCoerceSize _ dsc) drco = case dsc of
    SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
    SSubFun{} -> NextIn (ECastR (EApp v (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) (SPushRAppCS vv)
    SSubDelay{} -> case target of
        OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHArr Refl
        RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHPi Refl
appCastRStep sig rt g ws lr scCtx v rco e target (CRVCloseCo iccv vv) (TyCloseCo _ _) drco = case iccv of
    ICCVDelay -> case target of
        OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHArr Refl
        RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHPi Refl
    ICCVArr -> NextIn (ECastR (EApp v (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) (SPushRAppCloseCo vv)
appCastRStep sig rt g ws lr scCtx _ rco _ target CRVMatch TyMatch drco = case target of
    OrdinaryArrow -> rOpenMatchNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NMArr
    RetainedArrow -> rOpenMatchNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NMPi
appCastRStep sig rt g ws lr scCtx _ rco _ target CRVMultOne TyMultOne drco = case target of
    OrdinaryArrow -> rOpenMultNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NMuArr
    RetainedArrow -> rOpenMultNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NMuPi
appCastRStep sig rt g ws lr scCtx _ rco _ target CRVMultMany TyMultMany drco = case target of
    OrdinaryArrow -> rOpenMultNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NMuArr
    RetainedArrow -> rOpenMultNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NMuPi
appCastRStep sig rt g ws lr scCtx _ rco _ target CRVMultMul TyMultMul{} drco = case target of
    OrdinaryArrow -> rOpenMultNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NMuArr
    RetainedArrow -> rOpenMultNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NMuPi
appCastRStep sig rt g ws lr scCtx _ rco _ target CRVSolo TySolo{} drco = case target of
    OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSolo RNHArr Refl
    RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSolo RNHPi Refl
appCastRStep sig rt g ws lr scCtx _ rco _ target CRVUTuple TyUTuple{} drco = case target of
    OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHUTuple RNHArr Refl
    RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHUTuple RNHPi Refl
appCastRStep sig rt g ws lr scCtx _ rco _ target CRVUSum TyUSum{} drco = case target of
    OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHUSum RNHArr Refl
    RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHUSum RNHPi Refl
appCastRStep sig rt g ws lr scCtx _ rco _ target CRVLit TyLit drco = case target of
    OrdinaryArrow -> rOpenPrimNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NPArr
    RetainedArrow -> rOpenPrimNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NPPi
appCastRStep sig rt g ws lr scCtx _ rco _ target (CRVPack _) TyPack{} drco = case target of
    OrdinaryArrow -> rOpenExistsNotArr sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
    RetainedArrow -> rOpenExistsNotPi sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
appCastRStep sig rt g ws lr scCtx (ECon d _ ts _ _ _ _) rco _ target _ (TyCon l _ _ _) drco = case rcoEnds sig g rco drco of
    Is2 _ t2 -> case target of
        OrdinaryArrow -> case t2 of TArr _ _ _ _ _ a b -> rOpenDataNotArr sig rt g rco d ts a b ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco
        RetainedArrow -> case t2 of TPi _ _ _ a b -> rOpenDataNotPi sig rt g rco d ts a b ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco

-- | Canonical forms at a universal type.
tappStep ::
    forall tm mf k b.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (e :: Expr) (t :: Ty) ->
    Value sig g e ->
    HasType sig g e (TAll tm mf k b) ->
    ProgressIn sig g (ETApp e t)
tappStep _ _ _ _ _ scCtx e t VTLam _ = case e of
    ETLam _ _ body -> NextIn (substE Zero (typeRepl t) body) STBeta
tappStep _ _ _ _ _ scCtx _ _ VLam d = case d of {}
tappStep sig _ g _ _ _ (ELamR tm vis mp a body) _ VLamR d = case retainedLambdaHeadIn sig g tm vis mp a body d of {}
tappStep _ _ _ _ _ scCtx _ _ VCoLam d = case d of {}
tappStep _ _ _ _ _ scCtx _ _ VCoLamR d = case d of {}
tappStep _ _ _ _ _ scCtx e _ (VCon _) TyCon{} = case e of
    ECon d _ ts _ _ _ _ -> absurdConSpine (tConSpineConApp d ts)
tappStep _ _ _ _ _ scCtx _ _ (VPack _) d = case d of {}
tappStep _ _ _ _ _ scCtx _ _ VMatch d = case d of {}
tappStep _ _ _ _ _ scCtx _ _ VMultOne d = case d of {}
tappStep _ _ _ _ _ scCtx _ _ VMultMany d = case d of {}
tappStep _ _ _ _ _ scCtx _ _ VMultMul d = case d of {}
tappStep _ _ _ _ _ scCtx _ _ VSize0 d = case d of {}
tappStep _ _ _ _ _ scCtx _ _ VSizeUp d = case d of {}
tappStep _ _ _ _ _ scCtx _ _ VSizeMax d = case d of {}
tappStep _ _ _ _ _ scCtx _ _ VSizeFin d = case d of {}
tappStep _ _ _ _ _ scCtx _ _ VSizeInfty d = case d of {}
tappStep _ _ _ _ _ scCtx _ _ VSizeOrdLam d = case d of {}
tappStep _ _ _ _ _ scCtx _ _ VSizeSubLam d = case d of {}
tappStep _ _ _ _ _ scCtx _ _ VDelay d = case d of {}
tappStep _ _ _ _ _ scCtx _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
tappStep _ _ _ _ _ _ _ _ (VCloseCo iccv _) d@TyCloseCo{} = case closeCoValHasTy iccv d of {}
tappStep _ _ _ _ _ scCtx _ _ VLit d = case d of {}
tappStep _ _ _ _ _ scCtx _ _ VSolo d = case d of {}
tappStep _ _ _ _ _ scCtx _ _ VUTuple d = case d of {}
tappStep _ _ _ _ _ scCtx _ _ VUSum d = case d of {}
tappStep _ _ _ _ _ scCtx (ESubMult v sc) t (VSubMult eq vv) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMAll{} -> case sc of SMCoAll _ _ _ sc2 -> NextIn (ESubMult (ETApp v t) (substSubMultCo Zero (typeRepl t) sc2)) (SSubMultTApp vv)
tappStep sig rt g ws lr scCtx e t (VCastR crv) (TyCastR dv drco _) = case e of
    ECastR v rco -> tappCastRStep sig rt g ws lr scCtx v rco t crv dv drco

-- | Type application of a representational-cast value at a universal type.
tappCastRStep ::
    forall tm mf t1 k b.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (v :: Expr) (rco :: RCo) (t :: Ty) ->
    CastRValue sig g v rco ->
    HasType sig g v t1 ->
    RCoHas sig g rco t1 (TAll tm mf k b) ->
    ProgressIn sig g (ETApp (ECastR v rco) t)
tappCastRStep sig rt g ws lr scCtx v rco t (CRVLam LVTLam) (TyTLam _ _ _) drco = case v of
    ETLam _ (KTy KClassSort _) _ -> case rOpenAllSameKind sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco of
        SKTypeHead -> NextIn (ECastR (ETApp v (TCast t (KCoSym (KCoAllDom rco)))) (RCoInstArr rco t)) (SPushRTAppArr SHKType drco)
    ETLam _ (KTy (KClassVal _) _) _ -> case rOpenAllSameKind sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco of
        SKTy -> NextIn (ECastR (ETApp v (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom rco)))))) (RCoInstK rco t)) (SPushRTAppK drco)
    ETLam _ (KFun _ _ _) _ -> case rOpenAllSameKind sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco of
        SKFun -> NextIn (ECastR (ETApp v (TCast t (KCoSym (KCoAllDom rco)))) (RCoInstArr rco t)) (SPushRTAppArr SHKFun drco)
    ETLam _ (KCoFun _ _ _) _ -> case rOpenAllSameKind sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco of
        SKCoFun -> NextIn (ECastR (ETApp v (TCast t (KCoSym (KCoAllDom rco)))) (RCoInstArr rco t)) (SPushRTAppArr SHKCoFun drco)
tappCastRStep sig rt g ws lr scCtx v rco t (CRVSubMult eq vv) (TySubMult _ dsc) drco = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> case rcoEnds sig g rco drco of
        Is2 (TArr _ _ _ _ _ a1 b1) (TAll _ _ k2 b2) -> rOpenArrNotAll sig rt g rco a1 b1 k2 b2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
    SMArr{} -> case rcoEnds sig g rco drco of
        Is2 (TArr _ _ _ _ _ a1 b1) (TAll _ _ k2 b2) -> rOpenArrNotAll sig rt g rco a1 b1 k2 b2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
    SMPi{} -> case rcoEnds sig g rco drco of
        Is2 (TPi _ _ _ a1 b1) (TAll _ _ k2 b2) -> rOpenAllNotPi sig rt g (RCoSym rco) k2 b2 a1 b1 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym drco)
    SMAll _ _ _ _ _ -> case v of
        ESubMult _ (SMCoAll _ _ (KTy KClassSort _) _) -> case rOpenAllSameKind sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco of
            SKTypeHead -> NextIn (ECastR (ETApp v (TCast t (KCoSym (KCoAllDom rco)))) (RCoInstArr rco t)) (SPushRTAppArrSM vv SHKType drco)
        ESubMult _ (SMCoAll _ _ (KTy (KClassVal _) _) _) -> case rOpenAllSameKind sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco of
            SKTy -> NextIn (ECastR (ETApp v (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom rco)))))) (RCoInstK rco t)) (SPushRTAppKSM vv drco)
        ESubMult _ (SMCoAll _ _ (KFun _ _ _) _) -> case rOpenAllSameKind sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco of
            SKFun -> NextIn (ECastR (ETApp v (TCast t (KCoSym (KCoAllDom rco)))) (RCoInstArr rco t)) (SPushRTAppArrSM vv SHKFun drco)
        ESubMult _ (SMCoAll _ _ (KCoFun _ _ _) _) -> case rOpenAllSameKind sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco of
            SKCoFun -> NextIn (ECastR (ETApp v (TCast t (KCoSym (KCoAllDom rco)))) (RCoInstArr rco t)) (SPushRTAppArrSM vv SHKCoFun drco)
tappCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVLam) TyLam{} drco = case rcoEnds sig g rco drco of
    Is2 u1 u2 -> case arrParts (Is u1) of
        ArrParts _ _ a1 b1 -> case allParts (Is u2) of
            AllParts _ k2 b2 -> rOpenArrNotAll sig rt g rco a1 b1 k2 b2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
tappCastRStep sig rt g ws lr scCtx (ELamR tm vis mp a body) rco _ (CRVLam LVLamR) dt drco = case rcoEnds sig g rco drco of
    Is2 u1 (TAll _ _ k2 b2) -> case retainedLambdaHeadIn sig g tm vis mp a body dt of
        OrdinaryArrow -> case u1 of
            TArr _ _ _ _ _ a1 b1 -> rOpenArrNotAll sig rt g rco a1 b1 k2 b2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
        RetainedArrow -> case u1 of
            TPi _ _ _ a1 b1 -> rOpenAllNotPi sig rt g (RCoSym rco) k2 b2 a1 b1 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym drco)
tappCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVCoLam) TyCoLam{} drco = case rcoEnds sig g rco drco of
    Is2 u1 u2 -> case coArrParts (Is u1) of
        CoArrParts t1' t2' b1 -> case allParts (Is u2) of
            AllParts _ k2 b2 -> rOpenAllNotCoArr sig rt g (RCoSym rco) k2 b2 t1' t2' b1 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym drco)
tappCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVCoLamR) TyCoLamR{} drco = case rcoEnds sig g rco drco of
    Is2 u1 u2 -> case rcoArrParts (Is u1) of
        RCoArrParts t1' t2' b1 -> case allParts (Is u2) of
            AllParts _ k2 b2 -> rOpenAllNotCoArrR sig rt g (RCoSym rco) k2 b2 t1' t2' b1 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym drco)
tappCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVSizeOrdLam) TySizeOrdLam{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSizeArr RNHAll Refl
tappCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVSizeSubLam) TySizeSubLam{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSizeArr RNHAll Refl
tappCastRStep sig rt g ws lr scCtx _ rco _ CRVSize0 TySize0 drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHAll Refl
tappCastRStep sig rt g ws lr scCtx _ rco _ CRVSizeUp TySizeUp{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHAll Refl
tappCastRStep sig rt g ws lr scCtx _ rco _ CRVSizeMax TySizeMax{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHAll Refl
tappCastRStep sig rt g ws lr scCtx _ rco _ CRVSizeFin TySizeFin{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExtSize RNHAll Refl
tappCastRStep sig rt g ws lr scCtx _ rco _ CRVSizeInfty TySizeInfty drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExtSize RNHAll Refl
tappCastRStep sig rt g ws lr scCtx _ rco _ CRVDelay TyDelay{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHAll Refl
tappCastRStep sig rt g ws lr scCtx _ rco _ (CRVCoerceSize eq _) (TyCoerceSize _ dsc) drco = case dsc of
    SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
    SSubFun{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHAll Refl
    SSubDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHAll Refl
tappCastRStep sig rt g ws lr scCtx _ rco _ (CRVCloseCo iccv _) (TyCloseCo _ _) drco = case iccv of
    ICCVDelay -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHAll Refl
    ICCVArr -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHAll Refl
tappCastRStep sig rt g ws lr scCtx _ rco _ CRVMatch TyMatch drco = rOpenMatchNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NMAll
tappCastRStep sig rt g ws lr scCtx _ rco _ CRVMultOne TyMultOne drco = rOpenMultNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NMuAll
tappCastRStep sig rt g ws lr scCtx _ rco _ CRVMultMany TyMultMany drco = rOpenMultNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NMuAll
tappCastRStep sig rt g ws lr scCtx _ rco _ CRVMultMul TyMultMul{} drco = rOpenMultNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NMuAll
tappCastRStep sig rt g ws lr scCtx _ rco _ CRVSolo TySolo{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSolo RNHAll Refl
tappCastRStep sig rt g ws lr scCtx _ rco _ CRVUTuple TyUTuple{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHUTuple RNHAll Refl
tappCastRStep sig rt g ws lr scCtx _ rco _ CRVUSum TyUSum{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHUSum RNHAll Refl
tappCastRStep sig rt g ws lr scCtx _ rco _ CRVLit TyLit drco = rOpenPrimNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NPAll
tappCastRStep sig rt g ws lr scCtx _ rco _ (CRVPack _) TyPack{} drco =
    rOpenExistsNotAll sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
tappCastRStep sig rt g ws lr scCtx (ECon d0 _ ts0 _ _ _ _) rco _ (CRVNew _ _ _ _) (TyCon l _ _ _) drco =
    rOpenDataNotRigid sig rt g rco d0 ts0 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHAll
tappCastRStep sig rt g ws lr scCtx (ECon d0 _ ts0 _ _ _ _) rco _ (CRVCast _ _ _) (TyCon l _ _ _) drco =
    rOpenDataNotRigid sig rt g rco d0 ts0 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHAll

-- | Canonical forms at a coercion function type.
coappStep ::
    forall k1 k2 t1 t2 b.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (f :: Expr) (co :: Co) ->
    Value sig g f ->
    HasType sig g f (TCoArr k1 k2 t1 t2 b) ->
    ProgressIn sig g (ECoApp f co)
coappStep _ _ _ _ _ scCtx f co VCoLam _ = case f of
    ECoLam _ _ body -> NextIn (substE Zero (coerRepl co) body) SCoBeta
coappStep _ _ _ _ _ scCtx _ _ VLam d = case d of {}
coappStep sig _ g _ _ _ (ELamR tm vis mp a body) _ VLamR d = case retainedLambdaHeadIn sig g tm vis mp a body d of {}
coappStep _ _ _ _ _ scCtx _ _ VTLam d = case d of {}
coappStep _ _ _ _ _ scCtx f _ (VCon _) TyCon{} = case f of
    ECon d _ ts _ _ _ _ -> absurdConSpine (tConSpineConApp d ts)
coappStep _ _ _ _ _ scCtx _ _ (VPack _) d = case d of {}
coappStep _ _ _ _ _ scCtx _ _ VMatch d = case d of {}
coappStep _ _ _ _ _ scCtx _ _ VMultOne d = case d of {}
coappStep _ _ _ _ _ scCtx _ _ VMultMany d = case d of {}
coappStep _ _ _ _ _ scCtx _ _ VMultMul d = case d of {}
coappStep _ _ _ _ _ scCtx _ _ VSize0 d = case d of {}
coappStep _ _ _ _ _ scCtx _ _ VSizeUp d = case d of {}
coappStep _ _ _ _ _ scCtx _ _ VSizeMax d = case d of {}
coappStep _ _ _ _ _ scCtx _ _ VSizeFin d = case d of {}
coappStep _ _ _ _ _ scCtx _ _ VSizeInfty d = case d of {}
coappStep _ _ _ _ _ scCtx _ _ VSizeOrdLam d = case d of {}
coappStep _ _ _ _ _ scCtx _ _ VSizeSubLam d = case d of {}
coappStep _ _ _ _ _ scCtx _ _ VDelay d = case d of {}
coappStep _ _ _ _ _ scCtx _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
coappStep _ _ _ _ _ _ _ _ (VCloseCo iccv _) d@TyCloseCo{} = case closeCoValHasTy iccv d of {}
coappStep _ _ _ _ _ scCtx _ _ VLit d = case d of {}
coappStep _ _ _ _ _ scCtx _ _ VSolo d = case d of {}
coappStep _ _ _ _ _ scCtx _ _ VUTuple d = case d of {}
coappStep _ _ _ _ _ scCtx _ _ VUSum d = case d of {}
coappStep _ _ _ _ _ scCtx _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
coappStep sig rt g ws lr scCtx f co (VCastR crv) (TyCastR dv drco _) = case f of
    ECastR v rco -> coappCastRStep sig rt g ws lr scCtx v rco co crv dv drco
coappStep _ _ _ _ _ scCtx _ _ VCoLamR d = case d of {}

rcoappStep ::
    forall t1 t2 b.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (f :: Expr) (co :: RCo) ->
    Value sig g f ->
    HasType sig g f (TCoArrR t1 t2 b) ->
    ProgressIn sig g (ECoAppR f co)
rcoappStep _ _ _ _ _ scCtx f co VCoLamR _ = case f of
    ECoLamR _ _ body -> NextIn (substE Zero (repRepl co) body) SCoBetaR
rcoappStep _ _ _ _ _ scCtx _ _ VLam d = case d of {}
rcoappStep sig _ g _ _ _ (ELamR tm vis mp a body) _ VLamR d = case retainedLambdaHeadIn sig g tm vis mp a body d of {}
rcoappStep _ _ _ _ _ scCtx _ _ VTLam d = case d of {}
rcoappStep _ _ _ _ _ scCtx f _ (VCon _) TyCon{} = case f of
    ECon d _ ts _ _ _ _ -> absurdConSpine (tConSpineConApp d ts)
rcoappStep _ _ _ _ _ scCtx _ _ (VPack _) d = case d of {}
rcoappStep _ _ _ _ _ scCtx _ _ VMatch d = case d of {}
rcoappStep _ _ _ _ _ scCtx _ _ VMultOne d = case d of {}
rcoappStep _ _ _ _ _ scCtx _ _ VMultMany d = case d of {}
rcoappStep _ _ _ _ _ scCtx _ _ VMultMul d = case d of {}
rcoappStep _ _ _ _ _ scCtx _ _ VSize0 d = case d of {}
rcoappStep _ _ _ _ _ scCtx _ _ VSizeUp d = case d of {}
rcoappStep _ _ _ _ _ scCtx _ _ VSizeMax d = case d of {}
rcoappStep _ _ _ _ _ scCtx _ _ VSizeFin d = case d of {}
rcoappStep _ _ _ _ _ scCtx _ _ VSizeInfty d = case d of {}
rcoappStep _ _ _ _ _ scCtx _ _ VSizeOrdLam d = case d of {}
rcoappStep _ _ _ _ _ scCtx _ _ VSizeSubLam d = case d of {}
rcoappStep _ _ _ _ _ scCtx _ _ VDelay d = case d of {}
rcoappStep _ _ _ _ _ scCtx _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
rcoappStep _ _ _ _ _ _ _ _ (VCloseCo iccv _) d@TyCloseCo{} = case closeCoValHasTy iccv d of {}
rcoappStep _ _ _ _ _ scCtx _ _ VLit d = case d of {}
rcoappStep _ _ _ _ _ scCtx _ _ VSolo d = case d of {}
rcoappStep _ _ _ _ _ scCtx _ _ VUTuple d = case d of {}
rcoappStep _ _ _ _ _ scCtx _ _ VUSum d = case d of {}
rcoappStep _ _ _ _ _ scCtx _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
rcoappStep sig rt g ws lr scCtx f co (VCastR crv) (TyCastR dv drco _) = case f of
    ECastR v rco -> rcoappCastRStep sig rt g ws lr scCtx v rco co crv dv drco
rcoappStep _ _ _ _ _ scCtx _ _ VCoLam d = case d of {}

-- | Coercion application of a representational-cast value at a coercion function type.
coappCastRStep ::
    forall u1 k1 k2 t1 t2 b.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (v :: Expr) (rco :: RCo) (co :: Co) ->
    CastRValue sig g v rco ->
    HasType sig g v u1 ->
    RCoHas sig g rco u1 (TCoArr k1 k2 t1 t2 b) ->
    ProgressIn sig g (ECoApp (ECastR v rco) co)
coappCastRStep _ _ _ _ _ scCtx v rco co (CRVLam LVCoLam) _ _ =
    NextIn
        (ECastR (ECoApp v (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco))))) (RCoCoInst rco co))
        SPushRCoApp
coappCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVLam) TyLam{} drco = case rcoEnds sig g rco drco of
    Is2 u1 u2 -> case arrParts (Is u1) of
        ArrParts _ _ a1 b1 -> case coArrParts (Is u2) of
            CoArrParts v1 v2 b2 -> rOpenArrNotCoArr sig rt g rco a1 b1 v1 v2 b2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
coappCastRStep sig rt g ws lr scCtx (ELamR tm vis mp a body) rco _ (CRVLam LVLamR) dt drco = case rcoEnds sig g rco drco of
    Is2 u1 (TCoArr _ _ v1 v2 b2) -> case retainedLambdaHeadIn sig g tm vis mp a body dt of
        OrdinaryArrow -> case u1 of
            TArr _ _ _ _ _ a1 b1 -> rOpenArrNotCoArr sig rt g rco a1 b1 v1 v2 b2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
        RetainedArrow -> case u1 of
            TPi _ _ _ a1 b1 -> rOpenPiNotCoArr sig rt g rco a1 b1 v1 v2 b2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
coappCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVTLam) TyTLam{} drco = case rcoEnds sig g rco drco of
    Is2 u1 u2 -> case allParts (Is u1) of
        AllParts _ k1 b1 -> case coArrParts (Is u2) of
            CoArrParts v1 v2 b2 -> rOpenAllNotCoArr sig rt g rco k1 b1 v1 v2 b2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
coappCastRStep sig rt g ws lr scCtx _ rco _ (CRVSubMult eq _) (TySubMult _ dsc) drco = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> case rcoEnds sig g rco drco of
        Is2 (TArr _ _ _ _ _ a1 b1) (TCoArr _ _ v1 v2 b2) -> rOpenArrNotCoArr sig rt g rco a1 b1 v1 v2 b2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
    SMArr{} -> case rcoEnds sig g rco drco of
        Is2 (TArr _ _ _ _ _ a1 b1) (TCoArr _ _ v1 v2 b2) -> rOpenArrNotCoArr sig rt g rco a1 b1 v1 v2 b2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
    SMAll{} -> case rcoEnds sig g rco drco of
        Is2 (TAll _ _ k1 b1) (TCoArr _ _ v1 v2 b2) -> rOpenAllNotCoArr sig rt g rco k1 b1 v1 v2 b2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
    SMPi{} -> case rcoEnds sig g rco drco of
        Is2 (TPi _ _ _ a1 b1) (TCoArr _ _ v1 v2 b2) -> rOpenPiNotCoArr sig rt g rco a1 b1 v1 v2 b2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
coappCastRStep sig rt g ws lr scCtx _ rco _ CRVMatch TyMatch drco = rOpenMatchNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NMCoArr
coappCastRStep sig rt g ws lr scCtx _ rco _ CRVMultOne TyMultOne drco = rOpenMultNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NMuCoArr
coappCastRStep sig rt g ws lr scCtx _ rco _ CRVMultMany TyMultMany drco = rOpenMultNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NMuCoArr
coappCastRStep sig rt g ws lr scCtx _ rco _ CRVMultMul TyMultMul{} drco = rOpenMultNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NMuCoArr
coappCastRStep sig rt g ws lr scCtx _ rco _ CRVSolo TySolo{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSolo RNHCoArr Refl
coappCastRStep sig rt g ws lr scCtx _ rco _ CRVUTuple TyUTuple{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHUTuple RNHCoArr Refl
coappCastRStep sig rt g ws lr scCtx _ rco _ CRVUSum TyUSum{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHUSum RNHCoArr Refl
coappCastRStep sig rt g ws lr scCtx _ rco _ CRVLit TyLit drco = rOpenPrimNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NPCoArr
coappCastRStep sig rt g ws lr scCtx _ rco _ (CRVPack _) TyPack{} drco =
    rOpenExistsNotCoArr sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
coappCastRStep sig rt g ws lr scCtx (ECon d0 _ ts0 _ _ _ _) rco _ (CRVNew _ _ _ _) (TyCon l _ _ _) drco =
    rOpenDataNotRigid sig rt g rco d0 ts0 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHCoArr
coappCastRStep sig rt g ws lr scCtx (ECon d0 _ ts0 _ _ _ _) rco _ (CRVCast _ _ _) (TyCon l _ _ _) drco =
    rOpenDataNotRigid sig rt g rco d0 ts0 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHCoArr
coappCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVCoLamR) TyCoLamR{} drco = rOpenCoArrRoles sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym drco)
coappCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVSizeOrdLam) TySizeOrdLam{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSizeArr RNHCoArr Refl
coappCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVSizeSubLam) TySizeSubLam{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSizeArr RNHCoArr Refl
coappCastRStep sig rt g ws lr scCtx _ rco _ CRVSize0 TySize0 drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHCoArr Refl
coappCastRStep sig rt g ws lr scCtx _ rco _ CRVSizeUp TySizeUp{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHCoArr Refl
coappCastRStep sig rt g ws lr scCtx _ rco _ CRVSizeMax TySizeMax{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHCoArr Refl
coappCastRStep sig rt g ws lr scCtx _ rco _ CRVSizeFin TySizeFin{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExtSize RNHCoArr Refl
coappCastRStep sig rt g ws lr scCtx _ rco _ CRVSizeInfty TySizeInfty drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExtSize RNHCoArr Refl
coappCastRStep sig rt g ws lr scCtx _ rco _ CRVDelay TyDelay{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHCoArr Refl
coappCastRStep sig rt g ws lr scCtx _ rco _ (CRVCoerceSize eq _) (TyCoerceSize _ dsc) drco = case dsc of
    SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
    SSubFun{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHCoArr Refl
    SSubDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHCoArr Refl
coappCastRStep sig rt g ws lr scCtx _ rco _ (CRVCloseCo iccv _) (TyCloseCo _ _) drco = case iccv of
    ICCVDelay -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHCoArr Refl
    ICCVArr -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHCoArr Refl

rcoappCastRStep ::
    forall u1 t1 t2 b.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (v :: Expr) (rco :: RCo) (co :: RCo) ->
    CastRValue sig g v rco ->
    HasType sig g v u1 ->
    RCoHas sig g rco u1 (TCoArrR t1 t2 b) ->
    ProgressIn sig g (ECoAppR (ECastR v rco) co)
rcoappCastRStep _ _ _ _ _ scCtx v rco co (CRVLam LVCoLamR) _ _ =
    NextIn
        (ECastR (ECoAppR v (RCoTrans (RCoRCoArrL rco) (RCoTrans co (RCoSym (RCoRCoArrR rco))))) (RCoRCoInst rco co))
        SPushRCoAppR
rcoappCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVLam) TyLam{} drco = case rcoEnds sig g rco drco of
    Is2 u1 u2 -> case arrParts (Is u1) of
        ArrParts _ _ a1 b1 -> case rcoArrParts (Is u2) of
            RCoArrParts v1 v2 b2 -> rOpenArrNotCoArrR sig rt g rco a1 b1 v1 v2 b2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
rcoappCastRStep sig rt g ws lr scCtx (ELamR tm vis mp a body) rco _ (CRVLam LVLamR) dt drco = case rcoEnds sig g rco drco of
    Is2 u1 (TCoArrR v1 v2 b2) -> case retainedLambdaHeadIn sig g tm vis mp a body dt of
        OrdinaryArrow -> case u1 of
            TArr _ _ _ _ _ a1 b1 -> rOpenArrNotCoArrR sig rt g rco a1 b1 v1 v2 b2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
        RetainedArrow -> case u1 of
            TPi _ _ _ a1 b1 -> rOpenPiNotCoArrR sig rt g rco a1 b1 v1 v2 b2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
rcoappCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVTLam) TyTLam{} drco = case rcoEnds sig g rco drco of
    Is2 u1 u2 -> case allParts (Is u1) of
        AllParts _ k1 b1 -> case rcoArrParts (Is u2) of
            RCoArrParts v1 v2 b2 -> rOpenAllNotCoArrR sig rt g rco k1 b1 v1 v2 b2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
rcoappCastRStep sig rt g ws lr scCtx _ rco _ (CRVSubMult eq _) (TySubMult _ dsc) drco = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> case rcoEnds sig g rco drco of
        Is2 (TArr _ _ _ _ _ a1 b1) (TCoArrR v1 v2 b2) -> rOpenArrNotCoArrR sig rt g rco a1 b1 v1 v2 b2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
    SMArr{} -> case rcoEnds sig g rco drco of
        Is2 (TArr _ _ _ _ _ a1 b1) (TCoArrR v1 v2 b2) -> rOpenArrNotCoArrR sig rt g rco a1 b1 v1 v2 b2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
    SMAll{} -> case rcoEnds sig g rco drco of
        Is2 (TAll _ _ k1 b1) (TCoArrR v1 v2 b2) -> rOpenAllNotCoArrR sig rt g rco k1 b1 v1 v2 b2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
    SMPi{} -> case rcoEnds sig g rco drco of
        Is2 (TPi _ _ _ a1 b1) (TCoArrR v1 v2 b2) -> rOpenPiNotCoArrR sig rt g rco a1 b1 v1 v2 b2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
rcoappCastRStep sig rt g ws lr scCtx _ rco _ CRVMatch TyMatch drco = rOpenMatchNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NMCoArrR
rcoappCastRStep sig rt g ws lr scCtx _ rco _ CRVMultOne TyMultOne drco = rOpenMultNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NMuCoArrR
rcoappCastRStep sig rt g ws lr scCtx _ rco _ CRVMultMany TyMultMany drco = rOpenMultNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NMuCoArrR
rcoappCastRStep sig rt g ws lr scCtx _ rco _ CRVMultMul TyMultMul{} drco = rOpenMultNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NMuCoArrR
rcoappCastRStep sig rt g ws lr scCtx _ rco _ CRVSolo TySolo{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSolo RNHCoArrR Refl
rcoappCastRStep sig rt g ws lr scCtx _ rco _ CRVUTuple TyUTuple{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHUTuple RNHCoArrR Refl
rcoappCastRStep sig rt g ws lr scCtx _ rco _ CRVUSum TyUSum{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHUSum RNHCoArrR Refl
rcoappCastRStep sig rt g ws lr scCtx _ rco _ CRVLit TyLit drco = rOpenPrimNotHead sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco NPCoArrR
rcoappCastRStep sig rt g ws lr scCtx _ rco _ (CRVPack _) TyPack{} drco =
    rOpenExistsNotCoArrR sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
rcoappCastRStep sig rt g ws lr scCtx (ECon d0 _ ts0 _ _ _ _) rco _ (CRVNew _ _ _ _) (TyCon l _ _ _) drco =
    rOpenDataNotRigid sig rt g rco d0 ts0 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHCoArrR
rcoappCastRStep sig rt g ws lr scCtx (ECon d0 _ ts0 _ _ _ _) rco _ (CRVCast _ _ _) (TyCon l _ _ _) drco =
    rOpenDataNotRigid sig rt g rco d0 ts0 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHCoArrR
rcoappCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVCoLam) TyCoLam{} drco = rOpenCoArrRoles sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
rcoappCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVSizeOrdLam) TySizeOrdLam{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSizeArr RNHCoArrR Refl
rcoappCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVSizeSubLam) TySizeSubLam{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSizeArr RNHCoArrR Refl
rcoappCastRStep sig rt g ws lr scCtx _ rco _ CRVSize0 TySize0 drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHCoArrR Refl
rcoappCastRStep sig rt g ws lr scCtx _ rco _ CRVSizeUp TySizeUp{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHCoArrR Refl
rcoappCastRStep sig rt g ws lr scCtx _ rco _ CRVSizeMax TySizeMax{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHCoArrR Refl
rcoappCastRStep sig rt g ws lr scCtx _ rco _ CRVSizeFin TySizeFin{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExtSize RNHCoArrR Refl
rcoappCastRStep sig rt g ws lr scCtx _ rco _ CRVSizeInfty TySizeInfty drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExtSize RNHCoArrR Refl
rcoappCastRStep sig rt g ws lr scCtx _ rco _ CRVDelay TyDelay{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHCoArrR Refl
rcoappCastRStep sig rt g ws lr scCtx _ rco _ (CRVCoerceSize eq _) (TyCoerceSize _ dsc) drco = case dsc of
    SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
    SSubFun{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHCoArrR Refl
    SSubDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHCoArrR Refl
rcoappCastRStep sig rt g ws lr scCtx _ rco _ (CRVCloseCo iccv _) (TyCloseCo _ _) drco = case iccv of
    ICCVDelay -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHCoArrR Refl
    ICCVArr -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHCoArrR Refl

{- | A nominal cast of a value: a lambda or package downgrades to a representational
cast via 'RCoSub', a representational cast collapses, and a constructor
takes the cast into its fields (or downgrades when the target has a
'TCast' head).
-}
castStep ::
    forall t1 t2 h.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (v :: Expr) (co :: Co) ->
    Value sig g v ->
    HasType sig g v t1 ->
    CoHas sig g co t1 t2 ->
    RuntimeType sig g h t2 ->
    ProgressIn sig g (ECast v co)
castStep _ _ _ _ _ scCtx v co VMatch _ _ _ = NextIn (ECastR v (RCoSub co)) SCastMatch
castStep _ _ _ _ _ scCtx v co VMultOne _ _ _ = NextIn (ECastR v (RCoSub co)) SCastMultOne
castStep _ _ _ _ _ scCtx v co VMultMany _ _ _ = NextIn (ECastR v (RCoSub co)) SCastMultMany
castStep _ _ _ _ _ scCtx v co VMultMul _ _ _ = NextIn (ECastR v (RCoSub co)) SCastMultMul
castStep _ _ _ _ _ scCtx v co VSize0 _ _ _ = NextIn (ECastR v (RCoSub co)) SCastSize0
castStep _ _ _ _ _ scCtx v co VSizeUp _ _ _ = NextIn (ECastR v (RCoSub co)) SCastSizeUp
castStep _ _ _ _ _ scCtx v co VSizeMax _ _ _ = NextIn (ECastR v (RCoSub co)) SCastSizeMax
castStep _ _ _ _ _ scCtx v co VSizeFin _ _ _ = NextIn (ECastR v (RCoSub co)) SCastSizeFin
castStep _ _ _ _ _ scCtx v co VSizeInfty _ _ _ = NextIn (ECastR v (RCoSub co)) SCastSizeInfty
castStep _ _ _ _ _ scCtx v co VSizeOrdLam _ _ _ = NextIn (ECastR v (RCoSub co)) (SCastLam LVSizeOrdLam)
castStep _ _ _ _ _ scCtx v co VSizeSubLam _ _ _ = NextIn (ECastR v (RCoSub co)) (SCastLam LVSizeSubLam)
castStep _ _ _ _ _ scCtx v co VDelay _ _ _ = NextIn (ECastR v (RCoSub co)) SCastDelay
castStep _ _ _ _ _ scCtx v co (VCoerceSize eq vv) _ _ _ = NextIn (ECastR v (RCoSub co)) (SCastCoerceSize eq vv)
castStep _ _ _ _ _ _ v co (VCloseCo iccv vv) _ _ _ = NextIn (ECastR v (RCoSub co)) (SCastCloseCo iccv vv)
castStep _ _ _ _ _ scCtx v co (VSubMult eq vv) _ _ _ = NextIn (ECastR v (RCoSub co)) (SCastSubMult eq vv)
castStep _ _ _ _ _ scCtx v co VLit _ _ _ = NextIn (ECastR v (RCoSub co)) SCastLit
castStep _ _ _ _ _ scCtx v co VSolo _ _ _ = NextIn (ECastR v (RCoSub co)) SCastSolo
castStep _ _ _ _ _ scCtx v co VUTuple _ _ _ = NextIn (ECastR v (RCoSub co)) SCastUTuple
castStep _ _ _ _ _ scCtx v co VUSum _ _ _ = NextIn (ECastR v (RCoSub co)) SCastUSum
castStep _ _ _ _ _ scCtx v co VLam _ _ _ = NextIn (ECastR v (RCoSub co)) (SCastLam LVLam)
castStep _ _ _ _ _ scCtx v co VLamR _ _ _ = NextIn (ECastR v (RCoSub co)) (SCastLam LVLamR)
castStep _ _ _ _ _ scCtx v co VTLam _ _ _ = NextIn (ECastR v (RCoSub co)) (SCastLam LVTLam)
castStep _ _ _ _ _ scCtx v co VCoLam _ _ _ = NextIn (ECastR v (RCoSub co)) (SCastLam LVCoLam)
castStep _ _ _ _ _ scCtx v co VCoLamR _ _ _ = NextIn (ECastR v (RCoSub co)) (SCastLam LVCoLamR)
castStep _ _ _ _ _ scCtx v co (VPack vp) _ _ _ = NextIn (ECastR v (RCoSub co)) (SCastPack vp)
castStep _ _ _ _ _ scCtx v co (VCastR _) _ _ _ = case v of
    ECastR v0 rco -> NextIn (ECastR v0 (RCoTrans rco (RCoSub co))) SCastNomR
castStep sig rt g ws lr scCtx v co (VCon ready) (TyCon ld lc _ _) dco (RuntimeType _ kt) = case v of
    ECon d j ts ord xs kos es -> case openConWith sig rt g ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) co d ts dco kt of
        JoinCon ts2 eqSp -> case ld of
            LookupAlg ld0 alg -> case lookupVal sig ld0 of
                Is decl -> case alg of
                    AlgInd -> case decl of
                        MkDecl ks cs -> case lookupVal cs lc of
                            Is (MkCon slots) ->
                                let c0 = kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero
                                 in NextIn
                                        (ECon d j ts2 ord (kpushXs slots c0 xs kos es) (kpushKos slots c0 xs kos es) (kpushEs slots c0 xs kos es))
                                        (SPush ld lc ready dco eqSp)
                    AlgCo -> case decl of
                        MkCoDecl ks cs -> case lookupVal cs lc of
                            Is (MkCon slots) ->
                                let c0 = kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero
                                 in NextIn
                                        (ECon d j ts2 ord (kpushXs slots c0 xs kos es) (kpushKos slots c0 xs kos es) (kpushEs slots c0 xs kos es))
                                        (SPush ld lc ready dco eqSp)
        JoinConCast eqCast ->
            NextIn (ECastR (ECon d j ts ord xs kos es) (RCoSub co)) (SCastCon ready dco eqCast)

-- | A representational cast of a value.
castRStep ::
    forall t1 t2 h.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (v :: Expr) (rco :: RCo) ->
    Value sig g v ->
    HasType sig g v t1 ->
    RCoHas sig g rco t1 t2 ->
    RuntimeType sig g h t2 ->
    ProgressIn sig g (ECastR v rco)
castRStep _ _ _ _ _ scCtx _ _ VMatch _ _ _ = DoneIn (VCastR CRVMatch)
castRStep _ _ _ _ _ scCtx _ _ VMultOne _ _ _ = DoneIn (VCastR CRVMultOne)
castRStep _ _ _ _ _ scCtx _ _ VMultMany _ _ _ = DoneIn (VCastR CRVMultMany)
castRStep _ _ _ _ _ scCtx _ _ VMultMul _ _ _ = DoneIn (VCastR CRVMultMul)
castRStep _ _ _ _ _ scCtx _ _ VSize0 _ _ _ = DoneIn (VCastR CRVSize0)
castRStep _ _ _ _ _ scCtx _ _ VSizeUp _ _ _ = DoneIn (VCastR CRVSizeUp)
castRStep _ _ _ _ _ scCtx _ _ VSizeMax _ _ _ = DoneIn (VCastR CRVSizeMax)
castRStep _ _ _ _ _ scCtx _ _ VSizeFin _ _ _ = DoneIn (VCastR CRVSizeFin)
castRStep _ _ _ _ _ scCtx _ _ VSizeInfty _ _ _ = DoneIn (VCastR CRVSizeInfty)
castRStep _ _ _ _ _ scCtx _ _ VSizeOrdLam _ _ _ = DoneIn (VCastR (CRVLam LVSizeOrdLam))
castRStep _ _ _ _ _ scCtx _ _ VSizeSubLam _ _ _ = DoneIn (VCastR (CRVLam LVSizeSubLam))
castRStep _ _ _ _ _ scCtx _ _ VDelay _ _ _ = DoneIn (VCastR CRVDelay)
castRStep _ _ _ _ _ scCtx _ _ (VCoerceSize eq vv) _ _ _ = DoneIn (VCastR (CRVCoerceSize eq vv))
castRStep _ _ _ _ _ _ _ _ (VCloseCo iccv vv) _ _ _ = DoneIn (VCastR (CRVCloseCo iccv vv))
castRStep _ _ _ _ _ scCtx _ _ (VSubMult eq vv) _ _ _ = DoneIn (VCastR (CRVSubMult eq vv))
castRStep _ _ _ _ _ scCtx _ _ VSolo _ _ _ = DoneIn (VCastR CRVSolo)
castRStep _ _ _ _ _ scCtx _ _ VUTuple _ _ _ = DoneIn (VCastR CRVUTuple)
castRStep _ _ _ _ _ scCtx _ _ VUSum _ _ _ = DoneIn (VCastR CRVUSum)
castRStep _ _ _ _ _ scCtx _ _ VLit _ _ _ = DoneIn (VCastR CRVLit)
castRStep _ _ _ _ _ scCtx _ _ VLam _ _ _ = DoneIn (VCastR (CRVLam LVLam))
castRStep _ _ _ _ _ scCtx _ _ VLamR _ _ _ = DoneIn (VCastR (CRVLam LVLamR))
castRStep _ _ _ _ _ scCtx _ _ VTLam _ _ _ = DoneIn (VCastR (CRVLam LVTLam))
castRStep _ _ _ _ _ scCtx _ _ VCoLam _ _ _ = DoneIn (VCastR (CRVLam LVCoLam))
castRStep _ _ _ _ _ scCtx _ _ VCoLamR _ _ _ = DoneIn (VCastR (CRVLam LVCoLamR))
castRStep _ _ _ _ _ scCtx _ _ (VPack vp) _ _ _ = DoneIn (VCastR (CRVPack vp))
castRStep _ _ _ _ _ scCtx v r2 (VCastR _) _ _ _ = case v of
    ECastR v0 r1 -> NextIn (ECastR v0 (RCoTrans r1 r2)) SCastRTrans
castRStep sig rt g ws lr scCtx v rco (VCon ready) (TyCon l _ _ _) drco (RuntimeType _ kt) = case v of
    ECon d j ts ord xs kos es -> case rcoEnds sig g rco drco of
        Is2 _ u2 -> castRConStep sig rt g ws lr scCtx d j ts ord xs kos es rco u2 l drco kt ready

-- | Dispatch a representational cast of a constructor against a target type-constructor spine.
castRConTarget ::
    forall ks cs decl2.
    (rigidDecl decl2 ~ True) =>
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (d :: Nat) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (rco :: RCo) (d2 :: Nat) (ts2 :: List Ty) ->
    LookupAlg sig d ks cs ->
    Lookup sig d2 decl2 ->
    RCoHas sig g rco (tConApp d ts) (tConApp d2 ts2) ->
    FieldsReady ELit ord es ->
    ProgressIn sig g (ECastR (ECon d j ts ord xs kos es) rco)
castRConTarget sig rt g ws lr scCtx d j ts ord xs kos es rco d2 ts2 l l2 drco ready = case lookupVal sig l2 of
    Is (MkDecl _ _) -> case rOpenDataEq sig rt g rco d ts d2 ts2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (LookupAlg l2 AlgInd) drco of
        Refl ->
            NextIn
                (ECon d j ts2 ord (pushXsOrdR ord j rco xs Zero xs kos es) (pushKosOrdR ord j rco xs Zero kos es kos es) (pushEsOrdR ord j rco xs Zero kos es kos es))
                (SPushRCon ready drco (tConSpineConApp d ts2))
    Is (MkCoDecl _ _) -> case rOpenDataEq sig rt g rco d ts d2 ts2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (LookupAlg l2 AlgCo) drco of
        Refl ->
            NextIn
                (ECon d j ts2 ord (pushXsOrdR ord j rco xs Zero xs kos es) (pushKosOrdR ord j rco xs Zero kos es kos es) (pushEsOrdR ord j rco xs Zero kos es kos es))
                (SPushRCon ready drco (tConSpineConApp d ts2))
    Is (MkNewDecl _ _) -> case tri d d2 of
        TriEq Refl -> case l of
            LookupAlg l0 alg -> case lookupUnique l0 l2 of
                Refl -> case alg of {}
        TriLt lt -> DoneIn (VCastR (CRVNew ready (NeqLt lt) drco (tConSpineConApp d2 ts2)))
        TriGt _ eqD le -> DoneIn (VCastR (CRVNew ready (NeqGt (triGtToLt eqD le)) drco (tConSpineConApp d2 ts2)))

-- | Representational cast of a constructor: push into same datatype, or keep as a newtype/cast-head value.
castRConStep ::
    forall ks cs s rep.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (d :: Nat) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (rco :: RCo) (u2 :: Ty) ->
    LookupAlg sig d ks cs ->
    RCoHas sig g rco (tConApp d ts) u2 ->
    HasKind sig g u2 (KTy KClassSort (TTypeHead s rep)) ->
    FieldsReady ELit ord es ->
    ProgressIn sig g (ECastR (ECon d j ts ord xs kos es) rco)
castRConStep sig rt g ws lr scCtx d _ ts _ _ _ _ rco TLevity l drco KLevity _ =
    rOpenDataNotRigid sig rt g rco d ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHLevity
castRConStep sig rt g ws lr scCtx d _ ts _ _ _ _ rco TRuntimeRep l drco KRuntimeRep _ =
    rOpenDataNotRigid sig rt g rco d ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHRuntimeRep
castRConStep sig rt g ws lr scCtx d _ ts _ _ _ _ rco (TPrim _) l drco KPrim _ =
    rOpenDataNotPrim sig rt g rco d ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco
castRConStep sig rt g ws lr scCtx d _ ts _ _ _ _ rco (TSolo _) l drco (KSolo _) _ =
    rOpenDataNotRigid sig rt g rco d ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHSolo
castRConStep sig rt g ws lr scCtx d _ ts _ _ _ _ rco (TStatePrim _) l drco (KStatePrim _) _ =
    rOpenDataNotRigid sig rt g rco d ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHStatePrim
castRConStep sig rt g ws lr scCtx d _ ts _ _ _ _ rco (TUnboxedTuple _ _) l drco (KUTuple _) _ =
    rOpenDataNotRigid sig rt g rco d ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHUTuple
castRConStep sig rt g ws lr scCtx d _ ts _ _ _ _ rco (TUnboxedSum _ _) l drco (KUSum _) _ =
    rOpenDataNotRigid sig rt g rco d ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHUSum
castRConStep sig rt g ws lr scCtx d _ ts _ _ _ _ rco TMatchability l drco KMatchability ready =
    rOpenDataNotMatch sig rt g rco d ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco
castRConStep sig rt g ws lr scCtx d _ ts _ _ _ _ rco TMultiplicity l drco KMultiplicity ready =
    rOpenDataNotMult sig rt g rco d ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco
castRConStep sig rt g ws lr scCtx d _ ts _ _ _ _ rco TSize l drco KSize _ =
    rOpenDataNotRigid sig rt g rco d ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHSize
castRConStep sig rt g ws lr scCtx d _ ts _ _ _ _ rco TExtSize l drco KExtSize _ =
    rOpenDataNotRigid sig rt g rco d ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHExtSize
castRConStep sig rt g ws lr scCtx d _ ts _ _ _ _ rco (TSizeLt _ _ _) l drco (KSizeLt _ _) _ =
    rOpenDataNotRigid sig rt g rco d ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHSizeLt
castRConStep sig rt g ws lr scCtx d _ ts _ _ _ _ rco (TSizeLe _ _ _) l drco (KSizeLe _ _) _ =
    rOpenDataNotRigid sig rt g rco d ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHSizeLe
castRConStep sig rt g ws lr scCtx d _ ts _ _ _ _ rco (TSizeSub _ _) l drco (KSizeSub _ _) _ =
    rOpenDataNotRigid sig rt g rco d ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHSizeSub
castRConStep sig rt g ws lr scCtx d _ ts _ _ _ _ rco (TDelayed _ _ _ _) l drco (KDelayed _ _ _) _ =
    rOpenDataNotRigid sig rt g rco d ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHDelayed
castRConStep sig rt g ws lr scCtx d _ ts _ _ _ _ rco (TSizeArr _ _) l drco (KSizeArr _ _) _ =
    rOpenDataNotRigid sig rt g rco d ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHSizeArr
castRConStep _ _ _ _ _ scCtx _ _ _ _ _ _ _ _ (THidden _) _ drco (KHidden _ _) ready = DoneIn (VCastR (CRVCast ready drco Refl))
castRConStep _ _ _ _ _ scCtx _ _ _ _ _ _ _ _ (TFam _ _) _ drco (KFamily _ _) ready = DoneIn (VCastR (CRVCast ready drco Refl))
castRConStep sig rt g ws lr scCtx d j ts ord xs kos es rco (TCon d2) l drco (KCon l2) ready =
    castRConTarget sig rt g ws lr scCtx d j ts ord xs kos es rco d2 [] l l2 drco ready
castRConStep sig rt g ws lr scCtx d j ts ord xs kos es rco (TApp f a) l drco kt@(KApp kf _ _) ready =
    case openFunSpine f kf of
        OFSCon d2 ts2' Refl -> case applyTyArgsAppend (TCon d2) ts2' [a] of
            Refl -> case splitAppKind (TCon d2) (appendTys ts2' [a]) kt of
                SplitAppKind (KCon l2) _ ->
                    castRConTarget sig rt g ws lr scCtx d j ts ord xs kos es rco d2 (appendTys ts2' [a]) l l2 drco ready
        OFSCast eqCast -> DoneIn (VCastR (CRVCast ready drco (tConSpineAccCast f [] [a] eqCast)))
        OFSVar x ts2' Refl -> case applyTyArgsAppend (TVar x) ts2' [a] of
            Refl -> rOpenDataNotVarApp sig rt g rco d ts x (appendTys ts2' [a]) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco
castRConStep sig rt g ws lr scCtx d _ ts _ _ _ _ rco (TArr _ _ _ _ _ a b) l drco (KArr _ _ _ _ _ _) ready =
    rOpenDataNotArr sig rt g rco d ts a b ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco
castRConStep sig rt g ws lr scCtx d _ ts _ _ _ _ rco (TAll _ _ k b) l drco (KAll _ _ _) ready =
    rOpenDataNotAll sig rt g rco d ts k b ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco
castRConStep sig rt g ws lr scCtx d _ ts _ _ _ _ rco (TExists _ k b) l drco (KExists _ _) ready =
    rOpenDataNotExists sig rt g rco d ts k b ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco
castRConStep sig rt g ws lr scCtx d _ ts _ _ _ _ rco (TPi _ _ _ a b) l drco (KPi _ _ _ _) ready =
    rOpenDataNotPi sig rt g rco d ts a b ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco
castRConStep sig rt g ws lr scCtx d _ ts _ _ _ _ rco (TCoArr _ _ t1 t2 b) l drco (KCoArr _ _ _ _ _) ready =
    rOpenDataNotCoArr sig rt g rco d ts t1 t2 b ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco
castRConStep sig rt g ws lr scCtx d _ ts _ _ _ _ rco (TCoArrR t1 t2 b) l drco (KCoArrR _ _ _) ready =
    rOpenDataNotCoArrR sig rt g rco d ts t1 t2 b ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco
castRConStep _ _ _ _ _ scCtx _ _ _ _ _ _ _ _ (TVar _) _ _ (KVarT l _) _ = case sizeOnlyEntry scCtx l of {}
castRConStep _ _ _ _ _ scCtx _ _ _ _ _ _ _ _ (TCast _ _) _ drco (KCast _ _ _) ready = DoneIn (VCastR (CRVCast ready drco Refl))
castRConStep _ _ _ _ _ scCtx _ _ _ _ _ _ _ _ (TCApp _ _) _ drco (KCApp _ _ _) ready = DoneIn (VCastR (CRVCast ready drco Refl))
castRConStep _ _ _ _ _ scCtx _ _ _ _ _ _ _ _ (TPro _ _ _ _) _ _ kt ready = case kt of {}
castRConStep _ _ _ _ _ scCtx _ _ _ _ _ _ _ _ (TTm _) _ _ kt ready = case kt of {}
castRConStep _ _ _ _ _ scCtx _ _ _ _ _ _ _ _ TSort _ _ kt _ = case kt of {}
castRConStep _ _ _ _ _ scCtx _ _ _ _ _ _ _ _ (TTypeHead _ _) _ _ kt _ = case kt of {}
castRConStep _ _ _ _ _ scCtx _ _ _ _ _ _ _ _ (TLevVal _) _ _ kt _ = case kt of {}
castRConStep _ _ _ _ _ scCtx _ _ _ _ _ _ _ _ (TRepBoxed _) _ _ kt _ = case kt of {}
castRConStep _ _ _ _ _ scCtx _ _ _ _ _ _ _ _ (TRepScalar _) _ _ kt _ = case kt of {}
castRConStep _ _ _ _ _ scCtx _ _ _ _ _ _ _ _ (TRepTuple _) _ _ kt _ = case kt of {}
castRConStep _ _ _ _ _ scCtx _ _ _ _ _ _ _ _ (TRepSum _) _ _ kt _ = case kt of {}

-- | A representational-cast value cannot have an algebraic datatype type.
castRNotData ::
    forall r ks cs.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (v :: Expr) (rco :: RCo) (u1 :: Ty) (d2 :: Nat) (ts2 :: List Ty) ->
    CastRValue sig g v rco ->
    HasType sig g v u1 ->
    RCoHas sig g rco u1 (tConApp d2 ts2) ->
    LookupAlg sig d2 ks cs ->
    r
castRNotData sig rt g ws lr scCtx v rco u1 d2 ts2 crv dv drco l = case crv of
    CRVLam LVLam -> case dv of
        TyLam{} -> case u1 of
            TArr _ _ _ _ _ a1 b1 -> rOpenDataNotArr sig rt g (RCoSym rco) d2 ts2 a1 b1 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco)
    CRVLam LVLamR -> case v of
        ELamR tm vis mp a body -> case retainedLambdaHeadIn sig g tm vis mp a body dv of
            OrdinaryArrow -> case u1 of
                TArr _ _ _ _ _ a1 b1 -> rOpenDataNotArr sig rt g (RCoSym rco) d2 ts2 a1 b1 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco)
            RetainedArrow -> case u1 of
                TPi _ _ _ a1 b1 -> rOpenDataNotPi sig rt g (RCoSym rco) d2 ts2 a1 b1 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco)
    CRVLam LVTLam -> case dv of
        TyTLam{} -> case u1 of
            TAll _ _ k1 b1 -> rOpenDataNotAll sig rt g (RCoSym rco) d2 ts2 k1 b1 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco)
    CRVLam LVCoLam -> case dv of
        TyCoLam{} -> case u1 of
            TCoArr _ _ t1' t2' b1 -> rOpenDataNotCoArr sig rt g (RCoSym rco) d2 ts2 t1' t2' b1 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco)
    CRVLam LVCoLamR -> case dv of
        TyCoLamR{} -> case u1 of
            TCoArrR t1' t2' b1 -> rOpenDataNotCoArrR sig rt g (RCoSym rco) d2 ts2 t1' t2' b1 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco)
    CRVLam LVSizeOrdLam -> case dv of
        TySizeOrdLam{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco) RNHSizeArr
    CRVLam LVSizeSubLam -> case dv of
        TySizeSubLam{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco) RNHSizeArr
    CRVSize0 -> case dv of
        TySize0 -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco) RNHSize
    CRVSizeUp -> case dv of
        TySizeUp{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco) RNHSize
    CRVSizeMax -> case dv of
        TySizeMax{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco) RNHSize
    CRVSizeFin -> case dv of
        TySizeFin{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco) RNHExtSize
    CRVSizeInfty -> case dv of
        TySizeInfty -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco) RNHExtSize
    CRVDelay -> case dv of
        TyDelay{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco) RNHDelayed
    CRVCoerceSize eq _ -> case dv of
        TyCoerceSize _ dsc -> case dsc of
            SSubVarEv l0 -> sizeOnlyNoSizeSub scCtx l0
            SSubRefl _ -> case eq of {}
            SSubTrans _ _ -> case eq of {}
            SSubCast{} -> case eq of {}
            SSubCov{} -> case eq of {}
            SSubContra{} -> case eq of {}
            SSubFun{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco) RNHArr
            SSubDelay{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco) RNHDelayed
    CRVCloseCo iccv _ -> case dv of
        TyCloseCo _ _ -> case iccv of
            ICCVDelay -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco) RNHDelayed
            ICCVArr -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco) RNHArr
    CRVMatch -> case dv of
        TyMatch -> rOpenDataNotMatch sig rt g (RCoSym rco) d2 ts2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco)
    CRVMultOne -> case dv of
        TyMultOne -> rOpenDataNotMult sig rt g (RCoSym rco) d2 ts2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco)
    CRVMultMany -> case dv of
        TyMultMany -> rOpenDataNotMult sig rt g (RCoSym rco) d2 ts2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco)
    CRVMultMul -> case dv of
        TyMultMul{} -> rOpenDataNotMult sig rt g (RCoSym rco) d2 ts2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco)
    CRVSubMult eq _ -> case dv of
        TySubMult _ dsc -> case dsc of
            SMRefl -> case eq of {}
            SMTrans _ _ -> case eq of {}
            SMOne{} -> case u1 of
                TArr _ _ _ _ _ a1 b1 -> rOpenDataNotArr sig rt g (RCoSym rco) d2 ts2 a1 b1 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco)
            SMArr{} -> case u1 of
                TArr _ _ _ _ _ a1 b1 -> rOpenDataNotArr sig rt g (RCoSym rco) d2 ts2 a1 b1 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco)
            SMAll{} -> case u1 of
                TAll _ _ k1 b1 -> rOpenDataNotAll sig rt g (RCoSym rco) d2 ts2 k1 b1 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco)
            SMPi{} -> case u1 of
                TPi _ _ _ a1 b1 -> rOpenDataNotPi sig rt g (RCoSym rco) d2 ts2 a1 b1 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco)
    CRVSolo -> case dv of
        TySolo{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco) RNHSolo
    CRVUTuple -> case dv of
        TyUTuple{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco) RNHUTuple
    CRVUSum -> case dv of
        TyUSum{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco) RNHUSum
    CRVLit -> case dv of
        TyLit -> rOpenDataNotPrim sig rt g (RCoSym rco) d2 ts2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco)
    CRVPack _ -> case dv of
        TyPack{} -> case u1 of
            TExists _ k b -> rOpenDataNotExists sig rt g (RCoSym rco) d2 ts2 k b ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l (RCSym drco)
    CRVNew _ neq drco1 eq1 -> case rcoUnique drco1 drco of
        Eq2 Refl Refl -> case dv of
            TyCon l0@(LookupAlg l0' _) _ ka0 _ -> case conPartsKArgs l0' (Is u1) ka0 of
                Is2 d0 ts0 -> case tConSpineConApp d2 ts2 of
                    Refl -> case eq1 of
                        Refl -> case rOpenDataEq sig rt g rco d0 ts0 d2 ts2 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l0 l drco of
                            Refl -> neqIrrefl neq
    CRVCast _ drco1 eq1 -> case rcoUnique drco1 drco of
        Eq2 Refl Refl -> case tConSpineConApp d2 ts2 of
            Refl -> case eq1 of {}

{- | Canonical forms at a datatype: an ordinary match takes the alternative
of the constructor.
-}
caseStep ::
    forall ks cs hr.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (q :: Ty) (d :: Nat) (ts :: List Ty) (e :: Expr) (r :: Ty) (alts :: List Expr) ->
    Value sig g e ->
    HasType sig g e (tConApp d ts) ->
    LookupAlg sig d ks cs ->
    AltsOk sig g q alts cs ts hr r ->
    ProgressIn sig g (ECase q e r alts)
caseStep _ _ _ _ _ scCtx _ d ts e _ alts (VCon ready) (TyCon l' lc _ _) l ok = case e of
    ECon d' _ ts' ord xs kos es -> case tConSpineConApp d ts of
        Refl -> case tConSpineConApp d' ts' of
            Refl -> case lookupAlgUnique l l' of
                AlgEq Refl Refl -> case pickAlt alts ok lc of
                    Picked alt la -> NextIn (applyOrd ord alt xs kos es) (SCase ready la)
caseStep sig rt g ws lr scCtx _ d ts e _ _ (VCastR crv) (TyCastR dv drco _) l _ = case e of
    ECastR v rco -> case rcoEnds sig g rco drco of
        Is2 u1 _ -> castRNotData sig rt g ws lr scCtx v rco u1 d ts crv dv drco l
caseStep _ _ _ _ _ scCtx _ d ts _ _ _ (VPack _) TyPack{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ scCtx _ d ts _ _ _ VMatch TyMatch _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ scCtx _ d ts _ _ _ VMultOne TyMultOne _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ scCtx _ d ts _ _ _ VMultMany TyMultMany _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ scCtx _ d ts _ _ _ VMultMul TyMultMul{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ scCtx _ d ts _ _ _ VSize0 TySize0 _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ scCtx _ d ts _ _ _ VSizeUp TySizeUp{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ scCtx _ d ts _ _ _ VSizeMax TySizeMax{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ scCtx _ d ts _ _ _ VSizeFin TySizeFin{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ scCtx _ d ts _ _ _ VSizeInfty TySizeInfty _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ scCtx _ d ts _ _ _ VSizeOrdLam TySizeOrdLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ scCtx _ d ts _ _ _ VSizeSubLam TySizeSubLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ scCtx _ d ts _ _ _ VDelay TyDelay{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ scCtx _ d ts _ _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) _ _ = case dsc of
    SSubVarEv l0 -> sizeOnlyNoSizeSub scCtx l0
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
    SSubFun{} -> absurdConSpine (tConSpineConApp d ts)
    SSubDelay{} -> absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ _ _ d ts _ _ _ (VCloseCo iccv _) (TyCloseCo _ _) _ _ = case iccv of
    ICCVDelay -> absurdConSpine (tConSpineConApp d ts)
    ICCVArr -> absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ scCtx _ d ts _ _ _ VLit TyLit _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ scCtx _ d ts _ _ _ VSolo TySolo{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ scCtx _ d ts _ _ _ VUTuple TyUTuple{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ scCtx _ d ts _ _ _ VUSum TyUSum{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ scCtx _ d ts _ _ _ (VSubMult eq _) (TySubMult _ dsc) _ _ = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> absurdConSpine (tConSpineConApp d ts)
    SMArr{} -> absurdConSpine (tConSpineConApp d ts)
    SMAll{} -> absurdConSpine (tConSpineConApp d ts)
    SMPi{} -> absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ scCtx _ d ts _ _ _ VLam TyLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep sig _ g _ _ _ _ d ts (ELamR tm vis mp a body) _ _ VLamR dt _ _ = case retainedLambdaHeadIn sig g tm vis mp a body dt of
    OrdinaryArrow -> absurdConSpine (tConSpineConApp d ts)
    RetainedArrow -> absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ scCtx _ d ts _ _ _ VTLam TyTLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ scCtx _ d ts _ _ _ VCoLam TyCoLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ scCtx _ d ts _ _ _ VCoLamR TyCoLamR{} _ _ = absurdConSpine (tConSpineConApp d ts)

{- | Canonical forms at a datatype: a retained match takes the alternative
of the constructor.
-}
caseRStep ::
    forall ks cs j0.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (q :: Ty) (d :: Nat) (ts :: List Ty) (i :: Ty) (e :: Expr) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    Value sig g e ->
    HasType sig g e (tConApp d ts) ->
    LookupAlg sig d ks cs ->
    AltsROk sig g q alts cs ts i d j0 r ->
    ProgressIn sig g (ECaseR q i e co r alts)
caseRStep _ _ _ _ _ scCtx _ d ts _ e co _ alts (VCon ready) dty l ok = case e of
    ECon d' _ ts' ord xs kos es -> case dty of
        TyCon l' lc _ _ -> case tConSpineConApp d ts of
            Refl -> case tConSpineConApp d' ts' of
                Refl -> case lookupAlgUnique l l' of
                    AlgEq Refl Refl -> case pickAltR alts ok lc of
                        Picked alt la -> NextIn (ECoApp (applyOrd ord alt xs kos es) co) (SCaseR ready la)
caseRStep sig rt g ws lr scCtx _ d ts _ e _ _ _ (VCastR crv) (TyCastR dv drco _) l _ = case e of
    ECastR v rco -> case rcoEnds sig g rco drco of
        Is2 u1 _ -> castRNotData sig rt g ws lr scCtx v rco u1 d ts crv dv drco l
caseRStep _ _ _ _ _ scCtx _ d ts _ _ _ _ _ (VPack _) TyPack{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ scCtx _ d ts _ _ _ _ _ VMatch TyMatch _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ scCtx _ d ts _ _ _ _ _ VMultOne TyMultOne _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ scCtx _ d ts _ _ _ _ _ VMultMany TyMultMany _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ scCtx _ d ts _ _ _ _ _ VMultMul TyMultMul{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ scCtx _ d ts _ _ _ _ _ VSize0 TySize0 _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ scCtx _ d ts _ _ _ _ _ VSizeUp TySizeUp{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ scCtx _ d ts _ _ _ _ _ VSizeMax TySizeMax{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ scCtx _ d ts _ _ _ _ _ VSizeFin TySizeFin{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ scCtx _ d ts _ _ _ _ _ VSizeInfty TySizeInfty _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ scCtx _ d ts _ _ _ _ _ VSizeOrdLam TySizeOrdLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ scCtx _ d ts _ _ _ _ _ VSizeSubLam TySizeSubLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ scCtx _ d ts _ _ _ _ _ VDelay TyDelay{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ scCtx _ d ts _ _ _ _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) _ _ = case dsc of
    SSubVarEv l0 -> sizeOnlyNoSizeSub scCtx l0
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
    SSubFun{} -> absurdConSpine (tConSpineConApp d ts)
    SSubDelay{} -> absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ _ _ d ts _ _ _ _ _ (VCloseCo iccv _) (TyCloseCo _ _) _ _ = case iccv of
    ICCVDelay -> absurdConSpine (tConSpineConApp d ts)
    ICCVArr -> absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ scCtx _ d ts _ _ _ _ _ VLit TyLit _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ scCtx _ d ts _ _ _ _ _ VSolo TySolo{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ scCtx _ d ts _ _ _ _ _ VUTuple TyUTuple{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ scCtx _ d ts _ _ _ _ _ VUSum TyUSum{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ scCtx _ d ts _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) _ _ = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> absurdConSpine (tConSpineConApp d ts)
    SMArr{} -> absurdConSpine (tConSpineConApp d ts)
    SMAll{} -> absurdConSpine (tConSpineConApp d ts)
    SMPi{} -> absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ scCtx _ d ts _ _ _ _ _ VLam TyLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep sig _ g _ _ _ _ d ts _ (ELamR tm vis mp a body) _ _ _ VLamR dt _ _ = case retainedLambdaHeadIn sig g tm vis mp a body dt of
    OrdinaryArrow -> absurdConSpine (tConSpineConApp d ts)
    RetainedArrow -> absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ scCtx _ d ts _ _ _ _ _ VTLam TyTLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ scCtx _ d ts _ _ _ _ _ VCoLam TyCoLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ scCtx _ d ts _ _ _ _ _ VCoLamR TyCoLamR{} _ _ = absurdConSpine (tConSpineConApp d ts)

-- | An alternative at a known position.
data Picked (alts :: List Expr) (i :: Nat) where
    Picked :: foreach (alt :: Expr) -> Lookup alts i alt -> Picked alts i

-- | Find the alternative of constructor @i@ of an ordinary match.
pickAlt ::
    forall sig g q cs ts hr r i fs.
    foreach (alts :: List Expr) ->
    AltsOk sig g q alts cs ts hr r ->
    Lookup cs i fs ->
    Picked alts i
pickAlt [] AltsNil lc = case lc of {}
pickAlt (alt : _) (AltsCons _ _ _) LHere = Picked alt LHere
pickAlt (_ : alts) (AltsCons _ _ ok) (LThere lc) = case pickAlt alts ok lc of
    Picked a la -> Picked a (LThere la)

-- | Find the alternative of constructor @j@ of a retained match.
pickAltR ::
    forall sig g q cs ts ix d j0 r j con.
    foreach (alts :: List Expr) ->
    AltsROk sig g q alts cs ts ix d j0 r ->
    Lookup cs j con ->
    Picked alts j
pickAltR [] AltsRNil lc = case lc of {}
pickAltR (alt : _) (AltsRCons _ _ _ _) LHere = Picked alt LHere
pickAltR (alt : _) (AltsRConsGadt _ _ _ _) LHere = Picked alt LHere
pickAltR (_ : alts) (AltsRCons _ _ _ ok) (LThere lc) = case pickAltR alts ok lc of
    Picked a la -> Picked a (LThere la)
pickAltR (_ : alts) (AltsRConsGadt _ _ _ ok) (LThere lc) = case pickAltR alts ok lc of
    Picked a la -> Picked a (LThere la)

-- | A closed existential value has a visible package, possibly behind a cast.
openPackageCase ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (h :: ExistsFlag) (k2 :: Kind) (b2 :: Ty) (p :: Expr) (r :: Ty) (arms :: List Expr) ->
    Value sig g p -> HasType sig g p (TExists h k2 b2) -> ProgressIn sig g (EUnpackCase (TExists h k2 b2) p r arms)
openPackageCase sig rt g ws lr scCtx h k2 b2 p r arms value d =
    case observePackageIn sig rt g ws lr scCtx h k2 b2 p value d of
        VisiblePackageIn (BareWitness v) -> case p of EPack _ w e -> NextIn (ECase TMultMany e r (substEs Zero (typeRepl w) arms)) (SOpenCasePack v)
        VisiblePackageIn (CastWitness v tags) -> case p of
            ECastR (EPack source w e) gamma -> case d of
                TyCastR TyPack{} _ _ -> case source of
                    TExists f k1 b1 -> case pushedParts f k1 b1 k2 b2 w e gamma of
                        Is2 w2 e2 -> NextIn (ECase TMultMany e2 r (substEs Zero (typeRepl w2) arms)) (SOpenCaseCast v tags)

-- | Observe an outer package and preserve the inner witness binder.
openNestedPackage ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (h :: ExistsFlag) (k2 :: Kind) (b2 :: Ty) (p :: Expr) (r :: Ty) (arms :: List Expr) ->
    Value sig g p -> HasType sig g p (TExists h k2 b2) -> ProgressIn sig g (EUnpackNested (TExists h k2 b2) p r arms)
openNestedPackage sig rt g ws lr scCtx h k2 b2 p r arms value d =
    case observePackageIn sig rt g ws lr scCtx h k2 b2 p value d of
        VisiblePackageIn (BareWitness v) -> case p of EPack _ w e -> NextIn (EUnpackCase (instTy b2 w) e r (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms)) (SNestedPack v)
        VisiblePackageIn (CastWitness v tags) -> case p of
            ECastR (EPack source w e) gamma -> case d of
                TyCastR TyPack{} _ _ -> case source of
                    TExists f k1 b1 -> case pushedParts f k1 b1 k2 b2 w e gamma of
                        Is2 w2 e2 -> NextIn (EUnpackCase (instTy b2 w2) e2 r (substEs (Succ Zero) (shiftRepl Zero (typeRepl w2)) arms)) (SNestedCast v tags)

-- | Hide the witness index until a package is observed.
data VisiblePackage sig p schema where
    VisiblePackage :: PackedWitness sig [] p schema w -> VisiblePackage sig p schema

-- | Open witness observation in a size-only context.
data VisiblePackageIn sig g p schema where
    VisiblePackageIn :: PackedWitness sig g p schema w -> VisiblePackageIn sig g p schema

-- | Closed consistency excludes all other values at an existential type.
observePackage ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (h :: ExistsFlag) (k2 :: Kind) (b2 :: Ty) (p :: Expr) ->
    Value sig [] p -> HasType sig [] p (TExists h k2 b2) -> VisiblePackage sig p (TExists h k2 b2)
observePackage sig rt ws lr h k2 b2 p val d = case observePackageIn sig rt [] ws lr SCNil h k2 b2 p val d of
    VisiblePackageIn pw -> VisiblePackage pw

-- | Size-only open consistency excludes all other values at an existential type.
observePackageIn ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (h :: ExistsFlag) (k2 :: Kind) (b2 :: Ty) (p :: Expr) ->
    Value sig g p -> HasType sig g p (TExists h k2 b2) -> VisiblePackageIn sig g p (TExists h k2 b2)
observePackageIn _ _ _ _ _ scCtx _ _ _ _ (VPack v) TyPack{} = VisiblePackageIn (BareWitness v)
observePackageIn sig rt g ws lr scCtx _ k2 _ (ECastR pkg co) (VCastR (CRVPack v)) (TyCastR dp@TyPack{} dc (RuntimeType _ kt@KExists{})) = case pkg of
    EPack (TExists _ k1 _) _ _ ->
        let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
            tags = rOpenAllSameKind sig rt g marker ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCPackKind v (toIrrel dp) kt dc)
         in VisiblePackageIn (CastWitness v tags)
observePackageIn _ _ _ _ _ scCtx _ _ _ (ECon d _ ts _ _ _ _) (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
observePackageIn sig _ g _ _ _ _ _ _ (ELamR tm vis mp a body) VLamR dt = case retainedLambdaHeadIn sig g tm vis mp a body dt of {}
observePackageIn _ _ _ _ _ scCtx _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
observePackageIn _ _ _ _ _ scCtx _ _ _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
observePackageIn _ _ _ _ _ _ _ _ _ _ (VCloseCo iccv _) d@TyCloseCo{} = case closeCoValHasTy iccv d of {}
observePackageIn sig rt g ws lr scCtx _ k b (ECastR (ECon d _ ts _ _ _ _) co) (VCastR _) (TyCastR (TyCon l _ _ _) dc _) = rOpenDataNotExists sig rt g co d ts k b ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l dc
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR _ co) (VCastR CRVMatch) (TyCastR TyMatch dc _) = rOpenMatchNotHead sig rt g co ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) dc NMExists
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR _ co) (VCastR CRVMultOne) (TyCastR TyMultOne dc _) = rOpenMultNotHead sig rt g co ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) dc NMuExists
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR _ co) (VCastR CRVMultMany) (TyCastR TyMultMany dc _) = rOpenMultNotHead sig rt g co ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) dc NMuExists
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR _ co) (VCastR CRVMultMul) (TyCastR TyMultMul{} dc _) = rOpenMultNotHead sig rt g co ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) dc NMuExists
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR _ co) (VCastR CRVSize0) (TyCastR TySize0 dc _) = rOpenRigidDisjoint sig rt g co ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) dc RNHSize RNHExists Refl
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR _ co) (VCastR CRVSizeUp) (TyCastR TySizeUp{} dc _) = rOpenRigidDisjoint sig rt g co ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) dc RNHSize RNHExists Refl
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR _ co) (VCastR CRVSizeMax) (TyCastR TySizeMax{} dc _) = rOpenRigidDisjoint sig rt g co ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) dc RNHSize RNHExists Refl
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR _ co) (VCastR CRVSizeFin) (TyCastR TySizeFin{} dc _) = rOpenRigidDisjoint sig rt g co ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) dc RNHExtSize RNHExists Refl
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR _ co) (VCastR CRVSizeInfty) (TyCastR TySizeInfty dc _) = rOpenRigidDisjoint sig rt g co ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) dc RNHExtSize RNHExists Refl
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR _ co) (VCastR CRVDelay) (TyCastR TyDelay{} dc _) = rOpenRigidDisjoint sig rt g co ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) dc RNHDelayed RNHExists Refl
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR _ co) (VCastR (CRVCoerceSize eq _)) (TyCastR (TyCoerceSize _ dsc) dc _) = case dsc of
    SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
    SSubFun{} -> rOpenRigidDisjoint sig rt g co ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) dc RNHArr RNHExists Refl
    SSubDelay{} -> rOpenRigidDisjoint sig rt g co ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) dc RNHDelayed RNHExists Refl
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR _ co) (VCastR (CRVCloseCo iccv _)) (TyCastR (TyCloseCo _ _) dc _) = case iccv of
    ICCVDelay -> rOpenRigidDisjoint sig rt g co ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) dc RNHDelayed RNHExists Refl
    ICCVArr -> rOpenRigidDisjoint sig rt g co ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) dc RNHArr RNHExists Refl
observePackageIn _ _ _ _ _ scCtx _ _ _ _ VSolo d = case d of {}
observePackageIn _ _ _ _ _ scCtx _ _ _ _ VUTuple d = case d of {}
observePackageIn _ _ _ _ _ scCtx _ _ _ _ VUSum d = case d of {}
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR _ co) (VCastR CRVSolo) (TyCastR TySolo{} dc _) =
    rOpenRigidDisjoint sig rt g co ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) dc RNHSolo RNHExists Refl
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR _ co) (VCastR CRVUTuple) (TyCastR TyUTuple{} dc _) =
    rOpenRigidDisjoint sig rt g co ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) dc RNHUTuple RNHExists Refl
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR _ co) (VCastR CRVUSum) (TyCastR TyUSum{} dc _) =
    rOpenRigidDisjoint sig rt g co ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) dc RNHUSum RNHExists Refl
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR _ co) (VCastR CRVLit) (TyCastR TyLit dc _) = rOpenPrimNotHead sig rt g co ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) dc NPExists
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR _ co) (VCastR (CRVSubMult eq _)) (TyCastR (TySubMult _ dsc) dc _) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> rOpenExistsNotArr sig rt g (RCoSym co) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym dc)
    SMArr{} -> rOpenExistsNotArr sig rt g (RCoSym co) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym dc)
    SMAll{} -> rOpenExistsNotAll sig rt g (RCoSym co) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym dc)
    SMPi{} -> rOpenExistsNotPi sig rt g (RCoSym co) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym dc)
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR _ co) (VCastR (CRVLam LVLam)) (TyCastR TyLam{} dc _) = rOpenExistsNotArr sig rt g (RCoSym co) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym dc)
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR (ELamR tm vis mp a e) co) (VCastR (CRVLam LVLamR)) (TyCastR dt dc _) = case retainedLambdaHeadIn sig g tm vis mp a e dt of
    OrdinaryArrow -> rOpenExistsNotArr sig rt g (RCoSym co) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym dc)
    RetainedArrow -> rOpenExistsNotPi sig rt g (RCoSym co) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym dc)
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR _ co) (VCastR (CRVLam LVTLam)) (TyCastR TyTLam{} dc _) = rOpenExistsNotAll sig rt g (RCoSym co) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym dc)
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR _ co) (VCastR (CRVLam LVCoLam)) (TyCastR TyCoLam{} dc _) = rOpenExistsNotCoArr sig rt g (RCoSym co) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym dc)
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR _ co) (VCastR (CRVLam LVCoLamR)) (TyCastR TyCoLamR{} dc _) = rOpenExistsNotCoArrR sig rt g (RCoSym co) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym dc)
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR _ co) (VCastR (CRVLam LVSizeOrdLam)) (TyCastR TySizeOrdLam{} dc _) = rOpenRigidDisjoint sig rt g co ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) dc RNHSizeArr RNHExists Refl
observePackageIn sig rt g ws lr scCtx _ _ _ (ECastR _ co) (VCastR (CRVLam LVSizeSubLam)) (TyCastR TySizeSubLam{} dc _) = rOpenRigidDisjoint sig rt g co ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) dc RNHSizeArr RNHExists Refl

-- | Every size-order evidence derivation in a size-only context witnesses a strict or weak size predicate.
sizeOrdHasPredOpen :: SizeOnlyCtx g -> SizeOrdHas sig g ev p -> IsSizeOrdPred p
sizeOrdHasPredOpen scCtx (SO_Var l) = sizeOnlyNoSizeOrd scCtx l
sizeOrdHasPredOpen _ SO_CastLt{} = ISOPLt
sizeOrdHasPredOpen _ SO_CastLe{} = ISOPLe
sizeOrdHasPredOpen _ SO_ReflLe{} = ISOPLe
sizeOrdHasPredOpen _ SO_ZeroLe{} = ISOPLe
sizeOrdHasPredOpen _ SO_UpLt{} = ISOPLt
sizeOrdHasPredOpen _ SO_TransLe{} = ISOPLe
sizeOrdHasPredOpen _ SO_TransLt{} = ISOPLt
sizeOrdHasPredOpen _ SO_TransLtLe{} = ISOPLt
sizeOrdHasPredOpen _ SO_TransLeLt{} = ISOPLt
sizeOrdHasPredOpen _ SO_LtToLe{} = ISOPLe
sizeOrdHasPredOpen _ SO_UpMonoLe{} = ISOPLe
sizeOrdHasPredOpen _ SO_UpMonoLt{} = ISOPLt
sizeOrdHasPredOpen _ SO_LtUp{} = ISOPLe
sizeOrdHasPredOpen _ SO_UpLe{} = ISOPLt
sizeOrdHasPredOpen _ SO_MaxL{} = ISOPLe
sizeOrdHasPredOpen _ SO_MaxR{} = ISOPLe
sizeOrdHasPredOpen _ SO_MaxLubLe{} = ISOPLe
sizeOrdHasPredOpen _ SO_MaxLubLt{} = ISOPLt
sizeOrdHasPredOpen _ SO_FinInf{} = ISOPLt
sizeOrdHasPredOpen _ SO_LeInf{} = ISOPLe
sizeOrdHasPredOpen _ SO_ExtZeroLe{} = ISOPLe
sizeOrdHasPredOpen _ SO_FinMonoLe{} = ISOPLe
sizeOrdHasPredOpen _ SO_FinUnpackLe{} = ISOPLe
sizeOrdHasPredOpen _ SO_FinLt{} = ISOPLt
sizeOrdHasPredOpen _ SO_FinUnpackLt{} = ISOPLt
sizeOrdHasPredOpen _ SO_ExtLtToLe{} = ISOPLe
sizeOrdHasPredOpen _ SO_ExtUpLe{} = ISOPLt
sizeOrdHasPredOpen _ SO_ExtLtToUpLe{} = ISOPLe
sizeOrdHasPredOpen _ SO_ExtMaxLubLe{} = ISOPLe

-- | Canonical forms at a size-order qualified function type.
sizeOrdAppStep ::
    forall p r.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (f :: Expr) (ev :: SizeOrdEv) ->
    Value sig g f ->
    HasType sig g f (TSizeArr p r) ->
    SizeOrdHas sig g ev p ->
    ProgressIn sig g (ESizeOrdApp f ev)
sizeOrdAppStep _ _ _ _ _ scCtx (ESizeOrdLam _ b) ev VSizeOrdLam _ _ = NextIn (substE Zero (sizeOrdRepl ev) b) SSizeOrdBeta
sizeOrdAppStep _ _ _ _ _ scCtx _ _ VSizeSubLam TySizeSubLam{} dev = case sizeOrdHasPredOpen scCtx dev of {}
sizeOrdAppStep _ _ _ _ _ scCtx _ _ VLam d _ = case d of {}
sizeOrdAppStep sig _ g _ _ _ (ELamR tm vis mp a body) _ VLamR d _ = case retainedLambdaHeadIn sig g tm vis mp a body d of {}
sizeOrdAppStep _ _ _ _ _ scCtx _ _ VTLam d _ = case d of {}
sizeOrdAppStep _ _ _ _ _ scCtx _ _ VCoLam d _ = case d of {}
sizeOrdAppStep _ _ _ _ _ scCtx _ _ VCoLamR d _ = case d of {}
sizeOrdAppStep _ _ _ _ _ scCtx _ _ VDelay d _ = case d of {}
sizeOrdAppStep _ _ _ _ _ scCtx _ _ VMatch d _ = case d of {}
sizeOrdAppStep _ _ _ _ _ scCtx _ _ VMultOne d _ = case d of {}
sizeOrdAppStep _ _ _ _ _ scCtx _ _ VMultMany d _ = case d of {}
sizeOrdAppStep _ _ _ _ _ scCtx _ _ VMultMul d _ = case d of {}
sizeOrdAppStep _ _ _ _ _ scCtx _ _ VSize0 d _ = case d of {}
sizeOrdAppStep _ _ _ _ _ scCtx _ _ VSizeUp d _ = case d of {}
sizeOrdAppStep _ _ _ _ _ scCtx _ _ VSizeMax d _ = case d of {}
sizeOrdAppStep _ _ _ _ _ scCtx _ _ VSizeFin d _ = case d of {}
sizeOrdAppStep _ _ _ _ _ scCtx _ _ VSizeInfty d _ = case d of {}
sizeOrdAppStep _ _ _ _ _ scCtx _ _ VLit d _ = case d of {}
sizeOrdAppStep _ _ _ _ _ scCtx _ _ VSolo d _ = case d of {}
sizeOrdAppStep _ _ _ _ _ scCtx _ _ VUTuple d _ = case d of {}
sizeOrdAppStep _ _ _ _ _ scCtx _ _ VUSum d _ = case d of {}
sizeOrdAppStep _ _ _ _ _ scCtx _ _ (VPack _) d _ = case d of {}
sizeOrdAppStep _ _ _ _ _ scCtx _ _ (VSubMult eq _) (TySubMult _ dsc) _ = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
sizeOrdAppStep _ _ _ _ _ scCtx _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) _ = case dsc of
    SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
sizeOrdAppStep _ _ _ _ _ _ _ _ (VCloseCo iccv _) d@TyCloseCo{} _ = case closeCoValHasTy iccv d of {}
sizeOrdAppStep _ _ _ _ _ scCtx (ECon d _ ts _ _ _ _) _ (VCon _) TyCon{} _ = absurdConSpine (tConSpineConApp d ts)
sizeOrdAppStep sig rt g ws lr scCtx (ECastR v rco) ev (VCastR crv) (TyCastR dv drco _) dev =
    sizeOrdAppCastRStep sig rt g ws lr scCtx v rco ev crv dv drco (sizeOrdHasPredOpen scCtx dev)

-- | Size-order application of a representational-cast value.
sizeOrdAppCastRStep ::
    forall u1 p r.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (v :: Expr) (rco :: RCo) (ev :: SizeOrdEv) ->
    CastRValue sig g v rco ->
    HasType sig g v u1 ->
    RCoHas sig g rco u1 (TSizeArr p r) ->
    IsSizeOrdPred p ->
    ProgressIn sig g (ESizeOrdApp (ECastR v rco) ev)
sizeOrdAppCastRStep sig rt g ws lr scCtx v rco ev (CRVLam LVSizeOrdLam) (TySizeOrdLam sp _ _ _ _) drco tp = case sp of
    ISOPLt -> case tp of
        ISOPLt -> case rOpenSizeArrLtSortEq sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco of
            Refl ->
                NextIn
                    (ECastR (ESizeOrdApp v (SOrdCast ev (CoSizeOrdL (CoSym (CoSizeArrDom rco))) (CoSizeOrdR (CoSym (CoSizeArrDom rco))))) (RCoSizeArrCod rco))
                    (SPushRSizeOrdAppLt drco)
        ISOPLe -> rOpenSizeArrLtNotLe sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
    ISOPLe -> case tp of
        ISOPLt -> rOpenSizeArrLtNotLe sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym drco)
        ISOPLe -> case rOpenSizeArrLeSortEq sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco of
            Refl ->
                NextIn
                    (ECastR (ESizeOrdApp v (SOrdCast ev (CoSizeOrdL (CoSym (CoSizeArrDom rco))) (CoSizeOrdR (CoSym (CoSizeArrDom rco))))) (RCoSizeArrCod rco))
                    (SPushRSizeOrdAppLe drco)
sizeOrdAppCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVSizeSubLam) TySizeSubLam{} drco tp = case tp of
    ISOPLt -> rOpenSizeArrLtNotSub sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym drco)
    ISOPLe -> rOpenSizeArrLeNotSub sig rt g (RCoSym rco) ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) (RCSym drco)
sizeOrdAppCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVLam) TyLam{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHSizeArr Refl
sizeOrdAppCastRStep sig rt g ws lr scCtx (ELamR tm vis mp a body) rco _ (CRVLam LVLamR) dt drco _ = case retainedLambdaHeadIn sig g tm vis mp a body dt of
    OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHSizeArr Refl
    RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHPi RNHSizeArr Refl
sizeOrdAppCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVTLam) TyTLam{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHAll RNHSizeArr Refl
sizeOrdAppCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVCoLam) TyCoLam{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHCoArr RNHSizeArr Refl
sizeOrdAppCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVCoLamR) TyCoLamR{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHCoArrR RNHSizeArr Refl
sizeOrdAppCastRStep sig rt g ws lr scCtx _ rco _ CRVMatch TyMatch drco _ = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHMatch RNHSizeArr Refl
sizeOrdAppCastRStep sig rt g ws lr scCtx _ rco _ CRVMultOne TyMultOne drco _ = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHMult RNHSizeArr Refl
sizeOrdAppCastRStep sig rt g ws lr scCtx _ rco _ CRVMultMany TyMultMany drco _ = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHMult RNHSizeArr Refl
sizeOrdAppCastRStep sig rt g ws lr scCtx _ rco _ CRVMultMul TyMultMul{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHMult RNHSizeArr Refl
sizeOrdAppCastRStep sig rt g ws lr scCtx _ rco _ CRVSize0 TySize0 drco _ = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHSizeArr Refl
sizeOrdAppCastRStep sig rt g ws lr scCtx _ rco _ CRVSizeUp TySizeUp{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHSizeArr Refl
sizeOrdAppCastRStep sig rt g ws lr scCtx _ rco _ CRVSizeMax TySizeMax{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHSizeArr Refl
sizeOrdAppCastRStep sig rt g ws lr scCtx _ rco _ CRVSizeFin TySizeFin{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExtSize RNHSizeArr Refl
sizeOrdAppCastRStep sig rt g ws lr scCtx _ rco _ CRVSizeInfty TySizeInfty drco _ = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExtSize RNHSizeArr Refl
sizeOrdAppCastRStep sig rt g ws lr scCtx _ rco _ CRVDelay TyDelay{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHSizeArr Refl
sizeOrdAppCastRStep sig rt g ws lr scCtx _ rco _ CRVSolo TySolo{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSolo RNHSizeArr Refl
sizeOrdAppCastRStep sig rt g ws lr scCtx _ rco _ CRVUTuple TyUTuple{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHUTuple RNHSizeArr Refl
sizeOrdAppCastRStep sig rt g ws lr scCtx _ rco _ CRVUSum TyUSum{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHUSum RNHSizeArr Refl
sizeOrdAppCastRStep sig rt g ws lr scCtx _ rco _ CRVLit TyLit drco _ = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHPrim RNHSizeArr Refl
sizeOrdAppCastRStep sig rt g ws lr scCtx _ rco _ (CRVPack _) TyPack{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExists RNHSizeArr Refl
sizeOrdAppCastRStep sig rt g ws lr scCtx _ rco _ (CRVSubMult eq _) (TySubMult _ dsc) drco _ = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHSizeArr Refl
    SMArr{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHSizeArr Refl
    SMAll{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHAll RNHSizeArr Refl
    SMPi{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHPi RNHSizeArr Refl
sizeOrdAppCastRStep sig rt g ws lr scCtx _ rco _ (CRVCoerceSize eq _) (TyCoerceSize _ dsc) drco _ = case dsc of
    SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
    SSubFun{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHSizeArr Refl
    SSubDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHSizeArr Refl
sizeOrdAppCastRStep sig rt g ws lr scCtx _ rco _ (CRVCloseCo iccv _) (TyCloseCo _ _) drco _ = case iccv of
    ICCVDelay -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHSizeArr Refl
    ICCVArr -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHSizeArr Refl
sizeOrdAppCastRStep sig rt g ws lr scCtx (ECon d _ ts _ _ _ _) rco _ (CRVNew _ _ _ _) (TyCon l _ _ _) drco _ =
    rOpenDataNotRigid sig rt g rco d ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHSizeArr
sizeOrdAppCastRStep sig rt g ws lr scCtx (ECon d _ ts _ _ _ _) rco _ (CRVCast _ _ _) (TyCon l _ _ _) drco _ =
    rOpenDataNotRigid sig rt g rco d ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHSizeArr

-- | Canonical forms at a size-subtyping qualified function type.
sizeSubAppStep ::
    forall a b r.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (f :: Expr) (sc :: SizeSubEv) ->
    Value sig g f ->
    HasType sig g f (TSizeArr (TSizeSub a b) r) ->
    ProgressIn sig g (ESizeSubApp f sc)
sizeSubAppStep _ _ _ _ _ scCtx (ESizeSubLam _ _ body) sc VSizeSubLam _ = NextIn (substE Zero (sizeSubRepl sc) body) SSizeSubBeta
sizeSubAppStep _ _ _ _ _ scCtx _ _ VSizeOrdLam (TySizeOrdLam sp _ _ _ _) = case sp of {}
sizeSubAppStep _ _ _ _ _ scCtx _ _ VLam d = case d of {}
sizeSubAppStep sig _ g _ _ _ (ELamR tm vis mp a body) _ VLamR d = case retainedLambdaHeadIn sig g tm vis mp a body d of {}
sizeSubAppStep _ _ _ _ _ scCtx _ _ VTLam d = case d of {}
sizeSubAppStep _ _ _ _ _ scCtx _ _ VCoLam d = case d of {}
sizeSubAppStep _ _ _ _ _ scCtx _ _ VCoLamR d = case d of {}
sizeSubAppStep _ _ _ _ _ scCtx _ _ VDelay d = case d of {}
sizeSubAppStep _ _ _ _ _ scCtx _ _ VMatch d = case d of {}
sizeSubAppStep _ _ _ _ _ scCtx _ _ VMultOne d = case d of {}
sizeSubAppStep _ _ _ _ _ scCtx _ _ VMultMany d = case d of {}
sizeSubAppStep _ _ _ _ _ scCtx _ _ VMultMul d = case d of {}
sizeSubAppStep _ _ _ _ _ scCtx _ _ VSize0 d = case d of {}
sizeSubAppStep _ _ _ _ _ scCtx _ _ VSizeUp d = case d of {}
sizeSubAppStep _ _ _ _ _ scCtx _ _ VSizeMax d = case d of {}
sizeSubAppStep _ _ _ _ _ scCtx _ _ VSizeFin d = case d of {}
sizeSubAppStep _ _ _ _ _ scCtx _ _ VSizeInfty d = case d of {}
sizeSubAppStep _ _ _ _ _ scCtx _ _ VLit d = case d of {}
sizeSubAppStep _ _ _ _ _ scCtx _ _ VSolo d = case d of {}
sizeSubAppStep _ _ _ _ _ scCtx _ _ VUTuple d = case d of {}
sizeSubAppStep _ _ _ _ _ scCtx _ _ VUSum d = case d of {}
sizeSubAppStep _ _ _ _ _ scCtx _ _ (VPack _) d = case d of {}
sizeSubAppStep _ _ _ _ _ scCtx _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
sizeSubAppStep _ _ _ _ _ scCtx _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
sizeSubAppStep _ _ _ _ _ _ _ _ (VCloseCo iccv _) d@TyCloseCo{} = case closeCoValHasTy iccv d of {}
sizeSubAppStep _ _ _ _ _ scCtx (ECon d _ ts _ _ _ _) _ (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
sizeSubAppStep sig rt g ws lr scCtx (ECastR v rco) sc (VCastR crv) (TyCastR dv drco _) =
    sizeSubAppCastRStep sig rt g ws lr scCtx v rco sc crv dv drco

-- | Size-subtyping application of a representational-cast value.
sizeSubAppCastRStep ::
    forall u1 a b r.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (v :: Expr) (rco :: RCo) (sc :: SizeSubEv) ->
    CastRValue sig g v rco ->
    HasType sig g v u1 ->
    RCoHas sig g rco u1 (TSizeArr (TSizeSub a b) r) ->
    ProgressIn sig g (ESizeSubApp (ECastR v rco) sc)
sizeSubAppCastRStep _ _ _ _ _ scCtx v rco sc (CRVLam LVSizeSubLam) TySizeSubLam{} drco =
    NextIn
        (ECastR (ESizeSubApp v (SubCast sc (CoSym (CoSizeArrDom rco)))) (RCoSizeArrCod rco))
        (SPushRSizeSubApp drco)
sizeSubAppCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVSizeOrdLam) (TySizeOrdLam sp _ _ _ _) drco = case sp of
    ISOPLt -> rOpenSizeArrLtNotSub sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
    ISOPLe -> rOpenSizeArrLeNotSub sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
sizeSubAppCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVLam) TyLam{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHSizeArr Refl
sizeSubAppCastRStep sig rt g ws lr scCtx (ELamR tm vis mp a body) rco _ (CRVLam LVLamR) dt drco = case retainedLambdaHeadIn sig g tm vis mp a body dt of
    OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHSizeArr Refl
    RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHPi RNHSizeArr Refl
sizeSubAppCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVTLam) TyTLam{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHAll RNHSizeArr Refl
sizeSubAppCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVCoLam) TyCoLam{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHCoArr RNHSizeArr Refl
sizeSubAppCastRStep sig rt g ws lr scCtx _ rco _ (CRVLam LVCoLamR) TyCoLamR{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHCoArrR RNHSizeArr Refl
sizeSubAppCastRStep sig rt g ws lr scCtx _ rco _ CRVMatch TyMatch drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHMatch RNHSizeArr Refl
sizeSubAppCastRStep sig rt g ws lr scCtx _ rco _ CRVMultOne TyMultOne drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHMult RNHSizeArr Refl
sizeSubAppCastRStep sig rt g ws lr scCtx _ rco _ CRVMultMany TyMultMany drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHMult RNHSizeArr Refl
sizeSubAppCastRStep sig rt g ws lr scCtx _ rco _ CRVMultMul TyMultMul{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHMult RNHSizeArr Refl
sizeSubAppCastRStep sig rt g ws lr scCtx _ rco _ CRVSize0 TySize0 drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHSizeArr Refl
sizeSubAppCastRStep sig rt g ws lr scCtx _ rco _ CRVSizeUp TySizeUp{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHSizeArr Refl
sizeSubAppCastRStep sig rt g ws lr scCtx _ rco _ CRVSizeMax TySizeMax{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHSizeArr Refl
sizeSubAppCastRStep sig rt g ws lr scCtx _ rco _ CRVSizeFin TySizeFin{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExtSize RNHSizeArr Refl
sizeSubAppCastRStep sig rt g ws lr scCtx _ rco _ CRVSizeInfty TySizeInfty drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExtSize RNHSizeArr Refl
sizeSubAppCastRStep sig rt g ws lr scCtx _ rco _ CRVDelay TyDelay{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHSizeArr Refl
sizeSubAppCastRStep sig rt g ws lr scCtx _ rco _ CRVSolo TySolo{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSolo RNHSizeArr Refl
sizeSubAppCastRStep sig rt g ws lr scCtx _ rco _ CRVUTuple TyUTuple{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHUTuple RNHSizeArr Refl
sizeSubAppCastRStep sig rt g ws lr scCtx _ rco _ CRVUSum TyUSum{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHUSum RNHSizeArr Refl
sizeSubAppCastRStep sig rt g ws lr scCtx _ rco _ CRVLit TyLit drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHPrim RNHSizeArr Refl
sizeSubAppCastRStep sig rt g ws lr scCtx _ rco _ (CRVPack _) TyPack{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExists RNHSizeArr Refl
sizeSubAppCastRStep sig rt g ws lr scCtx _ rco _ (CRVSubMult eq _) (TySubMult _ dsc) drco = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHSizeArr Refl
    SMArr{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHSizeArr Refl
    SMAll{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHAll RNHSizeArr Refl
    SMPi{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHPi RNHSizeArr Refl
sizeSubAppCastRStep sig rt g ws lr scCtx _ rco _ (CRVCoerceSize eq _) (TyCoerceSize _ dsc) drco = case dsc of
    SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
    SSubFun{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHSizeArr Refl
    SSubDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHSizeArr Refl
sizeSubAppCastRStep sig rt g ws lr scCtx _ rco _ (CRVCloseCo iccv _) (TyCloseCo _ _) drco = case iccv of
    ICCVDelay -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHSizeArr Refl
    ICCVArr -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHSizeArr Refl
sizeSubAppCastRStep sig rt g ws lr scCtx (ECon d _ ts _ _ _ _) rco _ (CRVNew _ _ _ _) (TyCon l _ _ _) drco =
    rOpenDataNotRigid sig rt g rco d ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHSizeArr
sizeSubAppCastRStep sig rt g ws lr scCtx (ECon d _ ts _ _ _ _) rco _ (CRVCast _ _ _) (TyCon l _ _ _) drco =
    rOpenDataNotRigid sig rt g rco d ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHSizeArr

-- | Canonical forms at a delayed computation type.
forceStep ::
    forall s mf i f.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (j :: Ty) (ev :: SizeOrdEv) (d0 :: Expr) ->
    Value sig g d0 ->
    HasType sig g d0 (TDelayed s mf i f) ->
    ProgressIn sig g (EForce j ev d0)
forceStep _ _ _ _ _ scCtx j ev (EDelay _ _ _ body) VDelay _ = NextIn (ESizeOrdApp (ETApp body j) ev) SForceBeta
forceStep _ _ _ _ _ scCtx j ev (ECoerceSize v sc) (VCoerceSize eq vv) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
    SSubDelay{} -> case sc of
        SubDelay s _ _ _ _ le pw -> NextIn (ECoerceSize (EForce j (SOrdTransLtLe s ev le) v) (instSizeSubDelay pw j ev)) (SForceSubDelay vv)
forceStep _ _ _ _ _ _ j _ (ECloseCo _ v) (VCloseCo iccv vv) d@TyCloseCo{} = case closeCoValHasTy iccv d of
    CCVTDelay -> case iccv of
        ICCVDelay -> NextIn (EForce j (SOrdFinLt (SOrdUpLt j)) (substE Zero (typeRepl (TSizeUp j)) v)) (SForceCloseCo vv)
forceStep _ _ _ _ _ scCtx _ _ _ VLam d = case d of {}
forceStep sig _ g _ _ _ _ _ (ELamR tm vis mp a body) VLamR d = case retainedLambdaHeadIn sig g tm vis mp a body d of {}
forceStep _ _ _ _ _ scCtx _ _ _ VTLam d = case d of {}
forceStep _ _ _ _ _ scCtx _ _ _ VCoLam d = case d of {}
forceStep _ _ _ _ _ scCtx _ _ _ VCoLamR d = case d of {}
forceStep _ _ _ _ _ scCtx _ _ _ VSizeOrdLam d = case d of {}
forceStep _ _ _ _ _ scCtx _ _ _ VSizeSubLam d = case d of {}
forceStep _ _ _ _ _ scCtx _ _ _ VMatch d = case d of {}
forceStep _ _ _ _ _ scCtx _ _ _ VMultOne d = case d of {}
forceStep _ _ _ _ _ scCtx _ _ _ VMultMany d = case d of {}
forceStep _ _ _ _ _ scCtx _ _ _ VMultMul d = case d of {}
forceStep _ _ _ _ _ scCtx _ _ _ VSize0 d = case d of {}
forceStep _ _ _ _ _ scCtx _ _ _ VSizeUp d = case d of {}
forceStep _ _ _ _ _ scCtx _ _ _ VSizeMax d = case d of {}
forceStep _ _ _ _ _ scCtx _ _ _ VSizeFin d = case d of {}
forceStep _ _ _ _ _ scCtx _ _ _ VSizeInfty d = case d of {}
forceStep _ _ _ _ _ scCtx _ _ _ VLit d = case d of {}
forceStep _ _ _ _ _ scCtx _ _ _ VSolo d = case d of {}
forceStep _ _ _ _ _ scCtx _ _ _ VUTuple d = case d of {}
forceStep _ _ _ _ _ scCtx _ _ _ VUSum d = case d of {}
forceStep _ _ _ _ _ scCtx _ _ _ (VPack _) d = case d of {}
forceStep _ _ _ _ _ scCtx _ _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
forceStep _ _ _ _ _ scCtx _ _ (ECon d _ ts _ _ _ _) (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
forceStep sig rt g ws lr scCtx j ev (ECastR v rco) (VCastR crv) (TyCastR dv drco _) =
    forceCastRStep sig rt g ws lr scCtx j ev v rco crv dv drco

-- | Forcing a representational-cast value at a delayed type.
forceCastRStep ::
    forall u1 s mf i f.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (j :: Ty) (ev :: SizeOrdEv) (v :: Expr) (rco :: RCo) ->
    CastRValue sig g v rco ->
    HasType sig g v u1 ->
    RCoHas sig g rco u1 (TDelayed s mf i f) ->
    ProgressIn sig g (EForce j ev (ECastR v rco))
forceCastRStep sig rt g ws lr scCtx j ev v rco CRVDelay TyDelay{} drco =
    case rOpenDelayedSortEq sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco of
        Refl ->
            NextIn
                (ECastR (EForce j (SOrdCast ev (CoRefl j) (CoSym (CoDelayedSize rco))) v) (RCoApp (RCoSub (CoDelayedFn rco)) (CoRefl j)))
                (SPushRForce DVDelay drco)
forceCastRStep sig rt g ws lr scCtx j ev v rco (CRVCoerceSize eq vv) (TyCoerceSize _ dsc) drco = case dsc of
    SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
    SSubFun{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHDelayed Refl
    SSubDelay{} -> case rOpenDelayedSortEq sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco of
        Refl ->
            NextIn
                (ECastR (EForce j (SOrdCast ev (CoRefl j) (CoSym (CoDelayedSize rco))) v) (RCoApp (RCoSub (CoDelayedFn rco)) (CoRefl j)))
                (SPushRForce (DVCoerceDelay vv) drco)
forceCastRStep sig rt g ws lr scCtx j ev v rco (CRVCloseCo iccv vv) (TyCloseCo _ _) drco = case iccv of
    ICCVDelay -> case rOpenDelayedSortEq sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco of
        Refl ->
            NextIn
                (ECastR (EForce j (SOrdCast ev (CoRefl j) (CoSym (CoDelayedSize rco))) v) (RCoApp (RCoSub (CoDelayedFn rco)) (CoRefl j)))
                (SPushRForce (DVCloseCoDelay vv) drco)
    ICCVArr -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHDelayed Refl
forceCastRStep sig rt g ws lr scCtx _ _ _ rco (CRVLam LVLam) TyLam{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHDelayed Refl
forceCastRStep sig rt g ws lr scCtx _ _ (ELamR tm vis mp a body) rco (CRVLam LVLamR) dt drco = case retainedLambdaHeadIn sig g tm vis mp a body dt of
    OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHDelayed Refl
    RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHPi RNHDelayed Refl
forceCastRStep sig rt g ws lr scCtx _ _ _ rco (CRVLam LVTLam) TyTLam{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHAll RNHDelayed Refl
forceCastRStep sig rt g ws lr scCtx _ _ _ rco (CRVLam LVCoLam) TyCoLam{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHCoArr RNHDelayed Refl
forceCastRStep sig rt g ws lr scCtx _ _ _ rco (CRVLam LVCoLamR) TyCoLamR{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHCoArrR RNHDelayed Refl
forceCastRStep sig rt g ws lr scCtx _ _ _ rco (CRVLam LVSizeOrdLam) TySizeOrdLam{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSizeArr RNHDelayed Refl
forceCastRStep sig rt g ws lr scCtx _ _ _ rco (CRVLam LVSizeSubLam) TySizeSubLam{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSizeArr RNHDelayed Refl
forceCastRStep sig rt g ws lr scCtx _ _ _ rco CRVMatch TyMatch drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHMatch RNHDelayed Refl
forceCastRStep sig rt g ws lr scCtx _ _ _ rco CRVMultOne TyMultOne drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHMult RNHDelayed Refl
forceCastRStep sig rt g ws lr scCtx _ _ _ rco CRVMultMany TyMultMany drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHMult RNHDelayed Refl
forceCastRStep sig rt g ws lr scCtx _ _ _ rco CRVMultMul TyMultMul{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHMult RNHDelayed Refl
forceCastRStep sig rt g ws lr scCtx _ _ _ rco CRVSize0 TySize0 drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHDelayed Refl
forceCastRStep sig rt g ws lr scCtx _ _ _ rco CRVSizeUp TySizeUp{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHDelayed Refl
forceCastRStep sig rt g ws lr scCtx _ _ _ rco CRVSizeMax TySizeMax{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHDelayed Refl
forceCastRStep sig rt g ws lr scCtx _ _ _ rco CRVSizeFin TySizeFin{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExtSize RNHDelayed Refl
forceCastRStep sig rt g ws lr scCtx _ _ _ rco CRVSizeInfty TySizeInfty drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExtSize RNHDelayed Refl
forceCastRStep sig rt g ws lr scCtx _ _ _ rco CRVSolo TySolo{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSolo RNHDelayed Refl
forceCastRStep sig rt g ws lr scCtx _ _ _ rco CRVUTuple TyUTuple{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHUTuple RNHDelayed Refl
forceCastRStep sig rt g ws lr scCtx _ _ _ rco CRVUSum TyUSum{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHUSum RNHDelayed Refl
forceCastRStep sig rt g ws lr scCtx _ _ _ rco CRVLit TyLit drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHPrim RNHDelayed Refl
forceCastRStep sig rt g ws lr scCtx _ _ _ rco (CRVPack _) TyPack{} drco = rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExists RNHDelayed Refl
forceCastRStep sig rt g ws lr scCtx _ _ _ rco (CRVSubMult eq _) (TySubMult _ dsc) drco = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHDelayed Refl
    SMArr{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHDelayed Refl
    SMAll{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHAll RNHDelayed Refl
    SMPi{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHPi RNHDelayed Refl
forceCastRStep sig rt g ws lr scCtx _ _ (ECon d _ ts _ _ _ _) rco (CRVNew _ _ _ _) (TyCon l _ _ _) drco =
    rOpenDataNotRigid sig rt g rco d ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHDelayed
forceCastRStep sig rt g ws lr scCtx _ _ (ECon d _ ts _ _ _ _) rco (CRVCast _ _ _) (TyCon l _ _ _) drco =
    rOpenDataNotRigid sig rt g rco d ts ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHDelayed

-- | Push a covariant polarized size cast into a datatype constructor value.
coerceSizeConStepCov ::
    forall ks cs.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (s :: SizeSort) (d :: Nat) (pre :: List Ty) (post :: List Ty) (i :: Ty) (j :: Ty) (ev :: SizeOrdEv) (e :: Expr) ->
    Value sig g e ->
    HasType sig g e (tConApp d (appendTys pre (i : post))) ->
    Lookup sig d (MkDecl ks cs) ->
    ProgressIn sig g (ECoerceSize e (SubCov s d pre post i j ev))
coerceSizeConStepCov sig _ _ _ _ _ _ d pre post i j ev (ECon d' c ts' ord xs kos es) (VCon ready) (TyCon l' lc _ _) ld =
    case tConSpineConApp d (appendTys pre (i : post)) of
        Refl -> case tConSpineConApp d' ts' of
            Refl -> case lookupAlgUnique (LookupAlg ld AlgInd) l' of
                AlgEq Refl Refl -> case lookupVal sig ld of
                    Is (MkDecl _ cs) -> case lookupVal cs lc of
                        Is (MkCon slots) ->
                            NextIn
                                ( ECon
                                    d
                                    c
                                    (appendTys pre (j : post))
                                    ord
                                    xs
                                    (pushSizeSubKos VarCov (lenTys post) (tyArgs (revTys (appendTys pre (i : post)))) (tyArgs (revTys (appendTys pre (j : post)))) ev slots xs kos es)
                                    (pushSizeSubEs sig VarCov (lenTys post) (tyArgs (revTys (appendTys pre (i : post)))) (tyArgs (revTys (appendTys pre (j : post)))) ev slots xs kos es)
                                )
                                (SCoerceSizeConCov ready ld lc)
coerceSizeConStepCov sig rt g ws lr scCtx _ d pre post i _ _ (ECastR v rco) (VCastR crv) (TyCastR dv drco _) ld =
    case rcoEnds sig g rco drco of
        Is2 u1 _ -> castRNotData sig rt g ws lr scCtx v rco u1 d (appendTys pre (i : post)) crv dv drco (LookupAlg ld AlgInd)
coerceSizeConStepCov _ _ _ _ _ _ _ d pre post i _ _ _ (VPack _) TyPack{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov _ _ _ _ _ _ _ d pre post i _ _ _ VMatch TyMatch _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov _ _ _ _ _ _ _ d pre post i _ _ _ VMultOne TyMultOne _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov _ _ _ _ _ _ _ d pre post i _ _ _ VMultMany TyMultMany _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov _ _ _ _ _ _ _ d pre post i _ _ _ VMultMul TyMultMul{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov _ _ _ _ _ _ _ d pre post i _ _ _ VSize0 TySize0 _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov _ _ _ _ _ _ _ d pre post i _ _ _ VSizeUp TySizeUp{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov _ _ _ _ _ _ _ d pre post i _ _ _ VSizeMax TySizeMax{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov _ _ _ _ _ _ _ d pre post i _ _ _ VSizeFin TySizeFin{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov _ _ _ _ _ _ _ d pre post i _ _ _ VSizeInfty TySizeInfty _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov _ _ _ _ _ _ _ d pre post i _ _ _ VSizeOrdLam TySizeOrdLam{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov _ _ _ _ _ _ _ d pre post i _ _ _ VSizeSubLam TySizeSubLam{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov _ _ _ _ _ _ _ d pre post i _ _ _ VDelay TyDelay{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov _ _ _ _ _ scCtx _ d pre post i _ _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) _ = case dsc of
    SSubVarEv l0 -> sizeOnlyNoSizeSub scCtx l0
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
    SSubFun{} -> absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
    SSubDelay{} -> absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov _ _ _ _ _ _ _ d pre post i _ _ _ (VCloseCo iccv _) (TyCloseCo _ _) _ = case iccv of
    ICCVDelay -> absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
    ICCVArr -> absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov _ _ _ _ _ _ _ d pre post i _ _ _ VLit TyLit _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov _ _ _ _ _ _ _ d pre post i _ _ _ VSolo TySolo{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov _ _ _ _ _ _ _ d pre post i _ _ _ VUTuple TyUTuple{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov _ _ _ _ _ _ _ d pre post i _ _ _ VUSum TyUSum{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov _ _ _ _ _ _ _ d pre post i _ _ _ (VSubMult eq _) (TySubMult _ dsc) _ = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
    SMArr{} -> absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
    SMAll{} -> absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
    SMPi{} -> absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov _ _ _ _ _ _ _ d pre post i _ _ _ VLam TyLam{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov sig _ g _ _ _ _ d pre post i _ _ (ELamR tm vis mp a body) VLamR dt _ = case retainedLambdaHeadIn sig g tm vis mp a body dt of
    OrdinaryArrow -> absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
    RetainedArrow -> absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov _ _ _ _ _ _ _ d pre post i _ _ _ VTLam TyTLam{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov _ _ _ _ _ _ _ d pre post i _ _ _ VCoLam TyCoLam{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepCov _ _ _ _ _ _ _ d pre post i _ _ _ VCoLamR TyCoLamR{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))

-- | Push a contravariant polarized size cast into a codata constructor value.
coerceSizeConStepContra ::
    forall ks cs.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (s :: SizeSort) (d :: Nat) (pre :: List Ty) (post :: List Ty) (i :: Ty) (j :: Ty) (ev :: SizeOrdEv) (e :: Expr) ->
    Value sig g e ->
    HasType sig g e (tConApp d (appendTys pre (i : post))) ->
    Lookup sig d (MkCoDecl ks cs) ->
    ProgressIn sig g (ECoerceSize e (SubContra s d pre post i j ev))
coerceSizeConStepContra sig _ _ _ _ _ _ d pre post i j ev (ECon d' c ts' ord xs kos es) (VCon ready) (TyCon l' lc _ _) ld =
    case tConSpineConApp d (appendTys pre (i : post)) of
        Refl -> case tConSpineConApp d' ts' of
            Refl -> case lookupAlgUnique (LookupAlg ld AlgCo) l' of
                AlgEq Refl Refl -> case lookupVal sig ld of
                    Is (MkCoDecl _ cs) -> case lookupVal cs lc of
                        Is (MkCon slots) ->
                            NextIn
                                ( ECon
                                    d
                                    c
                                    (appendTys pre (j : post))
                                    ord
                                    xs
                                    (pushSizeSubKos VarContra (lenTys post) (tyArgs (revTys (appendTys pre (i : post)))) (tyArgs (revTys (appendTys pre (j : post)))) ev slots xs kos es)
                                    (pushSizeSubEs sig VarContra (lenTys post) (tyArgs (revTys (appendTys pre (i : post)))) (tyArgs (revTys (appendTys pre (j : post)))) ev slots xs kos es)
                                )
                                (SCoerceSizeConContra ready ld lc)
coerceSizeConStepContra sig rt g ws lr scCtx _ d pre post i _ _ (ECastR v rco) (VCastR crv) (TyCastR dv drco _) ld =
    case rcoEnds sig g rco drco of
        Is2 u1 _ -> castRNotData sig rt g ws lr scCtx v rco u1 d (appendTys pre (i : post)) crv dv drco (LookupAlg ld AlgCo)
coerceSizeConStepContra _ _ _ _ _ _ _ d pre post i _ _ _ (VPack _) TyPack{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra _ _ _ _ _ _ _ d pre post i _ _ _ VMatch TyMatch _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra _ _ _ _ _ _ _ d pre post i _ _ _ VMultOne TyMultOne _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra _ _ _ _ _ _ _ d pre post i _ _ _ VMultMany TyMultMany _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra _ _ _ _ _ _ _ d pre post i _ _ _ VMultMul TyMultMul{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra _ _ _ _ _ _ _ d pre post i _ _ _ VSize0 TySize0 _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra _ _ _ _ _ _ _ d pre post i _ _ _ VSizeUp TySizeUp{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra _ _ _ _ _ _ _ d pre post i _ _ _ VSizeMax TySizeMax{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra _ _ _ _ _ _ _ d pre post i _ _ _ VSizeFin TySizeFin{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra _ _ _ _ _ _ _ d pre post i _ _ _ VSizeInfty TySizeInfty _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra _ _ _ _ _ _ _ d pre post i _ _ _ VSizeOrdLam TySizeOrdLam{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra _ _ _ _ _ _ _ d pre post i _ _ _ VSizeSubLam TySizeSubLam{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra _ _ _ _ _ _ _ d pre post i _ _ _ VDelay TyDelay{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra _ _ _ _ _ scCtx _ d pre post i _ _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) _ = case dsc of
    SSubVarEv l0 -> sizeOnlyNoSizeSub scCtx l0
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
    SSubFun{} -> absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
    SSubDelay{} -> absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra _ _ _ _ _ _ _ d pre post i _ _ _ (VCloseCo iccv _) (TyCloseCo _ _) _ = case iccv of
    ICCVDelay -> absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
    ICCVArr -> absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra _ _ _ _ _ _ _ d pre post i _ _ _ VLit TyLit _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra _ _ _ _ _ _ _ d pre post i _ _ _ VSolo TySolo{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra _ _ _ _ _ _ _ d pre post i _ _ _ VUTuple TyUTuple{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra _ _ _ _ _ _ _ d pre post i _ _ _ VUSum TyUSum{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra _ _ _ _ _ _ _ d pre post i _ _ _ (VSubMult eq _) (TySubMult _ dsc) _ = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
    SMArr{} -> absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
    SMAll{} -> absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
    SMPi{} -> absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra _ _ _ _ _ _ _ d pre post i _ _ _ VLam TyLam{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra sig _ g _ _ _ _ d pre post i _ _ (ELamR tm vis mp a body) VLamR dt _ = case retainedLambdaHeadIn sig g tm vis mp a body dt of
    OrdinaryArrow -> absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
    RetainedArrow -> absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra _ _ _ _ _ _ _ d pre post i _ _ _ VTLam TyTLam{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra _ _ _ _ _ _ _ d pre post i _ _ _ VCoLam TyCoLam{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))
coerceSizeConStepContra _ _ _ _ _ _ _ d pre post i _ _ _ VCoLamR TyCoLamR{} _ = absurdConSpine (tConSpineConApp d (appendTys pre (i : post)))

-- | Selected constructor closing plan paired with its lookup witness.
data PickedCloseCoPlan sig g slots x pre post plans c where
    PickedCloseCoFresh ::
        Lookup plans c (allFreshPlan slots) ->
        PickedCloseCoPlan sig g slots x pre post plans c
    PickedCloseCoFields ::
        foreach (plan :: List CloseCoSlot) ->
        Lookup plans c plan ->
        CloseCoSlotsOk sig g Zero x pre post slots plan ->
        PickedCloseCoPlan sig g slots x pre post plans c

-- | Look up constructor @c@ in a 'CloseCoConsOk' derivation.
pickCloseCoPlan ::
    forall sig g x pre post cs slots c.
    foreach (plans :: List (List CloseCoSlot)) ->
    CloseCoConsOk sig g x pre post cs plans ->
    Lookup cs c (MkCon slots) ->
    PickedCloseCoPlan sig g slots x pre post plans c
pickCloseCoPlan [] CCCNil lc = case lc of {}
pickCloseCoPlan (_ : _) (CCCConsFresh _ _) LHere = PickedCloseCoFresh LHere
pickCloseCoPlan (_ : plans) (CCCConsFresh _ rest) (LThere lc) = case pickCloseCoPlan plans rest lc of
    PickedCloseCoFresh lp -> PickedCloseCoFresh (LThere lp)
    PickedCloseCoFields plan lp ok -> PickedCloseCoFields plan (LThere lp) ok
pickCloseCoPlan (plan : _) (CCCConsFields ok _) LHere = PickedCloseCoFields plan LHere ok
pickCloseCoPlan (_ : plans) (CCCConsFields _ rest) (LThere lc) = case pickCloseCoPlan plans rest lc of
    PickedCloseCoFresh lp -> PickedCloseCoFresh (LThere lp)
    PickedCloseCoFields plan lp ok -> PickedCloseCoFields plan (LThere lp) ok

-- | An all-fresh closing plan always matches well-typed constructor arguments.
allFreshPlanMatches ::
    forall sig g env.
    foreach (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es env ->
    planMatchesArgs (allFreshPlan slots) (slotOrder slots) xs kos es :~: True
allFreshPlanMatches [] [] [] [] SlotsNil = Refl
allFreshPlanMatches (SEx (KTy KClassSort h) : slots) (_ : xs) kos es (SlotsEx _ rest) = case isLiftedTypeHead h of
    True -> allFreshPlanMatches slots xs kos es rest
    False -> allFreshPlanMatches slots xs kos es rest
allFreshPlanMatches (SEx (KTy (KClassVal _) _) : slots) (_ : xs) kos es (SlotsEx _ rest) = allFreshPlanMatches slots xs kos es rest
allFreshPlanMatches (SEx (KFun _ _ _) : slots) (_ : xs) kos es (SlotsEx _ rest) = allFreshPlanMatches slots xs kos es rest
allFreshPlanMatches (SEx (KCoFun _ _ _) : slots) (_ : xs) kos es (SlotsEx _ rest) = allFreshPlanMatches slots xs kos es rest
allFreshPlanMatches (SEq _ _ _ : slots) xs (_ : kos) es (SlotsEq _ rest) = allFreshPlanMatches slots xs kos es rest
allFreshPlanMatches (SEqR _ : slots) xs (_ : kos) es (SlotsEqR _ rest) = allFreshPlanMatches slots xs kos es rest
allFreshPlanMatches (SPrimField _ : slots) xs kos (_ : es) (SlotsPrim _ rest) = allFreshPlanMatches slots xs kos es rest
allFreshPlanMatches (SSizeOrd _ _ _ _ : slots) xs (_ : kos) es (SlotsSizeOrd _ rest) = allFreshPlanMatches slots xs kos es rest
allFreshPlanMatches (SField _ _ : slots) xs kos (_ : es) (SlotsField _ _ rest) = allFreshPlanMatches slots xs kos es rest

-- | A 'CloseCoSlotsOk' plan matches well-typed constructor arguments.
closeCoSlotsPlanMatches ::
    forall sig g g' k x pre post env.
    foreach (slots :: List Slot) (plan :: List CloseCoSlot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    CloseCoSlotsOk sig g k x pre post slots plan ->
    SlotsOk sig g' slots xs kos es env ->
    planMatchesArgs plan (slotOrder slots) xs kos es :~: True
closeCoSlotsPlanMatches [] [] [] [] [] CCSNil SlotsNil = Refl
closeCoSlotsPlanMatches (SPrimField _ : slots) (CCSlotFresh : plan) xs kos (_ : es) (CCSPrim rest) (SlotsPrim _ srest) =
    closeCoSlotsPlanMatches slots plan xs kos es rest srest
closeCoSlotsPlanMatches (SField _ _ : slots) (CCSlotFresh : plan) xs kos (_ : es) (CCSFieldFresh _ _ _ _ rest) (SlotsField _ _ srest) =
    closeCoSlotsPlanMatches slots plan xs kos es rest srest
closeCoSlotsPlanMatches (SField _ _ : slots) (CCSlotClose _ : plan) xs kos (_ : es) (CCSFieldClose _ _ _ _ _ _ rest) (SlotsField _ _ srest) =
    closeCoSlotsPlanMatches slots plan xs kos es rest srest

-- | Push 'ECloseCo' into a codata constructor value.
closeCoConStep ::
    forall ks cs.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (d :: Nat) (pre :: List Ty) (post :: List Ty) (plans :: List (List CloseCoSlot)) (body :: Expr) ->
    Value sig (EType (KVal TSize) : g) body ->
    HasType sig (EType (KVal TSize) : g) body (tConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post))) ->
    Lookup sig d (MkCoDecl ks cs) ->
    CloseCoConsOk sig g (lenTys post) pre post cs plans ->
    ProgressIn sig g (ECloseCo (CCTCon d pre post plans) body)
closeCoConStep sig _ _ _ _ _ d pre post plans (ECon d' c ts' ord xs kos es) (VCon ready) (TyCon l' lc _ slotsOk) ld consOk =
    case tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)) of
        Refl -> case tConSpineConApp d' ts' of
            Refl -> case lookupAlgUnique (LookupAlg ld AlgCo) l' of
                AlgEq Refl Refl -> case lookupVal sig ld of
                    Is (MkCoDecl _ cs) -> case lookupVal cs lc of
                        Is (MkCon slots) -> case pickCloseCoPlan plans consOk lc of
                            PickedCloseCoFresh lp ->
                                NextIn
                                    (ECon d c (appendTys pre (TSizeInfty : post)) ord (pushCloseCoXs (allFreshPlan slots) ord xs) (pushCloseCoKos (allFreshPlan slots) ord kos) (pushCloseCoEs (allFreshPlan slots) ord es))
                                    (SCloseCoCon ready lp (allFreshPlanMatches slots xs kos es slotsOk))
                            PickedCloseCoFields plan lp ok ->
                                NextIn
                                    (ECon d c (appendTys pre (TSizeInfty : post)) ord (pushCloseCoXs plan ord xs) (pushCloseCoKos plan ord kos) (pushCloseCoEs plan ord es))
                                    (SCloseCoCon ready lp (closeCoSlotsPlanMatches slots plan xs kos es ok slotsOk))
closeCoConStep sig rt g ws lr scCtx d pre post _ (ECastR v rco) (VCastR crv) (TyCastR dv drco _) ld _ =
    case rcoEnds sig (EType (kVal TSize) : g) rco drco of
        Is2 u1 _ -> castRNotData sig rt (EType (kVal TSize) : g) ws lr (SCCons scCtx) v rco u1 d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)) crv dv drco (LookupAlg ld AlgCo)
closeCoConStep _ _ _ _ _ _ d pre post _ _ (VPack _) TyPack{} _ _ = absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep _ _ _ _ _ _ d pre post _ _ VMatch TyMatch _ _ = absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep _ _ _ _ _ _ d pre post _ _ VMultOne TyMultOne _ _ = absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep _ _ _ _ _ _ d pre post _ _ VMultMany TyMultMany _ _ = absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep _ _ _ _ _ _ d pre post _ _ VMultMul TyMultMul{} _ _ = absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep _ _ _ _ _ _ d pre post _ _ VSize0 TySize0 _ _ = absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep _ _ _ _ _ _ d pre post _ _ VSizeUp TySizeUp{} _ _ = absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep _ _ _ _ _ _ d pre post _ _ VSizeMax TySizeMax{} _ _ = absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep _ _ _ _ _ _ d pre post _ _ VSizeFin TySizeFin{} _ _ = absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep _ _ _ _ _ _ d pre post _ _ VSizeInfty TySizeInfty _ _ = absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep _ _ _ _ _ _ d pre post _ _ VSizeOrdLam TySizeOrdLam{} _ _ = absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep _ _ _ _ _ _ d pre post _ _ VSizeSubLam TySizeSubLam{} _ _ = absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep _ _ _ _ _ _ d pre post _ _ VDelay TyDelay{} _ _ = absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep _ _ _ _ _ scCtx d pre post _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) _ _ = case dsc of
    SSubVarEv l0 -> sizeOnlyNoSizeSub (SCCons scCtx) l0
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
    SSubFun{} -> absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
    SSubDelay{} -> absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep _ _ _ _ _ _ d pre post _ _ (VCloseCo iccv _) (TyCloseCo _ _) _ _ = case iccv of
    ICCVDelay -> absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
    ICCVArr -> absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep _ _ _ _ _ _ d pre post _ _ VLit TyLit _ _ = absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep _ _ _ _ _ _ d pre post _ _ VSolo TySolo{} _ _ = absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep _ _ _ _ _ _ d pre post _ _ VUTuple TyUTuple{} _ _ = absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep _ _ _ _ _ _ d pre post _ _ VUSum TyUSum{} _ _ = absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep _ _ _ _ _ _ d pre post _ _ (VSubMult eq _) (TySubMult _ dsc) _ _ = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
    SMArr{} -> absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
    SMAll{} -> absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
    SMPi{} -> absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep _ _ _ _ _ _ d pre post _ _ VLam TyLam{} _ _ = absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep sig _ g _ _ _ d pre post _ (ELamR tm vis mp a body) VLamR dt _ _ = case retainedLambdaHeadIn sig (EType (kVal TSize) : g) tm vis mp a body dt of
    OrdinaryArrow -> absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
    RetainedArrow -> absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep _ _ _ _ _ _ d pre post _ _ VTLam TyTLam{} _ _ = absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep _ _ _ _ _ _ d pre post _ _ VCoLam TyCoLam{} _ _ = absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
closeCoConStep _ _ _ _ _ _ d pre post _ _ VCoLamR TyCoLamR{} _ _ = absurdConSpine (tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))

-- | Canonical forms at an unboxed tuple type.
caseUTupleStep ::
    forall rs ts.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (e :: Expr) (r :: Ty) (arm :: Expr) ->
    Value sig g e ->
    HasType sig g e (TUnboxedTuple rs ts) ->
    ProgressIn sig g (ECaseUTuple e r arm)
caseUTupleStep _ _ _ _ _ _ (EUTuple _ _ es) _ arm VUTuple TyUTuple{} = NextIn (applyArgs arm es) SCaseUTuple
caseUTupleStep _ _ _ _ _ _ _ _ _ VUSum d = case d of {}
caseUTupleStep _ _ _ _ _ _ _ _ _ VLit d = case d of {}
caseUTupleStep _ _ _ _ _ _ _ _ _ VSolo d = case d of {}
caseUTupleStep _ _ _ _ _ _ _ _ _ VMatch d = case d of {}
caseUTupleStep _ _ _ _ _ _ _ _ _ VMultOne d = case d of {}
caseUTupleStep _ _ _ _ _ _ _ _ _ VMultMany d = case d of {}
caseUTupleStep _ _ _ _ _ _ _ _ _ VMultMul d = case d of {}
caseUTupleStep _ _ _ _ _ _ _ _ _ VSize0 d = case d of {}
caseUTupleStep _ _ _ _ _ _ _ _ _ VSizeUp d = case d of {}
caseUTupleStep _ _ _ _ _ _ _ _ _ VSizeMax d = case d of {}
caseUTupleStep _ _ _ _ _ _ _ _ _ VSizeFin d = case d of {}
caseUTupleStep _ _ _ _ _ _ _ _ _ VSizeInfty d = case d of {}
caseUTupleStep _ _ _ _ _ _ _ _ _ VSizeOrdLam d = case d of {}
caseUTupleStep _ _ _ _ _ _ _ _ _ VSizeSubLam d = case d of {}
caseUTupleStep _ _ _ _ _ _ _ _ _ VDelay d = case d of {}
caseUTupleStep _ _ _ _ _ scCtx _ _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
caseUTupleStep _ _ _ _ _ _ _ _ _ (VCloseCo iccv _) d@TyCloseCo{} = case closeCoValHasTy iccv d of {}
caseUTupleStep _ _ _ _ _ _ _ _ _ VLam d = case d of {}
caseUTupleStep sig _ g _ _ _ (ELamR tm vis mp a body) _ _ VLamR d = case retainedLambdaHeadIn sig g tm vis mp a body d of {}
caseUTupleStep _ _ _ _ _ _ _ _ _ VTLam d = case d of {}
caseUTupleStep _ _ _ _ _ _ _ _ _ VCoLam d = case d of {}
caseUTupleStep _ _ _ _ _ _ _ _ _ VCoLamR d = case d of {}
caseUTupleStep _ _ _ _ _ _ _ _ _ (VPack _) d = case d of {}
caseUTupleStep _ _ _ _ _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
caseUTupleStep _ _ _ _ _ _ (ECon d _ ts0 _ _ _ _) _ _ (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts0)
caseUTupleStep sig rt g ws lr scCtx (ECastR v rco) _ arm (VCastR crv) (TyCastR dv drco _) = case crv of
    CRVUTuple -> case v of
        EUTuple _ _ es -> case dv of
            TyUTuple{} ->
                let slt = rOpenUTupleSameLen sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
                 in NextIn (applyArgs arm (castUTupleElems Zero rco es)) (SCaseUTupleCast drco slt)
    CRVUSum -> case dv of TyUSum{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHUSum RNHUTuple Refl
    CRVSolo -> case dv of TySolo{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSolo RNHUTuple Refl
    CRVLit -> case dv of TyLit -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHPrim RNHUTuple Refl
    CRVMatch -> case dv of TyMatch -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHMatch RNHUTuple Refl
    CRVMultOne -> case dv of TyMultOne -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHMult RNHUTuple Refl
    CRVMultMany -> case dv of TyMultMany -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHMult RNHUTuple Refl
    CRVMultMul -> case dv of TyMultMul{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHMult RNHUTuple Refl
    CRVSize0 -> case dv of TySize0 -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHUTuple Refl
    CRVSizeUp -> case dv of TySizeUp{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHUTuple Refl
    CRVSizeMax -> case dv of TySizeMax{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHUTuple Refl
    CRVSizeFin -> case dv of TySizeFin{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExtSize RNHUTuple Refl
    CRVSizeInfty -> case dv of TySizeInfty -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExtSize RNHUTuple Refl
    CRVDelay -> case dv of TyDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHUTuple Refl
    CRVCoerceSize eq _ -> case dv of
        TyCoerceSize _ dsc -> case dsc of
            SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
            SSubRefl _ -> case eq of {}
            SSubTrans _ _ -> case eq of {}
            SSubCast{} -> case eq of {}
            SSubCov{} -> case eq of {}
            SSubContra{} -> case eq of {}
            SSubFun{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHUTuple Refl
            SSubDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHUTuple Refl
    CRVCloseCo iccv _ -> case dv of
        TyCloseCo _ _ -> case iccv of
            ICCVDelay -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHUTuple Refl
            ICCVArr -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHUTuple Refl
    CRVSubMult eq _ -> case dv of
        TySubMult _ dsc -> case dsc of
            SMRefl -> case eq of {}
            SMTrans _ _ -> case eq of {}
            SMOne{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHUTuple Refl
            SMArr{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHUTuple Refl
            SMAll{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHAll RNHUTuple Refl
            SMPi{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHPi RNHUTuple Refl
    CRVLam LVLam -> case dv of TyLam{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHUTuple Refl
    CRVLam LVLamR -> case v of
        ELamR tm vis mp a body -> case retainedLambdaHeadIn sig g tm vis mp a body dv of
            OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHUTuple Refl
            RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHPi RNHUTuple Refl
    CRVLam LVTLam -> case dv of TyTLam{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHAll RNHUTuple Refl
    CRVLam LVCoLam -> case dv of TyCoLam{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHCoArr RNHUTuple Refl
    CRVLam LVCoLamR -> case dv of TyCoLamR{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHCoArrR RNHUTuple Refl
    CRVLam LVSizeOrdLam -> case dv of TySizeOrdLam{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSizeArr RNHUTuple Refl
    CRVLam LVSizeSubLam -> case dv of TySizeSubLam{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSizeArr RNHUTuple Refl
    CRVPack _ -> case dv of TyPack{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExists RNHUTuple Refl
    CRVNew _ _ _ _ -> case v of
        ECon tc _ ts0 _ _ _ _ -> case dv of
            TyCon l _ _ _ -> rOpenDataNotRigid sig rt g rco tc ts0 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHUTuple
    CRVCast _ _ _ -> case v of
        ECon tc _ ts0 _ _ _ _ -> case dv of
            TyCon l _ _ _ -> rOpenDataNotRigid sig rt g rco tc ts0 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHUTuple

-- | Find the alternative of branch @i@ in an unboxed-sum match.
pickUSumAlt ::
    forall sig g rs ts hr r i t.
    foreach (arms :: List Expr) ->
    USumAltsOk sig g rs ts hr r arms ->
    Lookup ts i t ->
    Picked arms i
pickUSumAlt [] USumAltsNil l = case l of {}
pickUSumAlt (arm : _) (USumAltsCons _ _) LHere = Picked arm LHere
pickUSumAlt (_ : arms) (USumAltsCons _ rest) (LThere l) = case pickUSumAlt arms rest l of
    Picked arm la -> Picked arm (LThere la)

-- | Find the alternative of branch @i@ across equal-length unboxed-sum branch lists.
pickUSumAltSameLen ::
    forall sig g rs ts1 ts2 hr r i t1.
    foreach (arms :: List Expr) ->
    SameLenTys ts1 ts2 ->
    USumAltsOk sig g rs ts2 hr r arms ->
    Lookup ts1 i t1 ->
    Picked arms i
pickUSumAltSameLen [] SLTNil USumAltsNil l = case l of {}
pickUSumAltSameLen (arm : _) (SLTCons _) (USumAltsCons _ _) LHere = Picked arm LHere
pickUSumAltSameLen (_ : arms) (SLTCons slt) (USumAltsCons _ rest) (LThere l) =
    case pickUSumAltSameLen arms slt rest l of
        Picked arm la -> Picked arm (LThere la)

-- | Canonical forms at an unboxed sum type.
caseUSumStep ::
    forall rs ts hr.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    SizeOnlyCtx g ->
    foreach (e :: Expr) (r :: Ty) (arms :: List Expr) ->
    Value sig g e ->
    HasType sig g e (TUnboxedSum rs ts) ->
    USumAltsOk sig g rs ts hr r arms ->
    ProgressIn sig g (ECaseUSum e r arms)
caseUSumStep _ _ _ _ _ _ (EUSum _ _ _ v0) _ arms VUSum (TyUSum _ lt _) darms =
    case pickUSumAlt arms darms lt of
        Picked arm la -> NextIn (EApp arm v0) (SCaseUSum la)
caseUSumStep _ _ _ _ _ _ _ _ _ VUTuple d _ = case d of {}
caseUSumStep _ _ _ _ _ _ _ _ _ VLit d _ = case d of {}
caseUSumStep _ _ _ _ _ _ _ _ _ VSolo d _ = case d of {}
caseUSumStep _ _ _ _ _ _ _ _ _ VMatch d _ = case d of {}
caseUSumStep _ _ _ _ _ _ _ _ _ VMultOne d _ = case d of {}
caseUSumStep _ _ _ _ _ _ _ _ _ VMultMany d _ = case d of {}
caseUSumStep _ _ _ _ _ _ _ _ _ VMultMul d _ = case d of {}
caseUSumStep _ _ _ _ _ _ _ _ _ VSize0 d _ = case d of {}
caseUSumStep _ _ _ _ _ _ _ _ _ VSizeUp d _ = case d of {}
caseUSumStep _ _ _ _ _ _ _ _ _ VSizeMax d _ = case d of {}
caseUSumStep _ _ _ _ _ _ _ _ _ VSizeFin d _ = case d of {}
caseUSumStep _ _ _ _ _ _ _ _ _ VSizeInfty d _ = case d of {}
caseUSumStep _ _ _ _ _ _ _ _ _ VSizeOrdLam d _ = case d of {}
caseUSumStep _ _ _ _ _ _ _ _ _ VSizeSubLam d _ = case d of {}
caseUSumStep _ _ _ _ _ _ _ _ _ VDelay d _ = case d of {}
caseUSumStep _ _ _ _ _ scCtx _ _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) _ = case dsc of
    SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubCov{} -> case eq of {}
    SSubContra{} -> case eq of {}
caseUSumStep _ _ _ _ _ _ _ _ _ (VCloseCo iccv _) d@TyCloseCo{} _ = case closeCoValHasTy iccv d of {}
caseUSumStep _ _ _ _ _ _ _ _ _ VLam d _ = case d of {}
caseUSumStep sig _ g _ _ _ (ELamR tm vis mp a body) _ _ VLamR d _ = case retainedLambdaHeadIn sig g tm vis mp a body d of {}
caseUSumStep _ _ _ _ _ _ _ _ _ VTLam d _ = case d of {}
caseUSumStep _ _ _ _ _ _ _ _ _ VCoLam d _ = case d of {}
caseUSumStep _ _ _ _ _ _ _ _ _ VCoLamR d _ = case d of {}
caseUSumStep _ _ _ _ _ _ _ _ _ (VPack _) d _ = case d of {}
caseUSumStep _ _ _ _ _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) _ = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
caseUSumStep _ _ _ _ _ _ (ECon d _ ts0 _ _ _ _) _ _ (VCon _) TyCon{} _ = absurdConSpine (tConSpineConApp d ts0)
caseUSumStep sig rt g ws lr scCtx (ECastR v rco) _ arms (VCastR crv) (TyCastR dv drco _) darms = case crv of
    CRVUSum -> case v of
        EUSum _ _ i v0 -> case dv of
            TyUSum _ lt _ ->
                let slt = rOpenUSumSameLen sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco
                 in case pickUSumAltSameLen arms slt darms lt of
                        Picked arm la -> NextIn (EApp arm (ECastR v0 (RCoUSumElem i rco))) (SCaseUSumCast drco la)
    CRVUTuple -> case dv of TyUTuple{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHUTuple RNHUSum Refl
    CRVSolo -> case dv of TySolo{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSolo RNHUSum Refl
    CRVLit -> case dv of TyLit -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHPrim RNHUSum Refl
    CRVMatch -> case dv of TyMatch -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHMatch RNHUSum Refl
    CRVMultOne -> case dv of TyMultOne -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHMult RNHUSum Refl
    CRVMultMany -> case dv of TyMultMany -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHMult RNHUSum Refl
    CRVMultMul -> case dv of TyMultMul{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHMult RNHUSum Refl
    CRVSize0 -> case dv of TySize0 -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHUSum Refl
    CRVSizeUp -> case dv of TySizeUp{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHUSum Refl
    CRVSizeMax -> case dv of TySizeMax{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSize RNHUSum Refl
    CRVSizeFin -> case dv of TySizeFin{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExtSize RNHUSum Refl
    CRVSizeInfty -> case dv of TySizeInfty -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExtSize RNHUSum Refl
    CRVDelay -> case dv of TyDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHUSum Refl
    CRVCoerceSize eq _ -> case dv of
        TyCoerceSize _ dsc -> case dsc of
            SSubVarEv l -> sizeOnlyNoSizeSub scCtx l
            SSubRefl _ -> case eq of {}
            SSubTrans _ _ -> case eq of {}
            SSubCast{} -> case eq of {}
            SSubCov{} -> case eq of {}
            SSubContra{} -> case eq of {}
            SSubFun{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHUSum Refl
            SSubDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHUSum Refl
    CRVCloseCo iccv _ -> case dv of
        TyCloseCo _ _ -> case iccv of
            ICCVDelay -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHDelayed RNHUSum Refl
            ICCVArr -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHUSum Refl
    CRVSubMult eq _ -> case dv of
        TySubMult _ dsc -> case dsc of
            SMRefl -> case eq of {}
            SMTrans _ _ -> case eq of {}
            SMOne{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHUSum Refl
            SMArr{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHUSum Refl
            SMAll{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHAll RNHUSum Refl
            SMPi{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHPi RNHUSum Refl
    CRVLam LVLam -> case dv of TyLam{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHUSum Refl
    CRVLam LVLamR -> case v of
        ELamR tm vis mp a body -> case retainedLambdaHeadIn sig g tm vis mp a body dv of
            OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHArr RNHUSum Refl
            RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHPi RNHUSum Refl
    CRVLam LVTLam -> case dv of TyTLam{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHAll RNHUSum Refl
    CRVLam LVCoLam -> case dv of TyCoLam{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHCoArr RNHUSum Refl
    CRVLam LVCoLamR -> case dv of TyCoLamR{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHCoArrR RNHUSum Refl
    CRVLam LVSizeOrdLam -> case dv of TySizeOrdLam{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSizeArr RNHUSum Refl
    CRVLam LVSizeSubLam -> case dv of TySizeSubLam{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHSizeArr RNHUSum Refl
    CRVPack _ -> case dv of TyPack{} -> rOpenRigidDisjoint sig rt g rco ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) drco RNHExists RNHUSum Refl
    CRVNew _ _ _ _ -> case v of
        ECon tc _ ts0 _ _ _ _ -> case dv of
            TyCon l _ _ _ -> rOpenDataNotRigid sig rt g rco tc ts0 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHUSum
    CRVCast _ _ _ -> case v of
        ECon tc _ ts0 _ _ _ _ -> case dv of
            TyCon l _ _ _ -> rOpenDataNotRigid sig rt g rco tc ts0 ws lr (sizeOnlyWfCtx scCtx) (sizeOnlyNoCoer scCtx) l drco RNHUSum

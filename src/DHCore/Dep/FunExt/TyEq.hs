{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns -Wunused-imports -Werror #-}

{- | Stratified semantic type equality, semantic worlds, standalone Lemma K,
and full 'Apart' refutation for fragment F of function extensionality.

See Note [Stratified semantic type equality and worlds].
-}
module DHCore.Dep.FunExt.TyEq (
    -- * Type shapes and invariance
    TyShape (..),
    tyShape (..),
    tyShapeShift,
    tyShapeShiftThin,
    tyShapeReflectTyped,
    tyShapeReflectGround,
    tyShapeInstTmTyped,
    tyShapeInstTmGround,
    tyShapeSubstCoer,
    tyShapeInstCo,

    -- * Leaf equality
    KindAgree (..),
    kindAgreeRefl,
    kindAgreeSym,
    kindAgreeTrans,
    kindAgreeWk,
    kindAgreeStrengthen,
    LeafRel (..),
    leafRefl,
    leafSym,
    leafTrans,
    leafWk,
    leafStrengthen,
    leafToIdxEq,

    -- * Stratified semantic type equality
    TyEqLeaf (..),
    TyEqExact (..),
    TyEqApp (..),
    TyEqArr (..),
    TyEqPiL (..),
    TyEqPiP (..),
    TyEqCoArr (..),
    TyEqOther (..),
    TyEqAt,
    TyEq (..),
    tyEqReflAt,
    tyEqRefl,
    tyEqSymAt,
    tyEqSym,
    tyEqWkAt,
    tyEqWk,
    tyEqStrengthenTopAt,
    tyEqStrengthenTop,
    tyEqStrengthenWkAt,
    tyEqStrengthenWk,
    tyEqTransAt,
    tyEqTrans,

    -- * Datatype spine constructors and projections
    TyEqList (..),
    TyEq3 (..),
    tyEqConApp,
    tyEqConAppProj,
    tyEqConAppEq3,

    -- * Semantic worlds and world merging
    FunExtWorld (..),
    worldCoerCtx,
    worldWfCtx,
    worldLookupEq,
    MergedWorld (..),
    mergeWorlds,

    -- * Index-move and coercion-instance lemmas (Lemmas 4', 5, and K)
    ClosedTy (..),
    ClosedKind (..),
    idxKindFToClosed,
    closedKindActThin,
    groundValueInCoer,
    noVarZeroLiftThin,
    FKinded (..),
    fKindedToHasKind,
    tyShapeActTyThin,
    tyShapeActTyThinAt1,
    tyShapeActTyThinLoc,
    lemmaK,
    tyEqIndexMove,
    tyEqCoInstSame,
    tyEqFromJoinKinded,

    -- * Apartness refutation (all nine Apart constructors)
    tyEqRefutesApart,
) where

import DHCore.Arith (LE (..), Neq (..), invNeqSucc, leRefl, leShiftVar, leSuccR, leTrans, ltLeTrans, neqIrrefl, shiftVarLtE)
import DHCore.Dep.AppendixC.Determinacy (kindUnique)
import DHCore.Dep.Context (Insert (..), Is (..), kindOfD)
import DHCore.Dep.Erase (
    eraseE (..),
    eraseShiftTy,
    eraseTy (..),
    eraseTys (..),
    retClass (..),
 )
import DHCore.Dep.EraseCoerFree (CoerAt (..), NoVarU (..), NoVarUs (..), coerNoVarKind)
import DHCore.Dep.FunExt.ClosedErase (
    CloseItem (..),
    CoerCtx (..),
    closeItemRepl (..),
    coerCtxClosedKind,
    eraseCloseSub (..),
 )
import DHCore.Dep.FunExt.GroundArrow (GroundDecl (..), GroundValue (..), groundValueHasType)
import DHCore.Dep.FunExt.IdxEq (
    IdxEq (..),
    IdxKindF (..),
    allObsRefutesDiffCon,
    groundDeclUnique,
    idxEqOfJoin,
    idxEqSym,
    idxEqTrans,
    joinNomRefutesDiffCon,
    joinNomRefutesDiffMatch,
 )
import DHCore.Dep.FunExt.World (
    CloseHit (..),
    CloseSub (..),
    CoerWk (..),
    CoerWkFromEmpty (..),
    StrengthenedKindThin (..),
    Thin,
    actEntryThin (..),
    actEntryThinCoer,
    actEntryThinRet,
    actKindThin (..),
    actLocAppendOne,
    actLocShift1 (..),
    actTyThin (..),
    actTyThinApp,
    actTyThinArr,
    actTyThinCoArr,
    actTyThinCon,
    actTyThinMatch,
    actTyThinMult,
    actTyThinPi,
    actTyThinWk,
    appendCtx (..),
    appendCtxAssoc,
    appendThin (..),
    closeSubKind,
    closeSubKindAt1,
    closeSubKindLoc,
    closeSubWk,
    coerWkCo,
    coerWkComp,
    coerWkFromEmpty,
    coerWkKind,
    coerWkLift,
    coerWkStrengthenKind,
    coerWkTarget,
    coerWkTop,
    coerWkTy,
    eraseActTyThin,
    eraseShiftTyThin,
    eraseShiftTyThinClosed,
    isSizeTy (..),
    joinNomActUThin,
    joinNomShiftCloseSub,
    joinNomShiftThin,
    lenActLocShift1,
    lenAppendOne,
    liftThin (..),
    liftThinN (..),
    liftThinNSucc,
    liftThinNZero,
    shiftCloseSubThin (..),
    shiftEThin (..),
    shiftEntryCoerThin,
    shiftKindThin (..),
    shiftKindThinIdx,
    shiftTyThin (..),
    shiftTyThinAppend,
    shiftTyThinInstCo,
    shiftTyThinInstTm,
    shiftTyThinLiftZero,
    shiftUThin (..),
    thinOfWk,
 )
import DHCore.Dep.Lemmas (shiftShiftTy, shiftSubstTy, substShiftK, substShiftTy)
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..))
import DHCore.Dep.Par (
    JoinNom,
    joinNomRefl,
    joinNomSubst2,
    joinNomSym,
    joinNomTrans,
    litJoinNom,
    nodeJoinNom,
    nodeNotConNom,
 )
import DHCore.Dep.Params (shiftReplNCoh)
import DHCore.Dep.Prim (litLTIrrefl)
import DHCore.Dep.Reflect (shiftReflect)
import DHCore.Dep.Rel (toIrrel)
import DHCore.Dep.Retained (mkRetFun (..), retHeadTag (..))
import DHCore.Dep.Sig (Lookup (..), Sig)
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    KTyClass (..),
    KType,
    KVal,
    Kind (..),
    RArg (..),
    Repl (..),
    RetVis (..),
    SlotTag (..),
    TermMode (..),
    Ty (..),
    TypeHeadLifted,
    addNat (..),
    allTagTmLen (..),
    applyTyArgs (..),
    coerRepl (..),
    instCo (..),
    instTm (..),
    lenTys (..),
    reflect (..),
    reflectCon (..),
    shiftCo (..),
    shiftE (..),
    shiftEN (..),
    shiftEvidenceN (..),
    shiftKind (..),
    shiftRArg (..),
    shiftRepl (..),
    shiftReplN (..),
    shiftTy (..),
    substKind (..),
    substTy (..),
    tConApp (..),
    typeRepl (..),
    unitBody (..),
 )
import DHCore.Dep.Typing (
    Apart (..),
    CoHas (..),
    Entry (..),
    EvalMode (..),
    HasKind (..),
    HasTypeM (..),
    IsRepIndexTy (..),
    LookupEntry (..),
    RuntimeType (..),
    TyHead (..),
    WfResultKind,
    kArrLifted,
    lenCtx (..),
    shiftEntry (..),
 )
import DHCore.Dep.Untyped (U (..), VisibilityClass (..), shiftU (..), shiftUs (..), substShiftU)
import DHCore.Type (shiftVar (..), thick (..))
import Data.Kind (Type)
import Data.List.Dependent.All (All2 (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)

{- Note [Stratified semantic type equality and worlds]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'TyEqAt' is defined by structural recursion on 'TyShape', the blanked skeleton
of a type with leaves, term variables, and coercions collapsed to 'ShLeaf'.
This gives three structural guarantees:

  1. Term instantiation 'instTm' and coercion instantiation 'instCo' (on a
     coercion-variable-free body) preserve 'TyShape' ('tyShapeInstTm',
     'tyShapeInstCo'), so every recursive call in 'TPi' and 'TCoArr' moves to
     a strictly smaller 'TyShape'.
  2. 'TyEqAt' depends only on a coercion-only context 'CoerCtx', never on
     world validity. 'FunExtWorld' layers checked 'TyEq' entries on top of
     'TyEqAt' with zero circularity, and 'mergeWorlds' merges any two worlds
     by structural recursion on the first world.
  3. 'LeafRel' uses a positive two-constructor representation ('LeafJoin' and
     'LeafIdx') together with 'kindUnique' for transitivity, avoiding any
     negative non-kinding premise while refuting all nine constructors of
     'Apart' ('tyEqRefutesApart').
-}

--------------------------------------------------------------------------------
-- Part 1: Type shapes and invariance
--------------------------------------------------------------------------------

-- | Blanked syntactic shape of a type used to stratify 'TyEqAt' and 'SemRel'.
data TyShape
    = ShLeaf
    | ShMatchTy
    | ShMultTy
    | ShCon Nat
    | ShApp TyShape TyShape
    | ShArr TermMode TyShape TyShape TyShape TyShape
    | ShPi TermMode VisibilityClass TyShape TyShape TyShape
    | ShCoArr TyShape TyShape TyShape
    | ShOther

-- | Compute the blanked 'TyShape' of a type.
tyShape :: Ty -> TyShape
tyShape (TTm _) = ShLeaf
tyShape (TPro _ _ _ _) = ShLeaf
tyShape (TVar _) = ShLeaf
tyShape TMultOne = ShLeaf
tyShape TMultMany = ShLeaf
tyShape (TMultMul _ _) = ShLeaf
tyShape TMatchability = ShMatchTy
tyShape TMultiplicity = ShMultTy
tyShape (TCon d) = ShCon d
tyShape (TApp f a) = ShApp (tyShape f) (tyShape a)
tyShape (TArr tm mf mp _ _ a b) = ShArr tm (tyShape mf) (tyShape mp) (tyShape a) (tyShape b)
tyShape (TPi tm vis mp a b) = ShPi tm (retClass vis) (tyShape mp) (tyShape a) (tyShape b)
tyShape (TCoArr _ _ t1 t2 b) = ShCoArr (tyShape t1) (tyShape t2) (tyShape b)
tyShape (TSolo _) = ShOther
tyShape (TPrim _) = ShOther
tyShape (TAll _ _ _ _) = ShOther
tyShape (TExists _ _ _) = ShOther
tyShape (TCoArrR _ _ _) = ShOther
tyShape (TCApp _ _) = ShOther
tyShape (TCast _ _) = ShOther
tyShape (THidden _) = ShOther
tyShape (TFam _ _) = ShLeaf
tyShape TSize = ShOther
tyShape TExtSize = ShOther
tyShape TSize0 = ShOther
tyShape (TSizeUp _) = ShOther
tyShape (TSizeMax _ _) = ShOther
tyShape (TSizeFin _) = ShOther
tyShape TSizeInfty = ShOther
tyShape (TSizeLt _ _ _) = ShOther
tyShape (TSizeLe _ _ _) = ShOther
tyShape (TSizeSub _ _) = ShOther
tyShape (TDelayed _ _ _ _) = ShOther
tyShape (TSizeArr _ _) = ShOther
tyShape TSort = ShOther
tyShape (TTypeHead _ _) = ShOther
tyShape TLevity = ShOther
tyShape (TLevVal _) = ShOther
tyShape TRuntimeRep = ShOther
tyShape (TRepBoxed _) = ShOther
tyShape (TRepScalar _) = ShOther
tyShape (TRepTuple _) = ShOther
tyShape (TRepSum _) = ShOther
tyShape (TStatePrim _) = ShOther
tyShape (TUnboxedTuple _ _) = ShOther
tyShape (TUnboxedSum _ _) = ShOther

-- | Shifting preserves 'tyShape'.
tyShapeShift :: foreach (c :: Nat) (t :: Ty) -> tyShape (shiftTy c t) :~: tyShape t
tyShapeShift _ (TTm _) = Refl
tyShapeShift _ (TPro _ _ _ _) = Refl
tyShapeShift _ (TVar _) = Refl
tyShapeShift _ TMultOne = Refl
tyShapeShift _ TMultMany = Refl
tyShapeShift _ (TMultMul _ _) = Refl
tyShapeShift _ TMatchability = Refl
tyShapeShift _ TMultiplicity = Refl
tyShapeShift _ (TCon _) = Refl
tyShapeShift c (TApp f a) = case tyShapeShift c f of
    Refl -> case tyShapeShift c a of Refl -> Refl
tyShapeShift c (TArr _ mf mp _ _ a b) = case tyShapeShift c mf of
    Refl -> case tyShapeShift c mp of
        Refl -> case tyShapeShift c a of
            Refl -> case tyShapeShift c b of Refl -> Refl
tyShapeShift c (TPi _ _ mp a b) = case tyShapeShift c mp of
    Refl -> case tyShapeShift c a of
        Refl -> case tyShapeShift (Succ c) b of Refl -> Refl
tyShapeShift c (TCoArr _ _ t1 t2 b) = case tyShapeShift c t1 of
    Refl -> case tyShapeShift c t2 of
        Refl -> case tyShapeShift (Succ c) b of Refl -> Refl
tyShapeShift _ (TSolo _) = Refl
tyShapeShift _ (TPrim _) = Refl
tyShapeShift _ (TAll _ _ _ _) = Refl
tyShapeShift _ (TExists _ _ _) = Refl
tyShapeShift _ (TCoArrR _ _ _) = Refl
tyShapeShift _ (TCApp _ _) = Refl
tyShapeShift _ (TCast _ _) = Refl
tyShapeShift _ (THidden _) = Refl
tyShapeShift _ (TFam _ _) = Refl
tyShapeShift _ TSize = Refl
tyShapeShift _ TExtSize = Refl
tyShapeShift _ TSize0 = Refl
tyShapeShift _ (TSizeUp _) = Refl
tyShapeShift _ (TSizeMax _ _) = Refl
tyShapeShift _ (TSizeFin _) = Refl
tyShapeShift _ TSizeInfty = Refl
tyShapeShift _ (TSizeLt _ _ _) = Refl
tyShapeShift _ (TSizeLe _ _ _) = Refl
tyShapeShift _ (TSizeSub _ _) = Refl
tyShapeShift _ (TDelayed _ _ _ _) = Refl
tyShapeShift _ (TSizeArr _ _) = Refl
tyShapeShift _ TSort = Refl
tyShapeShift _ (TTypeHead _ _) = Refl
tyShapeShift _ TLevity = Refl
tyShapeShift _ (TLevVal _) = Refl
tyShapeShift _ TRuntimeRep = Refl
tyShapeShift _ (TRepBoxed _) = Refl
tyShapeShift _ (TRepScalar _) = Refl
tyShapeShift _ (TRepTuple _) = Refl
tyShapeShift _ (TRepSum _) = Refl
tyShapeShift _ (TStatePrim _) = Refl
tyShapeShift _ (TUnboxedTuple _ _) = Refl
tyShapeShift _ (TUnboxedSum _ _) = Refl

-- | Thinning preserves 'tyShape'.
tyShapeShiftThin :: foreach (th :: Thin) (t :: Ty) -> tyShape (shiftTyThin th t) :~: tyShape t
tyShapeShiftThin [] _ = Refl
tyShapeShiftThin (c : cs) t = case tyShapeShiftThin cs (shiftTy c t) of
    Refl -> tyShapeShift c t

-- | Helper: 'reflectCon' always produces a 'ShLeaf' type ('TPro' or 'TTm').
tyShapeReflectCon ::
    foreach (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    tyShape (reflectCon d i ts ord xs kos es) :~: ShLeaf
tyShapeReflectCon _ _ _ ord [] [] es = case allTagTmLen ord es of
    True -> Refl
    False -> Refl
tyShapeReflectCon _ _ _ _ (_ : _) _ _ = Refl
tyShapeReflectCon _ _ _ _ [] (_ : _) _ = Refl

-- | Every non-size well-typed expression reflects to a 'ShLeaf' type.
tyShapeReflectTyped :: foreach (e :: Expr) -> HasTypeM m sig g e a -> isSizeTy a :~: False -> tyShape (reflect e) :~: ShLeaf
tyShapeReflectTyped e d ns = case d of
    TyVar _ -> Refl
    TyVarR _ -> Refl
    TyVarTR _ -> Refl
    TyIdxFamily _ _ _ -> Refl
    TyRepIndex iri hk -> case iri of
        IRILevVal -> case hk of KLevVal -> case ns of {}
        IRIRepBoxed -> case hk of KRepBoxed _ -> case ns of {}
        IRIRepScalar -> case hk of KRepScalar -> case ns of {}
        IRIRepTuple -> case hk of KRepTuple _ -> case ns of {}
        IRIRepSum -> case hk of KRepSum _ -> case ns of {}
    TyMatch -> Refl
    TyMultOne -> Refl
    TyMultMany -> Refl
    TyMultMul _ _ -> Refl
    TySize0 -> case ns of {}
    TySizeUp _ -> case ns of {}
    TySizeMax _ _ -> case ns of {}
    TySizeFin _ -> case ns of {}
    TySizeInfty -> case ns of {}
    TyLit -> Refl
    TyLam _ _ _ _ _ _ -> Refl
    TyLamR _ _ _ _ -> Refl
    TyApp _ _ -> Refl
    TyAppR _ _ -> Refl
    TyTLam _ _ _ -> Refl
    TyTApp _ _ -> Refl
    TyCoLam _ _ _ _ _ _ -> Refl
    TyCoLamR _ _ _ _ -> Refl
    TyPack _ _ _ -> Refl
    TyUnpack _ _ _ _ _ -> Refl
    TyPrivateField _ _ _ _ _ -> Refl
    TyObservedField _ _ _ _ -> Refl
    TyObservedCase _ _ _ _ _ _ _ _ _ _ -> Refl
    TyUnpackNested _ _ _ _ _ _ _ _ -> Refl
    TyUnpackCase _ _ _ _ _ _ _ _ -> Refl
    TyUnpackPack _ _ _ _ -> Refl
    TyCoApp _ _ -> Refl
    TyCoAppR _ _ -> Refl
    TyCast _ _ _ -> Refl
    TyCastR _ _ _ -> Refl
    TySubMult _ _ -> Refl
    TyCon _ _ _ _ -> case e of ECon d0 i ts ord xs kos es -> tyShapeReflectCon d0 i ts ord xs kos es
    TyCaseMatch _ _ _ _ -> Refl
    TySolo _ _ -> Refl
    TyCaseSolo _ _ _ _ -> Refl
    TyIntAdd _ _ -> Refl
    TyPrimOp1 _ -> Refl
    TyPrimOp2 _ _ -> Refl
    TyUTuple _ -> Refl
    TyCaseUTuple _ _ _ _ -> Refl
    TyUSum _ _ _ -> Refl
    TyCaseUSum _ _ _ _ -> Refl
    TyCaseLit _ _ _ _ _ -> Refl
    TyCase _ _ _ _ _ _ -> Refl
    TyCaseR _ _ _ _ _ _ _ _ -> Refl
    TyLet _ _ _ _ _ _ -> Refl
    TyFix _ _ -> Refl
    TyAbsurd _ _ _ -> Refl
    TySizeOrdLam _ _ _ _ _ -> Refl
    TySizeSubLam _ _ _ _ _ -> Refl
    TySizeOrdApp _ _ -> Refl
    TySizeSubApp _ _ -> Refl
    TyDelay _ _ _ _ -> Refl
    TyForce _ _ _ -> Refl
    TyCoerceSize _ _ -> Refl
    TyCloseCo _ _ -> Refl

-- | Every canonical ground value reflects to a 'ShLeaf' type.
tyShapeReflectGround :: GroundValue dom d arg -> tyShape (reflect arg) :~: ShLeaf
tyShapeReflectGround (NatValue Zero) = Refl
tyShapeReflectGround (NatValue (Succ _)) = Refl
tyShapeReflectGround BoolFalse = Refl
tyShapeReflectGround BoolTrue = Refl

-- | Shifting an expression @n@ times preserves @tyShape (reflect e)@.
tyShapeReflectShiftEN :: foreach (n :: Nat) (e :: Expr) -> tyShape (reflect (shiftEN n e)) :~: tyShape (reflect e)
tyShapeReflectShiftEN Zero _ = Refl
tyShapeReflectShiftEN (Succ n) e =
    case shiftReflect Zero (shiftEN n e) of
        Refl -> case tyShapeShift Zero (reflect (shiftEN n e)) of
            Refl -> tyShapeReflectShiftEN n e

-- | Substituting a leaf-shaped type component preserves 'tyShape'.
tyShapeSubstLeaf ::
    foreach (c :: Nat) (t0 :: Ty) (k0 :: RArg) (e0 :: Expr) (t :: Ty) ->
    tyShape t0 :~: ShLeaf ->
    tyShape (substTy c ('Repl t0 k0 e0) t) :~: tyShape t
tyShapeSubstLeaf _ _ _ _ (TTm _) _ = Refl
tyShapeSubstLeaf _ _ _ _ (TPro _ _ _ _) _ = Refl
tyShapeSubstLeaf c t0 _ _ (TVar x) eq = case thick c x of
    Nothing -> eq
    Just _ -> Refl
tyShapeSubstLeaf _ _ _ _ TMultOne _ = Refl
tyShapeSubstLeaf _ _ _ _ TMultMany _ = Refl
tyShapeSubstLeaf _ _ _ _ (TMultMul _ _) _ = Refl
tyShapeSubstLeaf _ _ _ _ TMatchability _ = Refl
tyShapeSubstLeaf _ _ _ _ TMultiplicity _ = Refl
tyShapeSubstLeaf _ _ _ _ (TCon _) _ = Refl
tyShapeSubstLeaf c t0 k0 e0 (TApp f a) eq =
    case tyShapeSubstLeaf c t0 k0 e0 f eq of
        Refl -> case tyShapeSubstLeaf c t0 k0 e0 a eq of Refl -> Refl
tyShapeSubstLeaf c t0 k0 e0 (TArr _ mf mp _ _ a b) eq =
    case tyShapeSubstLeaf c t0 k0 e0 mf eq of
        Refl -> case tyShapeSubstLeaf c t0 k0 e0 mp eq of
            Refl -> case tyShapeSubstLeaf c t0 k0 e0 a eq of
                Refl -> case tyShapeSubstLeaf c t0 k0 e0 b eq of Refl -> Refl
tyShapeSubstLeaf c t0 k0 e0 (TPi _ _ mp a b) eq =
    case tyShapeSubstLeaf c t0 k0 e0 mp eq of
        Refl -> case tyShapeSubstLeaf c t0 k0 e0 a eq of
            Refl ->
                let eq' = case tyShapeShift Zero t0 of Refl -> eq
                 in case tyShapeSubstLeaf (Succ c) (shiftTy Zero t0) (shiftRArg Zero k0) (shiftE Zero e0) b eq' of Refl -> Refl
tyShapeSubstLeaf c t0 k0 e0 (TCoArr _ _ t1 t2 b) eq =
    case tyShapeSubstLeaf c t0 k0 e0 t1 eq of
        Refl -> case tyShapeSubstLeaf c t0 k0 e0 t2 eq of
            Refl ->
                let eq' = case tyShapeShift Zero t0 of Refl -> eq
                 in case tyShapeSubstLeaf (Succ c) (shiftTy Zero t0) (shiftRArg Zero k0) (shiftE Zero e0) b eq' of Refl -> Refl
tyShapeSubstLeaf _ _ _ _ (TSolo _) _ = Refl
tyShapeSubstLeaf _ _ _ _ (TPrim _) _ = Refl
tyShapeSubstLeaf _ _ _ _ (TAll _ _ _ _) _ = Refl
tyShapeSubstLeaf _ _ _ _ (TExists _ _ _) _ = Refl
tyShapeSubstLeaf _ _ _ _ (TCoArrR _ _ _) _ = Refl
tyShapeSubstLeaf _ _ _ _ (TCApp _ _) _ = Refl
tyShapeSubstLeaf _ _ _ _ (TCast _ _) _ = Refl
tyShapeSubstLeaf _ _ _ _ (THidden _) _ = Refl
tyShapeSubstLeaf _ _ _ _ (TFam _ _) _ = Refl
tyShapeSubstLeaf _ _ _ _ TSize _ = Refl
tyShapeSubstLeaf _ _ _ _ TExtSize _ = Refl
tyShapeSubstLeaf _ _ _ _ TSize0 _ = Refl
tyShapeSubstLeaf _ _ _ _ (TSizeUp _) _ = Refl
tyShapeSubstLeaf _ _ _ _ (TSizeMax _ _) _ = Refl
tyShapeSubstLeaf _ _ _ _ (TSizeFin _) _ = Refl
tyShapeSubstLeaf _ _ _ _ TSizeInfty _ = Refl
tyShapeSubstLeaf _ _ _ _ (TSizeLt _ _ _) _ = Refl
tyShapeSubstLeaf _ _ _ _ (TSizeLe _ _ _) _ = Refl
tyShapeSubstLeaf _ _ _ _ (TSizeSub _ _) _ = Refl
tyShapeSubstLeaf _ _ _ _ (TDelayed _ _ _ _) _ = Refl
tyShapeSubstLeaf _ _ _ _ (TSizeArr _ _) _ = Refl
tyShapeSubstLeaf _ _ _ _ TSort _ = Refl
tyShapeSubstLeaf _ _ _ _ (TTypeHead _ _) _ = Refl
tyShapeSubstLeaf _ _ _ _ TLevity _ = Refl
tyShapeSubstLeaf _ _ _ _ (TLevVal _) _ = Refl
tyShapeSubstLeaf _ _ _ _ TRuntimeRep _ = Refl
tyShapeSubstLeaf _ _ _ _ (TRepBoxed _) _ = Refl
tyShapeSubstLeaf _ _ _ _ (TRepScalar _) _ = Refl
tyShapeSubstLeaf _ _ _ _ (TRepTuple _) _ = Refl
tyShapeSubstLeaf _ _ _ _ (TRepSum _) _ = Refl
tyShapeSubstLeaf _ _ _ _ (TStatePrim _) _ = Refl
tyShapeSubstLeaf _ _ _ _ (TUnboxedTuple _ _) _ = Refl
tyShapeSubstLeaf _ _ _ _ (TUnboxedSum _ _) _ = Refl

-- | Retained term instantiation 'instTm' by a non-size well-typed expression preserves 'tyShape'.
tyShapeInstTmTyped :: foreach (b :: Ty) (e :: Expr) -> HasTypeM m sig g e a -> isSizeTy a :~: False -> tyShape (instTm b e) :~: tyShape b
tyShapeInstTmTyped b e de ns =
    tyShapeSubstLeaf Zero (reflect e) (RANom (CoRefl unitBody)) e b (tyShapeReflectTyped e de ns)

-- | Retained term instantiation 'instTm' by a canonical ground value preserves 'tyShape'.
tyShapeInstTmGround :: foreach (b :: Ty) (arg :: Expr) -> GroundValue dom d arg -> tyShape (instTm b arg) :~: tyShape b
tyShapeInstTmGround b arg val =
    tyShapeSubstLeaf Zero (reflect arg) (RANom (CoRefl unitBody)) arg b (tyShapeReflectGround val)

-- | A variable not occurring in @eraseTy (TVar x)@ cannot thicken to 'Nothing'.
thickNeqJust :: foreach (c :: Nat) (x :: Nat) -> Neq c x -> thick c x :~: Nothing -> Void
thickNeqJust Zero Zero neq _ = neqIrrefl neq
thickNeqJust Zero (Succ _) _ eq = case eq of {}
thickNeqJust (Succ _) Zero _ eq = case eq of {}
thickNeqJust (Succ c) (Succ x) neq eq = case thick c x of
    Nothing -> thickNeqJust c x (invNeqSucc neq) Refl
    Just _ -> case eq of {}

-- | Helper: shifting at zero commutes with coercion substitution at @Succ c@.
shiftSubstCoerZero ::
    foreach (c :: Nat) (co :: Co) (b :: Ty) ->
    substTy (Succ c) (coerRepl (shiftCo Zero co)) (shiftTy Zero b) :~: shiftTy Zero (substTy c (coerRepl co) b)
shiftSubstCoerZero c co b = shiftSubstTy Zero c LEZero (coerRepl co) b

-- | Helper: coercion substitution preserves 'tyShape' of an arrow codomain via shifted erasure.
tyEqCoerArrHelper ::
    foreach (c :: Nat) (co :: Co) (b :: Ty) ->
    NoVarU (Succ c) (shiftU Zero (eraseTy b)) ->
    tyShape (substTy c (coerRepl co) b) :~: tyShape b
tyEqCoerArrHelper c co b nb =
    case eraseShiftTy Zero b of
        Refl -> case tyShapeSubstCoer (Succ c) (shiftCo Zero co) (shiftTy Zero b) nb of
            Refl -> case tyShapeShift Zero b of
                Refl -> case shiftSubstCoerZero c co b of
                    Refl -> symEq (tyShapeShift Zero (substTy c (coerRepl co) b))

-- | Coercion substitution preserves 'tyShape' when index @c@ is absent from @eraseTy t@.
tyShapeSubstCoer ::
    foreach (c :: Nat) (co :: Co) (t :: Ty) ->
    NoVarU c (eraseTy t) ->
    tyShape (substTy c (coerRepl co) t) :~: tyShape t
tyShapeSubstCoer _ _ (TTm _) _ = Refl
tyShapeSubstCoer _ _ (TPro _ _ _ _) _ = Refl
tyShapeSubstCoer c co (TVar x) (NVVar _ neq) = case thick c x of
    Nothing -> case thickNeqJust c x neq Refl of {}
    Just _ -> Refl
tyShapeSubstCoer _ _ TMultOne _ = Refl
tyShapeSubstCoer _ _ TMultMany _ = Refl
tyShapeSubstCoer _ _ (TMultMul _ _) _ = Refl
tyShapeSubstCoer _ _ TMatchability _ = Refl
tyShapeSubstCoer _ _ TMultiplicity _ = Refl
tyShapeSubstCoer _ _ (TCon _) _ = Refl
tyShapeSubstCoer c co (TApp f a) (NVTyApp nf na) =
    case tyShapeSubstCoer c co f nf of
        Refl -> case tyShapeSubstCoer c co a na of Refl -> Refl
tyShapeSubstCoer c co (TArr _ mf mp _ _ a b) (NVNode (NVCons NVVisibility (NVCons (NVNom nmf) (NVCons (NVNom nmp) (NVCons (NVNom _) (NVCons (NVNom _) (NVCons na (NVCons (NVBind nb) NVNil)))))))) =
    case tyShapeSubstCoer c co mf nmf of
        Refl -> case tyShapeSubstCoer c co mp nmp of
            Refl -> case tyShapeSubstCoer c co a na of
                Refl -> case tyEqCoerArrHelper c co b nb of Refl -> Refl
tyShapeSubstCoer c co (TPi _ _ mp a b) (NVNode (NVCons NVVisibility (NVCons (NVNom _) (NVCons (NVNom nmp) (NVCons (NVNom _) (NVCons (NVNom _) (NVCons na (NVCons (NVBind nb) NVNil)))))))) =
    case tyShapeSubstCoer c co mp nmp of
        Refl -> case tyShapeSubstCoer c co a na of
            Refl -> case tyShapeSubstCoer (Succ c) (shiftCo Zero co) b nb of Refl -> Refl
tyShapeSubstCoer c co (TCoArr _ _ t1 t2 b) (NVNode (NVCons (NVNom _) (NVCons (NVNom _) (NVCons (NVNom n1) (NVCons (NVNom n2) (NVCons (NVBind nb) NVNil)))))) =
    case tyShapeSubstCoer c co t1 n1 of
        Refl -> case tyShapeSubstCoer c co t2 n2 of
            Refl -> case tyShapeSubstCoer (Succ c) (shiftCo Zero co) b nb of Refl -> Refl
tyShapeSubstCoer _ _ (TSolo _) _ = Refl
tyShapeSubstCoer _ _ (TPrim _) _ = Refl
tyShapeSubstCoer _ _ (TAll _ _ _ _) _ = Refl
tyShapeSubstCoer _ _ (TExists _ _ _) _ = Refl
tyShapeSubstCoer _ _ (TCoArrR _ _ _) _ = Refl
tyShapeSubstCoer _ _ (TCApp _ _) _ = Refl
tyShapeSubstCoer _ _ (TCast _ _) _ = Refl
tyShapeSubstCoer _ _ (THidden _) _ = Refl
tyShapeSubstCoer _ _ (TFam _ _) _ = Refl
tyShapeSubstCoer _ _ TSize _ = Refl
tyShapeSubstCoer _ _ TExtSize _ = Refl
tyShapeSubstCoer _ _ TSize0 _ = Refl
tyShapeSubstCoer _ _ (TSizeUp _) _ = Refl
tyShapeSubstCoer _ _ (TSizeMax _ _) _ = Refl
tyShapeSubstCoer _ _ (TSizeFin _) _ = Refl
tyShapeSubstCoer _ _ TSizeInfty _ = Refl
tyShapeSubstCoer _ _ (TSizeLt _ _ _) _ = Refl
tyShapeSubstCoer _ _ (TSizeLe _ _ _) _ = Refl
tyShapeSubstCoer _ _ (TSizeSub _ _) _ = Refl
tyShapeSubstCoer _ _ (TDelayed _ _ _ _) _ = Refl
tyShapeSubstCoer _ _ (TSizeArr _ _) _ = Refl
tyShapeSubstCoer _ _ TSort _ = Refl
tyShapeSubstCoer _ _ (TTypeHead _ _) _ = Refl
tyShapeSubstCoer _ _ TLevity _ = Refl
tyShapeSubstCoer _ _ (TLevVal _) _ = Refl
tyShapeSubstCoer _ _ TRuntimeRep _ = Refl
tyShapeSubstCoer _ _ (TRepBoxed _) _ = Refl
tyShapeSubstCoer _ _ (TRepScalar _) _ = Refl
tyShapeSubstCoer _ _ (TRepTuple _) _ = Refl
tyShapeSubstCoer _ _ (TRepSum _) _ = Refl
tyShapeSubstCoer _ _ (TStatePrim _) _ = Refl
tyShapeSubstCoer _ _ (TUnboxedTuple _ _) _ = Refl
tyShapeSubstCoer _ _ (TUnboxedSum _ _) _ = Refl

-- | Nominal coercion instantiation 'instCo' preserves 'tyShape' when index zero is absent from @eraseTy b@.
tyShapeInstCo :: foreach (b :: Ty) (co :: Co) -> NoVarU Zero (eraseTy b) -> tyShape (instCo b co) :~: tyShape b
tyShapeInstCo b co nv = tyShapeSubstCoer Zero co b nv

--------------------------------------------------------------------------------
-- Part 2: Leaf equality
--------------------------------------------------------------------------------

-- | Two types admit the exact same kinding judgments in context @w@.
type KindAgree :: Sig -> List Entry -> Ty -> Ty -> Type
data KindAgree sig w t1 t2 where
    KindAgree ::
        (forall k. HasKind sig w t1 k -> HasKind sig w t2 k) ->
        (forall k. HasKind sig w t2 k -> HasKind sig w t1 k) ->
        KindAgree sig w t1 t2

-- | Reflexivity of 'KindAgree'.
kindAgreeRefl :: KindAgree sig w t t
kindAgreeRefl = KindAgree (\h -> h) (\h -> h)

-- | Symmetry of 'KindAgree'.
kindAgreeSym :: KindAgree sig w t1 t2 -> KindAgree sig w t2 t1
kindAgreeSym (KindAgree f b) = KindAgree b f

-- | Transitivity of 'KindAgree'.
kindAgreeTrans :: KindAgree sig w t1 t2 -> KindAgree sig w t2 t3 -> KindAgree sig w t1 t3
kindAgreeTrans (KindAgree f1 b1) (KindAgree f2 b2) = KindAgree (\h -> f2 (f1 h)) (\h -> b1 (b2 h))

-- | Weakening of 'KindAgree' across a coercion-only weakening.
kindAgreeWk ::
    foreach (sig :: Sig) (w :: List Entry) (t1 :: Ty) (t2 :: Ty) ->
    CoerWk th w w' ->
    KindAgree sig w t1 t2 ->
    KindAgree sig w' (shiftTyThin th t1) (shiftTyThin th t2)
kindAgreeWk sig w t1 t2 wk (KindAgree fwd bwd) =
    KindAgree
        ( \hk -> case coerWkStrengthenKind sig w t1 wk hk of
            StrengthenedKindThin _ Refl hk0 -> coerWkKind sig w t2 wk (fwd hk0)
        )
        ( \hk -> case coerWkStrengthenKind sig w t2 wk hk of
            StrengthenedKindThin _ Refl hk0 -> coerWkKind sig w t1 wk (bwd hk0)
        )

-- | Strengthening of 'KindAgree' back across a coercion-only weakening.
kindAgreeStrengthen ::
    foreach (sig :: Sig) (w :: List Entry) (t1 :: Ty) (t2 :: Ty) ->
    CoerWk th w w' ->
    KindAgree sig w' (shiftTyThin th t1) (shiftTyThin th t2) ->
    KindAgree sig w t1 t2
kindAgreeStrengthen sig w t1 t2 wk (KindAgree fwd bwd) =
    KindAgree
        ( \hk -> case kindOfD sig w t1 hk of
            Is k -> case coerWkStrengthenKind sig w t2 wk (fwd (coerWkKind sig w t1 wk hk)) of
                StrengthenedKindThin (Is k0) eqk hk0 -> case shiftKindThinInj wk k0 k eqk of Refl -> hk0
        )
        ( \hk -> case kindOfD sig w t2 hk of
            Is k -> case coerWkStrengthenKind sig w t1 wk (bwd (coerWkKind sig w t2 wk hk)) of
                StrengthenedKindThin (Is k0) eqk hk0 -> case shiftKindThinInj wk k0 k eqk of Refl -> hk0
        )

-- | Injectivity of 'shiftKind' at a single cutoff.
shiftKindInjOne :: foreach (c :: Nat) (k1 :: Kind) (k2 :: Kind) -> shiftKind c k1 :~: shiftKind c k2 -> k1 :~: k2
shiftKindInjOne c k1 k2 eq =
    let dummy = coerRepl (CoRefl unitBody)
     in case substShiftK c dummy k1 of
            Refl -> case substShiftK c dummy k2 of
                Refl -> case eq of Refl -> Refl

-- | Injectivity of 'shiftKindThin'.
shiftKindThinInj :: CoerWk th w w' -> foreach (k1 :: Kind) (k2 :: Kind) -> shiftKindThin th k2 :~: shiftKindThin th k1 -> k1 :~: k2
shiftKindThinInj CWId _ _ Refl = Refl
shiftKindThinInj (CWStep c _ _ _ _ rest) k1 k2 eq =
    case shiftKindThinInj rest (shiftKind c k1) (shiftKind c k2) eq of
        eq1 -> shiftKindInjOne c k1 k2 eq1

-- | Semantic equality of two leaf types in a coercion-only context.
type LeafRel :: Sig -> List Entry -> Ty -> Ty -> Type
data LeafRel sig w t1 t2 where
    LeafJoin ::
        KindAgree sig w t1 t2 ->
        JoinNom sig (eraseTy t1) (eraseTy t2) ->
        LeafRel sig w t1 t2
    LeafIdx ::
        forall sig w t1 t2.
        foreach (k :: Kind) ->
        IdxKindF sig k ->
        HasKind sig w t1 k ->
        HasKind sig w t2 k ->
        KindAgree sig w t1 t2 ->
        IdxEq sig k (eraseTy t1) (eraseTy t2) ->
        LeafRel sig w t1 t2

-- | Reflexivity of 'LeafRel' on all leaf types.
leafRefl :: LeafRel sig w t t
leafRefl = LeafJoin kindAgreeRefl joinNomRefl

-- | Symmetry of 'LeafRel'.
leafSym :: LeafRel sig w t1 t2 -> LeafRel sig w t2 t1
leafSym (LeafJoin ka j) = LeafJoin (kindAgreeSym ka) (joinNomSym j)
leafSym (LeafIdx k ik h1 h2 ka ie) = LeafIdx k ik h2 h1 (kindAgreeSym ka) (idxEqSym ie)

-- | Transitivity of 'LeafRel'.
leafTrans :: foreach (sig :: Sig) (t1 :: Ty) (t2 :: Ty) (t3 :: Ty) -> LeafRel sig w t1 t2 -> LeafRel sig w t2 t3 -> LeafRel sig w t1 t3
leafTrans sig _ t2 _ (LeafJoin ka12 j12) (LeafJoin ka23 j23) =
    LeafJoin (kindAgreeTrans ka12 ka23) (joinNomTrans sig (eraseTy t2) j12 j23)
leafTrans sig t1 t2 _ (LeafJoin ka12@(KindAgree _ bwd12) j12) (LeafIdx k ik h2 h3 ka23 ie23) =
    let h1 = bwd12 h2
        ie12 = idxEqOfJoin sig (eraseTy t1) (eraseTy t2) ik j12
     in LeafIdx k ik h1 h3 (kindAgreeTrans ka12 ka23) (idxEqTrans sig (eraseTy t2) ie12 ie23)
leafTrans sig _ t2 t3 (LeafIdx k ik h1 h2 ka12 ie12) (LeafJoin ka23@(KindAgree fwd23 _) j23) =
    let h3 = fwd23 h2
        ie23 = idxEqOfJoin sig (eraseTy t2) (eraseTy t3) ik j23
     in LeafIdx k ik h1 h3 (kindAgreeTrans ka12 ka23) (idxEqTrans sig (eraseTy t2) ie12 ie23)
leafTrans sig _ t2 _ (LeafIdx k ik h1 h2 ka12 ie12) (LeafIdx _ _ h2' h3 ka23 ie23) =
    case kindUnique h2 h2' of
        Refl -> LeafIdx k ik h1 h3 (kindAgreeTrans ka12 ka23) (idxEqTrans sig (eraseTy t2) ie12 ie23)

-- | Weakening of 'LeafRel' across a coercion-only weakening.
leafWk ::
    foreach (sig :: Sig) (w :: List Entry) (t1 :: Ty) (t2 :: Ty) (th :: Thin) ->
    CoerCtx w ->
    CoerWk th w w' ->
    LeafRel sig w t1 t2 ->
    LeafRel sig w' (shiftTyThin th t1) (shiftTyThin th t2)
leafWk sig w t1 t2 th _ wk (LeafJoin ka j) =
    case eraseShiftTyThin th t1 of
        Refl -> case eraseShiftTyThin th t2 of
            Refl -> LeafJoin (kindAgreeWk sig w t1 t2 wk ka) (joinNomShiftThin th (eraseTy t1) (eraseTy t2) j)
leafWk sig w t1 t2 th cc wk (LeafIdx k ik h1 h2 ka ie) =
    let c1 = coerCtxClosedKind sig w t1 cc h1
        c2 = coerCtxClosedKind sig w t2 cc h2
     in case shiftKindThinIdx th ik of
            Refl -> case eraseShiftTyThinClosed th t1 c1 of
                Refl -> case eraseShiftTyThinClosed th t2 c2 of
                    Refl ->
                        LeafIdx
                            k
                            ik
                            (coerWkKind sig w t1 wk h1)
                            (coerWkKind sig w t2 wk h2)
                            (kindAgreeWk sig w t1 t2 wk ka)
                            ie

-- | Strengthening of 'LeafRel' back across a coercion-only weakening.
leafStrengthen ::
    foreach (sig :: Sig) (w :: List Entry) (t1 :: Ty) (t2 :: Ty) (th :: Thin) ->
    CoerCtx w ->
    CoerWk th w w' ->
    LeafRel sig w' (shiftTyThin th t1) (shiftTyThin th t2) ->
    LeafRel sig w t1 t2
leafStrengthen sig w t1 t2 th cc wk (LeafJoin ka j) =
    case ka of
        _ ->
            let ka0 = kindAgreeStrengthen sig w t1 t2 wk ka
             in case eraseShiftTyThin th t1 of
                    Refl -> case eraseShiftTyThin th t2 of
                        Refl -> LeafJoin ka0 (joinNomUnshiftThin th (eraseTy t1) (eraseTy t2) j)
leafStrengthen sig w t1 t2 th cc wk (LeafIdx k ik h1' h2' ka ie) =
    case coerWkStrengthenKind sig w t1 wk h1' of
        StrengthenedKindThin (Is k1) eq1 h1 -> case coerWkStrengthenKind sig w t2 wk h2' of
            StrengthenedKindThin (Is k2) eq2 h2 ->
                case shiftKindThinIdx th ik of
                    Refl -> case shiftKindThinInj wk k1 k eq1 of
                        Refl -> case shiftKindThinInj wk k2 k eq2 of
                            Refl ->
                                let c1 = coerCtxClosedKind sig w t1 cc h1
                                    c2 = coerCtxClosedKind sig w t2 cc h2
                                 in case eraseShiftTyThinClosed th t1 c1 of
                                        Refl -> case eraseShiftTyThinClosed th t2 c2 of
                                            Refl -> LeafIdx k ik h1 h2 (kindAgreeStrengthen sig w t1 t2 wk ka) ie

-- | Unshift a 'JoinNom' along a thinning by substituting a closed dummy term at each cutoff.
joinNomUnshiftOne :: foreach (c :: Nat) (a :: U) (b :: U) -> JoinNom sig (shiftU c a) (shiftU c b) -> JoinNom sig a b
joinNomUnshiftOne c a b j =
    let s = UNode Zero Zero []
     in case substShiftU c s a of
            Refl -> case substShiftU c s b of
                Refl -> joinNomSubst2 c s s (shiftU c a) (shiftU c b) joinNomRefl j

-- | Unshift a 'JoinNom' along a thinning sequence.
joinNomUnshiftThin :: foreach (th :: Thin) (a :: U) (b :: U) -> JoinNom sig (shiftUThin th a) (shiftUThin th b) -> JoinNom sig a b
joinNomUnshiftThin [] _ _ j = j
joinNomUnshiftThin (c : cs) a b j = joinNomUnshiftOne c a b (joinNomUnshiftThin cs (shiftU c a) (shiftU c b) j)

-- | Extract 'IdxEq' from 'LeafRel' whenever the left leaf has a closed fragment-F index kind.
leafToIdxEq ::
    foreach (sig :: Sig) (t1 :: Ty) (t2 :: Ty) ->
    IdxKindF sig k ->
    HasKind sig w t1 k ->
    LeafRel sig w t1 t2 ->
    IdxEq sig k (eraseTy t1) (eraseTy t2)
leafToIdxEq sig t1 t2 ik _ (LeafJoin _ j) = idxEqOfJoin sig (eraseTy t1) (eraseTy t2) ik j
leafToIdxEq _ _ _ _ h1 (LeafIdx _ _ h1' _ _ ie) = case kindUnique h1 h1' of Refl -> ie

--------------------------------------------------------------------------------
-- Part 3: Stratified semantic type equality (TyEqAt and TyEq)
--------------------------------------------------------------------------------

-- | Shifting above @c@ preserves @Neq c x@.
neqShiftAbove :: foreach (c :: Nat) (i :: Nat) (x :: Nat) -> LE (Succ c) i -> Neq c x -> Neq c (shiftVar i x)
neqShiftAbove c _ _ le (NeqGt lt) = case shiftVarLtE (ltLeTrans lt (leTrans (leSuccR (leRefl c)) le)) of Refl -> NeqGt lt
neqShiftAbove _ i x _ (NeqLt lt) = NeqLt (leTrans lt (leShiftVar i x))

-- | Shifting at @i > c@ preserves 'NoVarU c'.
noVarShiftAbove :: foreach (c :: Nat) (i :: Nat) (u :: U) -> LE (Succ c) i -> NoVarU c u -> NoVarU c (shiftU i u)
noVarShiftAbove c i (UVar x) le (NVVar _ neq) = NVVar (Is (shiftVar i x)) (neqShiftAbove c i x le neq)
noVarShiftAbove _ _ (UVisibility _) _ NVVisibility = NVVisibility
noVarShiftAbove _ _ (ULit _) _ NVLit = NVLit
noVarShiftAbove c i (ULam b) le (NVLam nb) = NVLam (noVarShiftAbove (Succ c) (Succ i) b (LESucc le) nb)
noVarShiftAbove c i (UPack w e) le (NVPack nw ne) = NVPack (noVarShiftAbove c i w le nw) (noVarShiftAbove c i e le ne)
noVarShiftAbove c i (UOpen p b) le (NVOpen np nb) = NVOpen (noVarShiftAbove c i p le np) (noVarShiftAbove (Succ (Succ c)) (Succ (Succ i)) b (LESucc (LESucc le)) nb)
noVarShiftAbove c i (UIntAdd _ a b) le (NVIntAdd na nb) = NVIntAdd (noVarShiftAbove c i a le na) (noVarShiftAbove c i b le nb)
noVarShiftAbove c i (UApp f a) le (NVApp nf na) = NVApp (noVarShiftAbove c i f le nf) (noVarShiftAbove c i a le na)
noVarShiftAbove c i (UCon _ _ as) le (NVCon nas) = NVCon (noVarShiftsAbove c i as le nas)
noVarShiftAbove c i (UNode _ _ as) le (NVNode nas) = NVNode (noVarShiftsAbove c i as le nas)
noVarShiftAbove c i (UTyApp f a) le (NVTyApp nf na) = NVTyApp (noVarShiftAbove c i f le nf) (noVarShiftAbove c i a le na)
noVarShiftAbove c i (UBind b) le (NVBind nb) = NVBind (noVarShiftAbove (Succ c) (Succ i) b (LESucc le) nb)
noVarShiftAbove c i (UNom u) le (NVNom nu) = NVNom (noVarShiftAbove c i u le nu)
noVarShiftAbove c i (UCase s alts) le (NVCase ns nal) = NVCase (noVarShiftAbove c i s le ns) (noVarShiftsAbove c i alts le nal)
noVarShiftAbove c i (UCaseLit e _ arms def) le (NVCaseLit ne na nd) =
    NVCaseLit (noVarShiftAbove c i e le ne) (noVarShiftsAbove (Succ c) (Succ i) arms (LESucc le) na) (noVarShiftAbove (Succ c) (Succ i) def (LESucc le) nd)
noVarShiftAbove c i (UCaseR s alts) le (NVCaseR ns nal) = NVCaseR (noVarShiftAbove c i s le ns) (noVarShiftsAbove c i alts le nal)
noVarShiftAbove c i (UFam _ args) le (NVFam nas) = NVFam (noVarShiftsAbove c i args le nas)
noVarShiftAbove c i (UFix b) le (NVFix nb) = NVFix (noVarShiftAbove (Succ c) (Succ i) b (LESucc le) nb)
noVarShiftAbove c i (UPrimOp1 _ _ a) le (NVPrimOp1 na) = NVPrimOp1 (noVarShiftAbove c i a le na)
noVarShiftAbove c i (UPrimOp2 _ _ a b) le (NVPrimOp2 na nb) = NVPrimOp2 (noVarShiftAbove c i a le na) (noVarShiftAbove c i b le nb)
noVarShiftAbove c i (UUSum _ a) le (NVUSum na) = NVUSum (noVarShiftAbove c i a le na)
noVarShiftAbove c i (UCaseUSum s alts) le (NVCaseUSum ns nal) = NVCaseUSum (noVarShiftAbove c i s le ns) (noVarShiftsAbove c i alts le nal)

-- | List form of 'noVarShiftAbove'.
noVarShiftsAbove :: foreach (c :: Nat) (i :: Nat) (us :: List U) -> LE (Succ c) i -> NoVarUs c us -> NoVarUs c (shiftUs i us)
noVarShiftsAbove _ _ [] _ NVNil = NVNil
noVarShiftsAbove c i (u : us) le (NVCons nu nus) = NVCons (noVarShiftAbove c i u le nu) (noVarShiftsAbove c i us le nus)

-- | Lifted thinning preserves @NoVarU Zero (eraseTy b)@.
noVarZeroLiftThin :: foreach (th :: Thin) (b :: Ty) -> NoVarU Zero (eraseTy b) -> NoVarU Zero (eraseTy (shiftTyThin (liftThin th) b))
noVarZeroLiftThin [] _ nv = nv
noVarZeroLiftThin (c : cs) b nv =
    case eraseShiftTy (Succ c) b of
        Refl -> noVarZeroLiftThin cs (shiftTy (Succ c) b) (noVarShiftAbove Zero (Succ c) (eraseTy b) (LESucc LEZero) nv)

-- | Leaf clause of 'TyEqAt'.
type TyEqLeaf :: Sig -> List Entry -> Ty -> Ty -> Type
data TyEqLeaf sig w t1 t2 where
    TEqLeaf :: tyShape t1 :~: ShLeaf -> tyShape t2 :~: ShLeaf -> LeafRel sig w t1 t2 -> TyEqLeaf sig w t1 t2

-- | Exact-type clause of 'TyEqAt' for @TMatchability@, @TMultiplicity@, and @TCon d@.
type TyEqExact :: Ty -> List Entry -> Ty -> Ty -> Type
data TyEqExact t0 w t1 t2 where
    TEqExact :: TyEqExact t0 w t0 t0

-- | Application clause of 'TyEqAt'.
type TyEqApp :: (List Entry -> Ty -> Ty -> Type) -> (List Entry -> Ty -> Ty -> Type) -> List Entry -> Ty -> Ty -> Type
data TyEqApp relF relA w t1 t2 where
    TEqApp :: relF w f1 f2 -> relA w a1 a2 -> TyEqApp relF relA w (TApp f1 a1) (TApp f2 a2)

-- | Non-dependent arrow clause of 'TyEqAt'.
type TyEqArr :: TermMode -> (List Entry -> Ty -> Ty -> Type) -> (List Entry -> Ty -> Ty -> Type) -> (List Entry -> Ty -> Ty -> Type) -> (List Entry -> Ty -> Ty -> Type) -> List Entry -> Ty -> Ty -> Type
data TyEqArr tm relMf relMp relA relB w t1 t2 where
    TEqArr ::
        relMf w mf1 mf2 ->
        relMp w mp1 mp2 ->
        relA w a1 a2 ->
        relB w b1 b2 ->
        TyEqArr tm relMf relMp relA relB w (TArr tm mf1 mp1 h1 h2 a1 b1) (TArr tm mf2 mp2 h1 h2 a2 b2)

-- | Dependent logical Pi clause of 'TyEqAt'.
type TyEqPiL :: Sig -> VisibilityClass -> (List Entry -> Ty -> Ty -> Type) -> (List Entry -> Ty -> Ty -> Type) -> List Entry -> Ty -> Ty -> Type
data TyEqPiL sig vc relMp relB w t1 t2 where
    TEqPiLRefl :: retClass vis :~: vc -> TyEqPiL sig vc relMp relB w (TPi ModeL vis mp a b) (TPi ModeL vis mp a b)
    TEqPiL ::
        forall sig vc relMp relB w v1 v2 mp1 mp2 b1 b2 dom.
        foreach (d :: Nat) ->
        retClass v1 :~: vc ->
        retClass v2 :~: vc ->
        GroundDecl sig dom d ->
        relMp w mp1 mp2 ->
        (foreach (arg :: Expr) -> GroundValue dom d arg -> relB w (instTm b1 arg) (instTm b2 arg)) ->
        TyEqPiL sig vc relMp relB w (TPi ModeL v1 mp1 (TCon d) b1) (TPi ModeL v2 mp2 (TCon d) b2)

-- | Dependent programmatic Pi clause of 'TyEqAt' (quantified over arbitrary coercion-only extensions).
type TyEqPiP :: Sig -> VisibilityClass -> (List Entry -> Ty -> Ty -> Type) -> (List Entry -> Ty -> Ty -> Type) -> List Entry -> Ty -> Ty -> Type
data TyEqPiP sig vc relMp relB w t1 t2 where
    TEqPiPRefl :: retClass vis :~: vc -> TyEqPiP sig vc relMp relB w (TPi ModeP vis mp a b) (TPi ModeP vis mp a b)
    TEqPiP ::
        forall sig vc relMp relB w v1 v2 mp1 mp2 b1 b2 dom.
        foreach (d :: Nat) ->
        retClass v1 :~: vc ->
        retClass v2 :~: vc ->
        GroundDecl sig dom d ->
        relMp w mp1 mp2 ->
        ( forall th w'.
          CoerWk th w w' ->
          foreach (i :: Expr) ->
          HasTypeM Irrel sig w' i (TCon d) ->
          relB w' (instTm (shiftTyThin (liftThin th) b1) i) (instTm (shiftTyThin (liftThin th) b2) i)
        ) ->
        TyEqPiP sig vc relMp relB w (TPi ModeP v1 mp1 (TCon d) b1) (TPi ModeP v2 mp2 (TCon d) b2)

-- | Coercion-arrow clause of 'TyEqAt'.
type TyEqCoArr :: Sig -> TyShape -> TyShape -> (List Entry -> Ty -> Ty -> Type) -> (List Entry -> Ty -> Ty -> Type) -> (List Entry -> Ty -> Ty -> Type) -> List Entry -> Ty -> Ty -> Type
data TyEqCoArr sig sh1 sh2 rel1 rel2 relB w t1 t2 where
    TEqCoArrRefl :: TyEqCoArr sig sh1 sh2 rel1 rel2 relB w (TCoArr k1 k2 l r b) (TCoArr k1 k2 l r b)
    TEqCoArr ::
        NoVarU Zero (eraseTy b1) ->
        NoVarU Zero (eraseTy b2) ->
        rel1 w l1 l2 ->
        rel2 w r1 r2 ->
        ( sh1 :~: sh2 ->
          forall th w'.
          CoerWk th w w' ->
          rel1 w' (shiftTyThin th l1) (shiftTyThin th r1) ->
          foreach (c1 :: Co) (c2 :: Co) ->
          CoHas sig w' c1 (shiftTyThin th l1) (shiftTyThin th r1) ->
          CoHas sig w' c2 (shiftTyThin th l2) (shiftTyThin th r2) ->
          relB w' (instCo (shiftTyThin (liftThin th) b1) c1) (instCo (shiftTyThin (liftThin th) b2) c2)
        ) ->
        TyEqCoArr sig sh1 sh2 rel1 rel2 relB w (TCoArr k1 k1' l1 r1 b1) (TCoArr k2 k2' l2 r2 b2)

-- | Syntactic fallback clause for type formers outside fragment F.
type TyEqOther :: List Entry -> Ty -> Ty -> Type
data TyEqOther w t1 t2 where
    TEqOther :: tyShape t :~: ShOther -> TyEqOther w t t

-- | Stratified semantic type equality indexed by 'TyShape'.
type family TyEqAt (sig :: Sig) (sh :: TyShape) :: List Entry -> Ty -> Ty -> Type where
    TyEqAt sig ShLeaf = TyEqLeaf sig
    TyEqAt _ ShMatchTy = TyEqExact TMatchability
    TyEqAt _ ShMultTy = TyEqExact TMultiplicity
    TyEqAt _ (ShCon d) = TyEqExact (TCon d)
    TyEqAt sig (ShApp shF shA) = TyEqApp (TyEqAt sig shF) (TyEqAt sig shA)
    TyEqAt sig (ShArr tm shMf shMp shA shB) = TyEqArr tm (TyEqAt sig shMf) (TyEqAt sig shMp) (TyEqAt sig shA) (TyEqAt sig shB)
    TyEqAt sig (ShPi ModeL vc shMp _ shB) = TyEqPiL sig vc (TyEqAt sig shMp) (TyEqAt sig shB)
    TyEqAt sig (ShPi ModeP vc shMp _ shB) = TyEqPiP sig vc (TyEqAt sig shMp) (TyEqAt sig shB)
    TyEqAt sig (ShCoArr sh1 sh2 shB) = TyEqCoArr sig sh1 sh2 (TyEqAt sig sh1) (TyEqAt sig sh2) (TyEqAt sig shB)
    TyEqAt _ ShOther = TyEqOther

-- | Semantic equality @t1 ≈ t2@ of two closed types or leaves in a coercion-only context @w@.
type TyEq :: Sig -> List Entry -> Ty -> Ty -> Type
data TyEq sig w t1 t2 where
    MkTyEq ::
        forall sig w t1 t2.
        foreach (sh :: TyShape) ->
        tyShape t1 :~: sh ->
        tyShape t2 :~: sh ->
        TyEqAt sig sh w t1 t2 ->
        TyEq sig w t1 t2

-- | Reflexivity of 'TyEqAt' on all syntax.
tyEqReflAt :: foreach (sig :: Sig) (w :: List Entry) (t :: Ty) -> TyEqAt sig (tyShape t) w t t
tyEqReflAt _ _ (TTm _) = TEqLeaf Refl Refl leafRefl
tyEqReflAt _ _ (TPro _ _ _ _) = TEqLeaf Refl Refl leafRefl
tyEqReflAt _ _ (TVar _) = TEqLeaf Refl Refl leafRefl
tyEqReflAt _ _ TMultOne = TEqLeaf Refl Refl leafRefl
tyEqReflAt _ _ TMultMany = TEqLeaf Refl Refl leafRefl
tyEqReflAt _ _ (TMultMul _ _) = TEqLeaf Refl Refl leafRefl
tyEqReflAt _ _ TMatchability = TEqExact
tyEqReflAt _ _ TMultiplicity = TEqExact
tyEqReflAt _ _ (TCon _) = TEqExact
tyEqReflAt sig w (TApp f a) = TEqApp (tyEqReflAt sig w f) (tyEqReflAt sig w a)
tyEqReflAt sig w (TArr _ mf mp _ _ a b) =
    TEqArr (tyEqReflAt sig w mf) (tyEqReflAt sig w mp) (tyEqReflAt sig w a) (tyEqReflAt sig w b)
tyEqReflAt _ _ (TPi ModeL _ _ _ _) = TEqPiLRefl Refl
tyEqReflAt _ _ (TPi ModeP _ _ _ _) = TEqPiPRefl Refl
tyEqReflAt _ _ (TCoArr _ _ _ _ _) = TEqCoArrRefl
tyEqReflAt _ _ (TSolo _) = TEqOther Refl
tyEqReflAt _ _ (TPrim _) = TEqOther Refl
tyEqReflAt _ _ (TAll _ _ _ _) = TEqOther Refl
tyEqReflAt _ _ (TExists _ _ _) = TEqOther Refl
tyEqReflAt _ _ (TCoArrR _ _ _) = TEqOther Refl
tyEqReflAt _ _ (TCApp _ _) = TEqOther Refl
tyEqReflAt _ _ (TCast _ _) = TEqOther Refl
tyEqReflAt _ _ (THidden _) = TEqOther Refl
tyEqReflAt _ _ (TFam _ _) = TEqLeaf Refl Refl leafRefl
tyEqReflAt _ _ TSize = TEqOther Refl
tyEqReflAt _ _ TExtSize = TEqOther Refl
tyEqReflAt _ _ TSize0 = TEqOther Refl
tyEqReflAt _ _ (TSizeUp _) = TEqOther Refl
tyEqReflAt _ _ (TSizeMax _ _) = TEqOther Refl
tyEqReflAt _ _ (TSizeFin _) = TEqOther Refl
tyEqReflAt _ _ TSizeInfty = TEqOther Refl
tyEqReflAt _ _ (TSizeLt _ _ _) = TEqOther Refl
tyEqReflAt _ _ (TSizeLe _ _ _) = TEqOther Refl
tyEqReflAt _ _ (TSizeSub _ _) = TEqOther Refl
tyEqReflAt _ _ (TDelayed _ _ _ _) = TEqOther Refl
tyEqReflAt _ _ (TSizeArr _ _) = TEqOther Refl
tyEqReflAt _ _ TSort = TEqOther Refl
tyEqReflAt _ _ (TTypeHead _ _) = TEqOther Refl
tyEqReflAt _ _ TLevity = TEqOther Refl
tyEqReflAt _ _ (TLevVal _) = TEqOther Refl
tyEqReflAt _ _ TRuntimeRep = TEqOther Refl
tyEqReflAt _ _ (TRepBoxed _) = TEqOther Refl
tyEqReflAt _ _ (TRepScalar _) = TEqOther Refl
tyEqReflAt _ _ (TRepTuple _) = TEqOther Refl
tyEqReflAt _ _ (TRepSum _) = TEqOther Refl
tyEqReflAt _ _ (TStatePrim _) = TEqOther Refl
tyEqReflAt _ _ (TUnboxedTuple _ _) = TEqOther Refl
tyEqReflAt _ _ (TUnboxedSum _ _) = TEqOther Refl

-- | Reflexivity of 'TyEq' on all types.
tyEqRefl :: foreach (sig :: Sig) (w :: List Entry) (t :: Ty) -> TyEq sig w t t
tyEqRefl sig w t = MkTyEq (tyShape t) Refl Refl (tyEqReflAt sig w t)

-- | Weakening of 'TyEqAt' across any coercion-only weakening.
tyEqWkAt ::
    foreach (sig :: Sig) (sh :: TyShape) (w :: List Entry) (w' :: List Entry) (th :: Thin) (t1 :: Ty) (t2 :: Ty) ->
    CoerCtx w ->
    CoerWk th w w' ->
    TyEqAt sig sh w t1 t2 ->
    TyEqAt sig sh w' (shiftTyThin th t1) (shiftTyThin th t2)
tyEqWkAt sig ShLeaf w _ th t1 t2 cc wk (TEqLeaf s1 s2 lr) =
    case tyShapeShiftThin th t1 of
        Refl -> case tyShapeShiftThin th t2 of
            Refl -> TEqLeaf s1 s2 (leafWk sig w t1 t2 th cc wk lr)
tyEqWkAt _ ShMatchTy _ _ th _ _ _ _ TEqExact = case shiftMatchThin th of Refl -> TEqExact
tyEqWkAt _ ShMultTy _ _ th _ _ _ _ TEqExact = case shiftMultThin th of Refl -> TEqExact
tyEqWkAt _ (ShCon d) _ _ th _ _ _ _ TEqExact = case shiftConThin th d of Refl -> TEqExact
tyEqWkAt sig (ShApp shF shA) w w' th (TApp f1 a1) (TApp f2 a2) cc wk (TEqApp ef ea) =
    case shiftAppThin th f1 a1 of
        Refl -> case shiftAppThin th f2 a2 of
            Refl -> TEqApp (tyEqWkAt sig shF w w' th f1 f2 cc wk ef) (tyEqWkAt sig shA w w' th a1 a2 cc wk ea)
tyEqWkAt sig (ShArr tm shMf shMp shA shB) w w' th (TArr _ mf1 mp1 h1 h2 a1 b1) (TArr _ mf2 mp2 _ _ a2 b2) cc wk (TEqArr emf emp ea eb) =
    case shiftArrThin th tm mf1 mp1 h1 h2 a1 b1 of
        Refl -> case shiftArrThin th tm mf2 mp2 h1 h2 a2 b2 of
            Refl ->
                TEqArr
                    (tyEqWkAt sig shMf w w' th mf1 mf2 cc wk emf)
                    (tyEqWkAt sig shMp w w' th mp1 mp2 cc wk emp)
                    (tyEqWkAt sig shA w w' th a1 a2 cc wk ea)
                    (tyEqWkAt sig shB w w' th b1 b2 cc wk eb)
tyEqWkAt _ (ShPi ModeL _ _ _ _) _ _ th (TPi ModeL v mp a b) _ _ _ (TEqPiLRefl eqv) =
    case shiftPiThin th ModeL v mp a b of Refl -> TEqPiLRefl eqv
tyEqWkAt sig (ShPi ModeL _ shMp _ shB) w w' th (TPi ModeL v1 mp1 (TCon d) b1) (TPi ModeL v2 mp2 (TCon _) b2) cc wk (TEqPiL _ eqv1 eqv2 decl emp bodyFn) =
    case shiftPiThin th ModeL v1 mp1 (TCon d) b1 of
        Refl -> case shiftPiThin th ModeL v2 mp2 (TCon d) b2 of
            Refl -> case shiftConThin th d of
                Refl ->
                    TEqPiL
                        d
                        eqv1
                        eqv2
                        decl
                        (tyEqWkAt sig shMp w w' th mp1 mp2 cc wk emp)
                        ( \arg val ->
                            case shiftGroundValueThin th d val of
                                Refl -> case shiftTyThinInstTm th b1 arg of
                                    Refl -> case shiftTyThinInstTm th b2 arg of
                                        Refl -> tyEqWkAt sig shB w w' th (instTm b1 arg) (instTm b2 arg) cc wk (bodyFn arg val)
                        )
tyEqWkAt _ (ShPi ModeP _ _ _ _) _ _ th (TPi ModeP v mp a b) _ _ _ (TEqPiPRefl eqv) =
    case shiftPiThin th ModeP v mp a b of Refl -> TEqPiPRefl eqv
tyEqWkAt sig (ShPi ModeP _ shMp _ shB) w w' th (TPi ModeP v1 mp1 (TCon d) b1) (TPi ModeP v2 mp2 (TCon _) b2) cc wk (TEqPiP _ eqv1 eqv2 decl emp bodyFn) =
    case shiftPiThin th ModeP v1 mp1 (TCon d) b1 of
        Refl -> case shiftPiThin th ModeP v2 mp2 (TCon d) b2 of
            Refl -> case shiftConThin th d of
                Refl ->
                    TEqPiP
                        d
                        eqv1
                        eqv2
                        decl
                        (tyEqWkAt sig shMp w w' th mp1 mp2 cc wk emp)
                        ( \wk2 i di ->
                            case thinOfWk wk2 of
                                Is th2 -> case liftThinAppend th th2 of
                                    Refl -> case shiftTyThinAppend (liftThin th) (liftThin th2) b1 of
                                        Refl -> case shiftTyThinAppend (liftThin th) (liftThin th2) b2 of
                                            Refl -> bodyFn (coerWkComp wk wk2) i di
                        )
tyEqWkAt _ (ShCoArr _ _ _) _ _ th (TCoArr k1 k2 l r b) _ _ _ TEqCoArrRefl =
    case shiftCoArrThin th k1 k2 l r b of Refl -> TEqCoArrRefl
tyEqWkAt sig (ShCoArr sh1 sh2 shB) w w' th (TCoArr k1 k1' l1 r1 b1) (TCoArr k2 k2' l2 r2 b2) cc wk (TEqCoArr nv1 nv2 el er bodyFn) =
    case shiftCoArrThin th k1 k1' l1 r1 b1 of
        Refl -> case shiftCoArrThin th k2 k2' l2 r2 b2 of
            Refl ->
                TEqCoArr
                    (noVarZeroLiftThin th b1 nv1)
                    (noVarZeroLiftThin th b2 nv2)
                    (tyEqWkAt sig sh1 w w' th l1 l2 cc wk el)
                    (tyEqWkAt sig sh2 w w' th r1 r2 cc wk er)
                    ( \eqSh wk2 lr' c1 c2 dc1 dc2 ->
                        case thinOfWk wk2 of
                            Is th2 -> case shiftTyThinAppend th th2 l1 of
                                Refl -> case shiftTyThinAppend th th2 r1 of
                                    Refl -> case shiftTyThinAppend th th2 l2 of
                                        Refl -> case shiftTyThinAppend th th2 r2 of
                                            Refl -> case liftThinAppend th th2 of
                                                Refl -> case shiftTyThinAppend (liftThin th) (liftThin th2) b1 of
                                                    Refl -> case shiftTyThinAppend (liftThin th) (liftThin th2) b2 of
                                                        Refl -> bodyFn eqSh (coerWkComp wk wk2) lr' c1 c2 dc1 dc2
                    )
tyEqWkAt _ ShOther _ _ th t _ _ _ (TEqOther eqSh) = case tyShapeShiftThin th t of Refl -> TEqOther eqSh

-- | Helper: thinning @TMatchability@ is the identity.
shiftMatchThin :: foreach (th :: Thin) -> shiftTyThin th TMatchability :~: TMatchability
shiftMatchThin [] = Refl
shiftMatchThin (_ : cs) = shiftMatchThin cs

-- | Helper: thinning @TMultiplicity@ is the identity.
shiftMultThin :: foreach (th :: Thin) -> shiftTyThin th TMultiplicity :~: TMultiplicity
shiftMultThin [] = Refl
shiftMultThin (_ : cs) = shiftMultThin cs

-- | Helper: thinning @TCon d@ is the identity.
shiftConThin :: foreach (th :: Thin) (d :: Nat) -> shiftTyThin th (TCon d) :~: TCon d
shiftConThin [] _ = Refl
shiftConThin (_ : cs) d = shiftConThin cs d

-- | Helper: thinning distributes through 'TApp'.
shiftAppThin :: foreach (th :: Thin) (f :: Ty) (a :: Ty) -> shiftTyThin th (TApp f a) :~: TApp (shiftTyThin th f) (shiftTyThin th a)
shiftAppThin [] _ _ = Refl
shiftAppThin (c : cs) f a = shiftAppThin cs (shiftTy c f) (shiftTy c a)

-- | Helper: thinning distributes through 'TArr'.
shiftArrThin ::
    foreach (th :: Thin) (tm :: TermMode) (mf :: Ty) (mp :: Ty) (h1 :: Ty) (h2 :: Ty) (a :: Ty) (b :: Ty) ->
    shiftTyThin th (TArr tm mf mp h1 h2 a b) :~: TArr tm (shiftTyThin th mf) (shiftTyThin th mp) (shiftTyThin th h1) (shiftTyThin th h2) (shiftTyThin th a) (shiftTyThin th b)
shiftArrThin [] _ _ _ _ _ _ _ = Refl
shiftArrThin (c : cs) tm mf mp h1 h2 a b = shiftArrThin cs tm (shiftTy c mf) (shiftTy c mp) (shiftTy c h1) (shiftTy c h2) (shiftTy c a) (shiftTy c b)

-- | Helper: thinning distributes through 'TPi'.
shiftPiThin ::
    foreach (th :: Thin) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (b :: Ty) ->
    shiftTyThin th (TPi tm vis mp a b) :~: TPi tm vis (shiftTyThin th mp) (shiftTyThin th a) (shiftTyThin (liftThin th) b)
shiftPiThin [] _ _ _ _ _ = Refl
shiftPiThin (c : cs) tm vis mp a b = shiftPiThin cs tm vis (shiftTy c mp) (shiftTy c a) (shiftTy (Succ c) b)

-- | Helper: thinning distributes through 'TCoArr'.
shiftCoArrThin ::
    foreach (th :: Thin) (k1 :: Kind) (k2 :: Kind) (l :: Ty) (r :: Ty) (b :: Ty) ->
    shiftTyThin th (TCoArr k1 k2 l r b) :~: TCoArr (shiftKindThin th k1) (shiftKindThin th k2) (shiftTyThin th l) (shiftTyThin th r) (shiftTyThin (liftThin th) b)
shiftCoArrThin [] _ _ _ _ _ = Refl
shiftCoArrThin (c : cs) k1 k2 l r b = shiftCoArrThin cs (shiftKind c k1) (shiftKind c k2) (shiftTy c l) (shiftTy c r) (shiftTy (Succ c) b)

-- | Helper: 'liftThin' distributes over 'appendThin'.
liftThinAppend :: foreach (th1 :: Thin) (th2 :: Thin) -> liftThin (appendThin th1 th2) :~: appendThin (liftThin th1) (liftThin th2)
liftThinAppend [] _ = Refl
liftThinAppend (_ : cs) th2 = case liftThinAppend cs th2 of Refl -> Refl

-- | Helper: canonical ground values are closed, so shifting them is the identity.
shiftGroundValueOne :: foreach (c :: Nat) (d :: Nat) -> GroundValue dom d arg -> shiftE c arg :~: arg
shiftGroundValueOne _ _ (NatValue Zero) = Refl
shiftGroundValueOne c d (NatValue (Succ n)) = case shiftGroundValueOne c d (NatValue n) of Refl -> Refl
shiftGroundValueOne _ _ BoolFalse = Refl
shiftGroundValueOne _ _ BoolTrue = Refl

-- | Thinning leaves every canonical ground value unchanged.
shiftGroundValueThin :: foreach (th :: Thin) (d :: Nat) -> GroundValue dom d arg -> shiftEThin th arg :~: arg
shiftGroundValueThin [] _ _ = Refl
shiftGroundValueThin (c : cs) d val = case shiftGroundValueOne c d val of
    Refl -> shiftGroundValueThin cs d val

-- | Weakening of 'TyEq' across any coercion-only weakening.
tyEqWk ::
    foreach (sig :: Sig) (w :: List Entry) (w' :: List Entry) (th :: Thin) (t1 :: Ty) (t2 :: Ty) ->
    CoerCtx w ->
    CoerWk th w w' ->
    TyEq sig w t1 t2 ->
    TyEq sig w' (shiftTyThin th t1) (shiftTyThin th t2)
tyEqWk sig w w' th t1 t2 cc wk (MkTyEq sh s1 s2 eq) =
    case tyShapeShiftThin th t1 of
        Refl -> case tyShapeShiftThin th t2 of
            Refl -> MkTyEq sh s1 s2 (tyEqWkAt sig sh w w' th t1 t2 cc wk eq)

-- | Commute @shiftTy (Succ Zero)@ past a doubly-lifted thinning.
shiftTyThinLiftOne ::
    foreach (th :: Thin) (b :: Ty) ->
    shiftTyThin (liftThin (liftThin th)) (shiftTy (Succ Zero) b) :~: shiftTy (Succ Zero) (shiftTyThin (liftThin th) b)
shiftTyThinLiftOne [] _ = Refl
shiftTyThinLiftOne (c : cs) b =
    case shiftShiftTy @(Succ Zero) @(Succ c) (LESucc LEZero) b of
        Refl -> shiftTyThinLiftOne cs (shiftTy (Succ c) b)

-- | Strengthening of 'TyEqAt' across any single top coercion insertion.
tyEqStrengthenTopAt ::
    foreach (sig :: Sig) (sh :: TyShape) (w :: List Entry) (a :: Ty) (b :: Ty) (t1 :: Ty) (t2 :: Ty) ->
    CoerCtx w ->
    TyEqAt sig sh (ECoer a b : w) (shiftTy Zero t1) (shiftTy Zero t2) ->
    TyEqAt sig sh w t1 t2
tyEqStrengthenTopAt sig ShLeaf w a b t1 t2 cc (TEqLeaf s1 s2 lr) =
    case tyShapeShift Zero t1 of
        Refl -> case tyShapeShift Zero t2 of
            Refl -> TEqLeaf s1 s2 (leafStrengthen sig w t1 t2 [Zero] cc (coerWkTop a b w) lr)
tyEqStrengthenTopAt _ ShMatchTy _ _ _ t1 t2 _ TEqExact = case shiftTyInj Zero t1 TMatchability Refl of
    Refl -> case shiftTyInj Zero t2 TMatchability Refl of Refl -> TEqExact
tyEqStrengthenTopAt _ ShMultTy _ _ _ t1 t2 _ TEqExact = case shiftTyInj Zero t1 TMultiplicity Refl of
    Refl -> case shiftTyInj Zero t2 TMultiplicity Refl of Refl -> TEqExact
tyEqStrengthenTopAt _ (ShCon d) _ _ _ t1 t2 _ TEqExact = case shiftTyInj Zero t1 (TCon d) Refl of
    Refl -> case shiftTyInj Zero t2 (TCon d) Refl of Refl -> TEqExact
tyEqStrengthenTopAt sig (ShApp shF shA) w a b t1 t2 cc eq = case eq of
    TEqApp ef ea -> case shiftTyAppInv Zero t1 Refl of
        IsApp f1 a1 Refl -> case shiftTyAppInv Zero t2 Refl of
            IsApp f2 a2 Refl ->
                TEqApp
                    (tyEqStrengthenTopAt sig shF w a b f1 f2 cc ef)
                    (tyEqStrengthenTopAt sig shA w a b a1 a2 cc ea)
tyEqStrengthenTopAt sig (ShArr tm shMf shMp shA shB) w a b t1 t2 cc eq = case eq of
    TEqArr emf emp ea eb -> case shiftTyArrInv Zero t1 Refl of
        IsArr _ mf1 mp1 h11 h21 a1 b1 Refl -> case shiftTyArrInv Zero t2 Refl of
            IsArr _ mf2 mp2 h12 h22 a2 b2 Refl ->
                case shiftTyInj Zero h11 h12 Refl of
                    Refl -> case shiftTyInj Zero h21 h22 Refl of
                        Refl ->
                            TEqArr
                                (tyEqStrengthenTopAt sig shMf w a b mf1 mf2 cc emf)
                                (tyEqStrengthenTopAt sig shMp w a b mp1 mp2 cc emp)
                                (tyEqStrengthenTopAt sig shA w a b a1 a2 cc ea)
                                (tyEqStrengthenTopAt sig shB w a b b1 b2 cc eb)
tyEqStrengthenTopAt sig (ShPi ModeL _ shMp _ shB) w a b t1 t2 cc eq = case eq of
    TEqPiLRefl eqv -> case shiftTyInj Zero t1 t2 Refl of
        Refl -> case shiftTyPiInv Zero t1 Refl of
            IsPi _ _ _ _ _ Refl -> TEqPiLRefl eqv
    TEqPiL d eqv1 eqv2 decl emp bodyFn -> case shiftTyPiInv Zero t1 Refl of
        IsPi _ _ mp1 d1 b1 Refl -> case shiftTyPiInv Zero t2 Refl of
            IsPi _ _ mp2 d2 b2 Refl -> case shiftTyInj Zero d1 (TCon d) Refl of
                Refl -> case shiftTyInj Zero d2 (TCon d) Refl of
                    Refl ->
                        TEqPiL
                            d
                            eqv1
                            eqv2
                            decl
                            (tyEqStrengthenTopAt sig shMp w a b mp1 mp2 cc emp)
                            ( \arg val ->
                                case shiftGroundValueOne Zero d val of
                                    Refl -> case shiftTyThinInstTm [Zero] b1 arg of
                                        Refl -> case shiftTyThinInstTm [Zero] b2 arg of
                                            Refl -> tyEqStrengthenTopAt sig shB w a b (instTm b1 arg) (instTm b2 arg) cc (bodyFn arg val)
                            )
tyEqStrengthenTopAt sig (ShPi ModeP _ shMp _ shB) w a b t1 t2 cc eq = case eq of
    TEqPiPRefl eqv -> case shiftTyInj Zero t1 t2 Refl of
        Refl -> case shiftTyPiInv Zero t1 Refl of
            IsPi _ _ _ _ _ Refl -> TEqPiPRefl eqv
    TEqPiP d eqv1 eqv2 decl emp bodyFn -> case shiftTyPiInv Zero t1 Refl of
        IsPi _ _ mp1 d1 b1 Refl -> case shiftTyPiInv Zero t2 Refl of
            IsPi _ _ mp2 d2 b2 Refl -> case shiftTyInj Zero d1 (TCon d) Refl of
                Refl -> case shiftTyInj Zero d2 (TCon d) Refl of
                    Refl ->
                        TEqPiP
                            d
                            eqv1
                            eqv2
                            decl
                            (tyEqStrengthenTopAt sig shMp w a b mp1 mp2 cc emp)
                            ( \wk2 i di ->
                                case thinOfWk wk2 of
                                    Is th2 -> case targetOf w wk2 of
                                        Is w2 ->
                                            let cc2 = coerWkTarget cc wk2
                                                a2 = shiftTyThin th2 a
                                                b2' = shiftTyThin th2 b
                                                wkTop2 = coerWkTop a2 b2' w2
                                                wkLift = coerWkLift (ECoer a b) wk2
                                                di' = coerWkTy sig w2 i wkTop2 di
                                             in case shiftEntryCoerThin th2 a b of
                                                    Refl -> case shiftTyThinLiftOne th2 b1 of
                                                        Refl -> case shiftTyThinLiftOne th2 b2 of
                                                            Refl -> case shiftTyThinInstTm [Zero] (shiftTyThin (liftThin th2) b1) i of
                                                                Refl -> case shiftTyThinInstTm [Zero] (shiftTyThin (liftThin th2) b2) i of
                                                                    Refl ->
                                                                        tyEqStrengthenTopAt
                                                                            sig
                                                                            shB
                                                                            w2
                                                                            a2
                                                                            b2'
                                                                            (instTm (shiftTyThin (liftThin th2) b1) i)
                                                                            (instTm (shiftTyThin (liftThin th2) b2) i)
                                                                            cc2
                                                                            (bodyFn wkLift (shiftE Zero i) di')
                            )
tyEqStrengthenTopAt sig (ShCoArr sh1 sh2 shB) w a b t1 t2 cc eq = case eq of
    TEqCoArrRefl -> case shiftTyInj Zero t1 t2 Refl of
        Refl -> case shiftTyCoArrInv Zero t1 Refl of
            IsCoArr _ _ _ _ _ Refl -> TEqCoArrRefl
    TEqCoArr nv1 nv2 el er bodyFn -> case shiftTyCoArrInv Zero t1 Refl of
        IsCoArr _ _ l1 r1 b1 Refl -> case shiftTyCoArrInv Zero t2 Refl of
            IsCoArr _ _ l2 r2 b2 Refl ->
                TEqCoArr
                    (noVarUnshiftZero (eraseTy b1) (case eraseShiftTy (Succ Zero) b1 of Refl -> nv1))
                    (noVarUnshiftZero (eraseTy b2) (case eraseShiftTy (Succ Zero) b2 of Refl -> nv2))
                    (tyEqStrengthenTopAt sig sh1 w a b l1 l2 cc el)
                    (tyEqStrengthenTopAt sig sh2 w a b r1 r2 cc er)
                    ( \eqSh wk2 lr2 c1 c2 dc1 dc2 ->
                        case thinOfWk wk2 of
                            Is th2 -> case targetOf w wk2 of
                                Is w2 ->
                                    let cc2 = coerWkTarget cc wk2
                                        a2 = shiftTyThin th2 a
                                        b2' = shiftTyThin th2 b
                                        wkTop2 = coerWkTop a2 b2' w2
                                        wkLift = coerWkLift (ECoer a b) wk2
                                        lrTop = tyEqWkAt sig sh1 w2 (ECoer a2 b2' : w2) [Zero] (shiftTyThin th2 l1) (shiftTyThin th2 r1) cc2 wkTop2 lr2
                                        dc1' = coerWkCo sig w2 c1 wkTop2 dc1
                                        dc2' = coerWkCo sig w2 c2 wkTop2 dc2
                                     in case shiftEntryCoerThin th2 a b of
                                            Refl -> case shiftTyThinLiftZero th2 l1 of
                                                Refl -> case shiftTyThinLiftZero th2 r1 of
                                                    Refl -> case shiftTyThinLiftZero th2 l2 of
                                                        Refl -> case shiftTyThinLiftZero th2 r2 of
                                                            Refl -> case shiftTyThinLiftOne th2 b1 of
                                                                Refl -> case shiftTyThinLiftOne th2 b2 of
                                                                    Refl -> case shiftTyThinInstCo [Zero] (shiftTyThin (liftThin th2) b1) c1 of
                                                                        Refl -> case shiftTyThinInstCo [Zero] (shiftTyThin (liftThin th2) b2) c2 of
                                                                            Refl ->
                                                                                tyEqStrengthenTopAt
                                                                                    sig
                                                                                    shB
                                                                                    w2
                                                                                    a2
                                                                                    b2'
                                                                                    (instCo (shiftTyThin (liftThin th2) b1) c1)
                                                                                    (instCo (shiftTyThin (liftThin th2) b2) c2)
                                                                                    cc2
                                                                                    (bodyFn eqSh wkLift lrTop (shiftCo Zero c1) (shiftCo Zero c2) dc1' dc2')
                    )
tyEqStrengthenTopAt _ ShOther _ _ _ t1 t2 _ (TEqOther eqSh) =
    case shiftTyInj Zero t1 t2 Refl of
        Refl -> case tyShapeShift Zero t1 of Refl -> TEqOther eqSh

-- | Injectivity of 'shiftTy' at one cutoff.
shiftTyInj :: foreach (c :: Nat) (t1 :: Ty) (t2 :: Ty) -> shiftTy c t1 :~: shiftTy c t2 -> t1 :~: t2
shiftTyInj c t1 t2 eq =
    let dummy = coerRepl (CoRefl unitBody)
     in case substShiftTy c dummy t1 of
            Refl -> case substShiftTy c dummy t2 of
                Refl -> case eq of Refl -> Refl

-- | Inversion of @shiftTy c t = TApp f a@.
type IsApp :: Nat -> Ty -> Ty -> Ty -> Type
data IsApp c t f a where
    IsApp :: forall c t. foreach (f0 :: Ty) (a0 :: Ty) -> t :~: TApp f0 a0 -> IsApp c t (shiftTy c f0) (shiftTy c a0)

-- | If @shiftTy c t@ is a 'TApp', then @t@ is a 'TApp'.
shiftTyAppInv :: foreach (c :: Nat) (t :: Ty) -> shiftTy c t :~: TApp f a -> IsApp c t f a
shiftTyAppInv _ (TApp f0 a0) Refl = IsApp f0 a0 Refl
shiftTyAppInv _ (TTm _) eq = case eq of {}
shiftTyAppInv _ (TPro _ _ _ _) eq = case eq of {}
shiftTyAppInv _ (TVar _) eq = case eq of {}
shiftTyAppInv _ TMultOne eq = case eq of {}
shiftTyAppInv _ TMultMany eq = case eq of {}
shiftTyAppInv _ (TMultMul _ _) eq = case eq of {}
shiftTyAppInv _ TMatchability eq = case eq of {}
shiftTyAppInv _ TMultiplicity eq = case eq of {}
shiftTyAppInv _ (TCon _) eq = case eq of {}
shiftTyAppInv _ (TArr _ _ _ _ _ _ _) eq = case eq of {}
shiftTyAppInv _ (TPi _ _ _ _ _) eq = case eq of {}
shiftTyAppInv _ (TCoArr _ _ _ _ _) eq = case eq of {}
shiftTyAppInv _ (TSolo _) eq = case eq of {}
shiftTyAppInv _ (TPrim _) eq = case eq of {}
shiftTyAppInv _ (TAll _ _ _ _) eq = case eq of {}
shiftTyAppInv _ (TExists _ _ _) eq = case eq of {}
shiftTyAppInv _ (TCoArrR _ _ _) eq = case eq of {}
shiftTyAppInv _ (TCApp _ _) eq = case eq of {}
shiftTyAppInv _ (TCast _ _) eq = case eq of {}
shiftTyAppInv _ (THidden _) eq = case eq of {}
shiftTyAppInv _ (TFam _ _) eq = case eq of {}
shiftTyAppInv _ TSize eq = case eq of {}
shiftTyAppInv _ TExtSize eq = case eq of {}
shiftTyAppInv _ TSize0 eq = case eq of {}
shiftTyAppInv _ (TSizeUp _) eq = case eq of {}
shiftTyAppInv _ (TSizeMax _ _) eq = case eq of {}
shiftTyAppInv _ (TSizeFin _) eq = case eq of {}
shiftTyAppInv _ TSizeInfty eq = case eq of {}
shiftTyAppInv _ (TSizeLt _ _ _) eq = case eq of {}
shiftTyAppInv _ (TSizeLe _ _ _) eq = case eq of {}
shiftTyAppInv _ (TSizeSub _ _) eq = case eq of {}
shiftTyAppInv _ (TDelayed _ _ _ _) eq = case eq of {}
shiftTyAppInv _ (TSizeArr _ _) eq = case eq of {}
shiftTyAppInv _ TSort eq = case eq of {}
shiftTyAppInv _ (TTypeHead _ _) eq = case eq of {}
shiftTyAppInv _ TLevity eq = case eq of {}
shiftTyAppInv _ (TLevVal _) eq = case eq of {}
shiftTyAppInv _ TRuntimeRep eq = case eq of {}
shiftTyAppInv _ (TRepBoxed _) eq = case eq of {}
shiftTyAppInv _ (TRepScalar _) eq = case eq of {}
shiftTyAppInv _ (TRepTuple _) eq = case eq of {}
shiftTyAppInv _ (TRepSum _) eq = case eq of {}
shiftTyAppInv _ (TStatePrim _) eq = case eq of {}
shiftTyAppInv _ (TUnboxedTuple _ _) eq = case eq of {}
shiftTyAppInv _ (TUnboxedSum _ _) eq = case eq of {}

-- | Inversion of @shiftTy c t = TArr tm mf mp h1 h2 a b@.
type IsArr :: Nat -> Ty -> TermMode -> Ty -> Ty -> Ty -> Ty -> Ty -> Ty -> Type
data IsArr c t tm mf mp h1 h2 a b where
    IsArr ::
        forall c t.
        foreach (tm0 :: TermMode) (mf0 :: Ty) (mp0 :: Ty) (h10 :: Ty) (h20 :: Ty) (a0 :: Ty) (b0 :: Ty) ->
        t :~: TArr tm0 mf0 mp0 h10 h20 a0 b0 ->
        IsArr c t tm0 (shiftTy c mf0) (shiftTy c mp0) (shiftTy c h10) (shiftTy c h20) (shiftTy c a0) (shiftTy c b0)

-- | If @shiftTy c t@ is a 'TArr', then @t@ is a 'TArr'.
shiftTyArrInv :: foreach (c :: Nat) (t :: Ty) -> shiftTy c t :~: TArr tm mf mp h1 h2 a b -> IsArr c t tm mf mp h1 h2 a b
shiftTyArrInv _ (TArr tm0 mf0 mp0 h10 h20 a0 b0) Refl = IsArr tm0 mf0 mp0 h10 h20 a0 b0 Refl
shiftTyArrInv _ (TTm _) eq = case eq of {}
shiftTyArrInv _ (TPro _ _ _ _) eq = case eq of {}
shiftTyArrInv _ (TVar _) eq = case eq of {}
shiftTyArrInv _ TMultOne eq = case eq of {}
shiftTyArrInv _ TMultMany eq = case eq of {}
shiftTyArrInv _ (TMultMul _ _) eq = case eq of {}
shiftTyArrInv _ TMatchability eq = case eq of {}
shiftTyArrInv _ TMultiplicity eq = case eq of {}
shiftTyArrInv _ (TCon _) eq = case eq of {}
shiftTyArrInv _ (TApp _ _) eq = case eq of {}
shiftTyArrInv _ (TPi _ _ _ _ _) eq = case eq of {}
shiftTyArrInv _ (TCoArr _ _ _ _ _) eq = case eq of {}
shiftTyArrInv _ (TSolo _) eq = case eq of {}
shiftTyArrInv _ (TPrim _) eq = case eq of {}
shiftTyArrInv _ (TAll _ _ _ _) eq = case eq of {}
shiftTyArrInv _ (TExists _ _ _) eq = case eq of {}
shiftTyArrInv _ (TCoArrR _ _ _) eq = case eq of {}
shiftTyArrInv _ (TCApp _ _) eq = case eq of {}
shiftTyArrInv _ (TCast _ _) eq = case eq of {}
shiftTyArrInv _ (THidden _) eq = case eq of {}
shiftTyArrInv _ (TFam _ _) eq = case eq of {}
shiftTyArrInv _ TSize eq = case eq of {}
shiftTyArrInv _ TExtSize eq = case eq of {}
shiftTyArrInv _ TSize0 eq = case eq of {}
shiftTyArrInv _ (TSizeUp _) eq = case eq of {}
shiftTyArrInv _ (TSizeMax _ _) eq = case eq of {}
shiftTyArrInv _ (TSizeFin _) eq = case eq of {}
shiftTyArrInv _ TSizeInfty eq = case eq of {}
shiftTyArrInv _ (TSizeLt _ _ _) eq = case eq of {}
shiftTyArrInv _ (TSizeLe _ _ _) eq = case eq of {}
shiftTyArrInv _ (TSizeSub _ _) eq = case eq of {}
shiftTyArrInv _ (TDelayed _ _ _ _) eq = case eq of {}
shiftTyArrInv _ (TSizeArr _ _) eq = case eq of {}
shiftTyArrInv _ TSort eq = case eq of {}
shiftTyArrInv _ (TTypeHead _ _) eq = case eq of {}
shiftTyArrInv _ TLevity eq = case eq of {}
shiftTyArrInv _ (TLevVal _) eq = case eq of {}
shiftTyArrInv _ TRuntimeRep eq = case eq of {}
shiftTyArrInv _ (TRepBoxed _) eq = case eq of {}
shiftTyArrInv _ (TRepScalar _) eq = case eq of {}
shiftTyArrInv _ (TRepTuple _) eq = case eq of {}
shiftTyArrInv _ (TRepSum _) eq = case eq of {}
shiftTyArrInv _ (TStatePrim _) eq = case eq of {}
shiftTyArrInv _ (TUnboxedTuple _ _) eq = case eq of {}
shiftTyArrInv _ (TUnboxedSum _ _) eq = case eq of {}

-- | Inversion of @shiftTy c t = TPi tm vis mp a b@.
type IsPi :: Nat -> Ty -> TermMode -> RetVis -> Ty -> Ty -> Ty -> Type
data IsPi c t tm vis mp a b where
    IsPi ::
        forall c t.
        foreach (tm0 :: TermMode) (v0 :: RetVis) (mp0 :: Ty) (a0 :: Ty) (b0 :: Ty) ->
        t :~: TPi tm0 v0 mp0 a0 b0 ->
        IsPi c t tm0 v0 (shiftTy c mp0) (shiftTy c a0) (shiftTy (Succ c) b0)

-- | If @shiftTy c t@ is a 'TPi', then @t@ is a 'TPi'.
shiftTyPiInv :: foreach (c :: Nat) (t :: Ty) -> shiftTy c t :~: TPi tm vis mp a b -> IsPi c t tm vis mp a b
shiftTyPiInv _ (TPi tm0 v0 mp0 a0 b0) Refl = IsPi tm0 v0 mp0 a0 b0 Refl
shiftTyPiInv _ (TTm _) eq = case eq of {}
shiftTyPiInv _ (TPro _ _ _ _) eq = case eq of {}
shiftTyPiInv _ (TVar _) eq = case eq of {}
shiftTyPiInv _ TMultOne eq = case eq of {}
shiftTyPiInv _ TMultMany eq = case eq of {}
shiftTyPiInv _ (TMultMul _ _) eq = case eq of {}
shiftTyPiInv _ TMatchability eq = case eq of {}
shiftTyPiInv _ TMultiplicity eq = case eq of {}
shiftTyPiInv _ (TCon _) eq = case eq of {}
shiftTyPiInv _ (TApp _ _) eq = case eq of {}
shiftTyPiInv _ (TArr _ _ _ _ _ _ _) eq = case eq of {}
shiftTyPiInv _ (TCoArr _ _ _ _ _) eq = case eq of {}
shiftTyPiInv _ (TSolo _) eq = case eq of {}
shiftTyPiInv _ (TPrim _) eq = case eq of {}
shiftTyPiInv _ (TAll _ _ _ _) eq = case eq of {}
shiftTyPiInv _ (TExists _ _ _) eq = case eq of {}
shiftTyPiInv _ (TCoArrR _ _ _) eq = case eq of {}
shiftTyPiInv _ (TCApp _ _) eq = case eq of {}
shiftTyPiInv _ (TCast _ _) eq = case eq of {}
shiftTyPiInv _ (THidden _) eq = case eq of {}
shiftTyPiInv _ (TFam _ _) eq = case eq of {}
shiftTyPiInv _ TSize eq = case eq of {}
shiftTyPiInv _ TExtSize eq = case eq of {}
shiftTyPiInv _ TSize0 eq = case eq of {}
shiftTyPiInv _ (TSizeUp _) eq = case eq of {}
shiftTyPiInv _ (TSizeMax _ _) eq = case eq of {}
shiftTyPiInv _ (TSizeFin _) eq = case eq of {}
shiftTyPiInv _ TSizeInfty eq = case eq of {}
shiftTyPiInv _ (TSizeLt _ _ _) eq = case eq of {}
shiftTyPiInv _ (TSizeLe _ _ _) eq = case eq of {}
shiftTyPiInv _ (TSizeSub _ _) eq = case eq of {}
shiftTyPiInv _ (TDelayed _ _ _ _) eq = case eq of {}
shiftTyPiInv _ (TSizeArr _ _) eq = case eq of {}
shiftTyPiInv _ TSort eq = case eq of {}
shiftTyPiInv _ (TTypeHead _ _) eq = case eq of {}
shiftTyPiInv _ TLevity eq = case eq of {}
shiftTyPiInv _ (TLevVal _) eq = case eq of {}
shiftTyPiInv _ TRuntimeRep eq = case eq of {}
shiftTyPiInv _ (TRepBoxed _) eq = case eq of {}
shiftTyPiInv _ (TRepScalar _) eq = case eq of {}
shiftTyPiInv _ (TRepTuple _) eq = case eq of {}
shiftTyPiInv _ (TRepSum _) eq = case eq of {}
shiftTyPiInv _ (TStatePrim _) eq = case eq of {}
shiftTyPiInv _ (TUnboxedTuple _ _) eq = case eq of {}
shiftTyPiInv _ (TUnboxedSum _ _) eq = case eq of {}

-- | Inversion of @shiftTy c t = TCoArr k1 k2 l r b@.
type IsCoArr :: Nat -> Ty -> Kind -> Kind -> Ty -> Ty -> Ty -> Type
data IsCoArr c t k1 k2 l r b where
    IsCoArr ::
        forall c t.
        foreach (k10 :: Kind) (k20 :: Kind) (l0 :: Ty) (r0 :: Ty) (b0 :: Ty) ->
        t :~: TCoArr k10 k20 l0 r0 b0 ->
        IsCoArr c t (shiftKind c k10) (shiftKind c k20) (shiftTy c l0) (shiftTy c r0) (shiftTy (Succ c) b0)

-- | If @shiftTy c t@ is a 'TCoArr', then @t@ is a 'TCoArr'.
shiftTyCoArrInv :: foreach (c :: Nat) (t :: Ty) -> shiftTy c t :~: TCoArr k1 k2 l r b -> IsCoArr c t k1 k2 l r b
shiftTyCoArrInv _ (TCoArr k10 k20 l0 r0 b0) Refl = IsCoArr k10 k20 l0 r0 b0 Refl
shiftTyCoArrInv _ (TTm _) eq = case eq of {}
shiftTyCoArrInv _ (TPro _ _ _ _) eq = case eq of {}
shiftTyCoArrInv _ (TVar _) eq = case eq of {}
shiftTyCoArrInv _ TMultOne eq = case eq of {}
shiftTyCoArrInv _ TMultMany eq = case eq of {}
shiftTyCoArrInv _ (TMultMul _ _) eq = case eq of {}
shiftTyCoArrInv _ TMatchability eq = case eq of {}
shiftTyCoArrInv _ TMultiplicity eq = case eq of {}
shiftTyCoArrInv _ (TCon _) eq = case eq of {}
shiftTyCoArrInv _ (TApp _ _) eq = case eq of {}
shiftTyCoArrInv _ (TArr _ _ _ _ _ _ _) eq = case eq of {}
shiftTyCoArrInv _ (TPi _ _ _ _ _) eq = case eq of {}
shiftTyCoArrInv _ (TSolo _) eq = case eq of {}
shiftTyCoArrInv _ (TPrim _) eq = case eq of {}
shiftTyCoArrInv _ (TAll _ _ _ _) eq = case eq of {}
shiftTyCoArrInv _ (TExists _ _ _) eq = case eq of {}
shiftTyCoArrInv _ (TCoArrR _ _ _) eq = case eq of {}
shiftTyCoArrInv _ (TCApp _ _) eq = case eq of {}
shiftTyCoArrInv _ (TCast _ _) eq = case eq of {}
shiftTyCoArrInv _ (THidden _) eq = case eq of {}
shiftTyCoArrInv _ (TFam _ _) eq = case eq of {}
shiftTyCoArrInv _ TSize eq = case eq of {}
shiftTyCoArrInv _ TExtSize eq = case eq of {}
shiftTyCoArrInv _ TSize0 eq = case eq of {}
shiftTyCoArrInv _ (TSizeUp _) eq = case eq of {}
shiftTyCoArrInv _ (TSizeMax _ _) eq = case eq of {}
shiftTyCoArrInv _ (TSizeFin _) eq = case eq of {}
shiftTyCoArrInv _ TSizeInfty eq = case eq of {}
shiftTyCoArrInv _ (TSizeLt _ _ _) eq = case eq of {}
shiftTyCoArrInv _ (TSizeLe _ _ _) eq = case eq of {}
shiftTyCoArrInv _ (TSizeSub _ _) eq = case eq of {}
shiftTyCoArrInv _ (TDelayed _ _ _ _) eq = case eq of {}
shiftTyCoArrInv _ (TSizeArr _ _) eq = case eq of {}
shiftTyCoArrInv _ TSort eq = case eq of {}
shiftTyCoArrInv _ (TTypeHead _ _) eq = case eq of {}
shiftTyCoArrInv _ TLevity eq = case eq of {}
shiftTyCoArrInv _ (TLevVal _) eq = case eq of {}
shiftTyCoArrInv _ TRuntimeRep eq = case eq of {}
shiftTyCoArrInv _ (TRepBoxed _) eq = case eq of {}
shiftTyCoArrInv _ (TRepScalar _) eq = case eq of {}
shiftTyCoArrInv _ (TRepTuple _) eq = case eq of {}
shiftTyCoArrInv _ (TRepSum _) eq = case eq of {}
shiftTyCoArrInv _ (TStatePrim _) eq = case eq of {}
shiftTyCoArrInv _ (TUnboxedTuple _ _) eq = case eq of {}
shiftTyCoArrInv _ (TUnboxedSum _ _) eq = case eq of {}

-- | Recover the target context of a 'CoerWk' witness.
targetOf :: foreach (w :: List Entry) -> CoerWk th w w' -> Is w'
targetOf w CWId = Is w
targetOf _ (CWStep _ _ _ wm _ rest) = targetOf wm rest

-- | Unshift @NoVarU c (shiftU (Succ c) u)@ back to @NoVarU c u@.
noVarUnshiftAbove :: foreach (c :: Nat) (u :: U) -> NoVarU c (shiftU (Succ c) u) -> NoVarU c u
noVarUnshiftAbove c (UVar x) (NVVar _ neq) = NVVar (Is x) (neqUnshiftAbove c x neq)
noVarUnshiftAbove _ (UVisibility _) NVVisibility = NVVisibility
noVarUnshiftAbove _ (ULit _) NVLit = NVLit
noVarUnshiftAbove c (ULam b) (NVLam nb) = NVLam (noVarUnshiftAbove (Succ c) b nb)
noVarUnshiftAbove c (UPack w e) (NVPack nw ne) = NVPack (noVarUnshiftAbove c w nw) (noVarUnshiftAbove c e ne)
noVarUnshiftAbove c (UOpen p b) (NVOpen np nb) = NVOpen (noVarUnshiftAbove c p np) (noVarUnshiftAbove (Succ (Succ c)) b nb)
noVarUnshiftAbove c (UIntAdd _ a b) (NVIntAdd na nb) = NVIntAdd (noVarUnshiftAbove c a na) (noVarUnshiftAbove c b nb)
noVarUnshiftAbove c (UApp f a) (NVApp nf na) = NVApp (noVarUnshiftAbove c f nf) (noVarUnshiftAbove c a na)
noVarUnshiftAbove c (UCon _ _ as) (NVCon nas) = NVCon (noVarUnshiftsAbove c as nas)
noVarUnshiftAbove c (UNode _ _ as) (NVNode nas) = NVNode (noVarUnshiftsAbove c as nas)
noVarUnshiftAbove c (UTyApp f a) (NVTyApp nf na) = NVTyApp (noVarUnshiftAbove c f nf) (noVarUnshiftAbove c a na)
noVarUnshiftAbove c (UBind b) (NVBind nb) = NVBind (noVarUnshiftAbove (Succ c) b nb)
noVarUnshiftAbove c (UNom u) (NVNom nu) = NVNom (noVarUnshiftAbove c u nu)
noVarUnshiftAbove c (UCase s alts) (NVCase ns nal) = NVCase (noVarUnshiftAbove c s ns) (noVarUnshiftsAbove c alts nal)
noVarUnshiftAbove c (UCaseLit e _ arms def) (NVCaseLit ne na nd) =
    NVCaseLit (noVarUnshiftAbove c e ne) (noVarUnshiftsAbove (Succ c) arms na) (noVarUnshiftAbove (Succ c) def nd)
noVarUnshiftAbove c (UCaseR s alts) (NVCaseR ns nal) = NVCaseR (noVarUnshiftAbove c s ns) (noVarUnshiftsAbove c alts nal)
noVarUnshiftAbove c (UFam _ args) (NVFam nas) = NVFam (noVarUnshiftsAbove c args nas)
noVarUnshiftAbove c (UFix b) (NVFix nb) = NVFix (noVarUnshiftAbove (Succ c) b nb)
noVarUnshiftAbove c (UPrimOp1 _ _ a) (NVPrimOp1 na) = NVPrimOp1 (noVarUnshiftAbove c a na)
noVarUnshiftAbove c (UPrimOp2 _ _ a b) (NVPrimOp2 na nb) = NVPrimOp2 (noVarUnshiftAbove c a na) (noVarUnshiftAbove c b nb)
noVarUnshiftAbove c (UUSum _ a) (NVUSum na) = NVUSum (noVarUnshiftAbove c a na)
noVarUnshiftAbove c (UCaseUSum s alts) (NVCaseUSum ns nal) = NVCaseUSum (noVarUnshiftAbove c s ns) (noVarUnshiftsAbove c alts nal)

-- | List form of 'noVarUnshiftAbove'.
noVarUnshiftsAbove :: foreach (c :: Nat) (us :: List U) -> NoVarUs c (shiftUs (Succ c) us) -> NoVarUs c us
noVarUnshiftsAbove _ [] NVNil = NVNil
noVarUnshiftsAbove c (u : us) (NVCons nu nus) = NVCons (noVarUnshiftAbove c u nu) (noVarUnshiftsAbove c us nus)

-- | Unshift @Neq c (shiftVar (Succ c) x)@ back to @Neq c x@.
neqUnshiftAbove :: foreach (c :: Nat) (x :: Nat) -> Neq c (shiftVar (Succ c) x) -> Neq c x
neqUnshiftAbove Zero Zero neq = neq
neqUnshiftAbove Zero (Succ _) _ = NeqLt (LESucc LEZero)
neqUnshiftAbove (Succ _) Zero _ = NeqGt (LESucc LEZero)
neqUnshiftAbove (Succ c) (Succ x) (NeqLt (LESucc lt)) = case neqUnshiftAbove c x (NeqLt lt) of
    NeqLt l -> NeqLt (LESucc l)
    NeqGt l -> NeqGt (LESucc l)
neqUnshiftAbove (Succ c) (Succ x) (NeqGt (LESucc lt)) = case neqUnshiftAbove c x (NeqGt lt) of
    NeqLt l -> NeqLt (LESucc l)
    NeqGt l -> NeqGt (LESucc l)

-- | Specialize 'noVarUnshiftAbove' to index zero.
noVarUnshiftZero :: foreach (u :: U) -> NoVarU Zero (shiftU (Succ Zero) u) -> NoVarU Zero u
noVarUnshiftZero = noVarUnshiftAbove Zero

-- | Strengthening of 'TyEq' across a single top coercion insertion.
tyEqStrengthenTop ::
    foreach (sig :: Sig) (w :: List Entry) (a :: Ty) (b :: Ty) (t1 :: Ty) (t2 :: Ty) ->
    CoerCtx w ->
    TyEq sig (ECoer a b : w) (shiftTy Zero t1) (shiftTy Zero t2) ->
    TyEq sig w t1 t2
tyEqStrengthenTop sig w a b t1 t2 cc (MkTyEq sh s1 s2 eq) =
    case tyShapeShift Zero t1 of
        Refl -> case tyShapeShift Zero t2 of
            Refl -> MkTyEq sh s1 s2 (tyEqStrengthenTopAt sig sh w a b t1 t2 cc eq)

-- | Helper: @n + Zero = n@.
addNatZeroRTyEq :: foreach (n :: Nat) -> addNat n Zero :~: n
addNatZeroRTyEq Zero = Refl
addNatZeroRTyEq (Succ n) = case addNatZeroRTyEq n of Refl -> Refl

-- | Helper: @n + Succ m = Succ (n + m)@.
addNatSuccRTyEq :: foreach (n :: Nat) (m :: Nat) -> addNat n (Succ m) :~: Succ (addNat n m)
addNatSuccRTyEq Zero _ = Refl
addNatSuccRTyEq (Succ n) m = case addNatSuccRTyEq n m of Refl -> Refl

-- | Helper: @n <= n + m@.
leAddNatRTyEq :: foreach (n :: Nat) (m :: Nat) -> LE n (addNat n m)
leAddNatRTyEq Zero _ = LEZero
leAddNatRTyEq (Succ n) m = LESucc (leAddNatRTyEq n m)

-- | Helper: @addNat (Succ n) m = addNat n (Succ m)@.
addNatShiftRTyEq :: foreach (n :: Nat) (m :: Nat) -> Succ (addNat n m) :~: addNat n (Succ m)
addNatShiftRTyEq n m = symEq (addNatSuccRTyEq n m)

-- | Helper: unshift @NoVarU c (shiftU i u)@ whenever @c < i@.
noVarUnshiftGt :: foreach (c :: Nat) (i :: Nat) (u :: U) -> LE (Succ c) i -> NoVarU c (shiftU i u) -> NoVarU c u
noVarUnshiftGt c i (UVar x) le (NVVar _ neq) = NVVar (Is x) (neqUnshiftGt c i x le neq)
noVarUnshiftGt _ _ (UVisibility _) _ NVVisibility = NVVisibility
noVarUnshiftGt _ _ (ULit _) _ NVLit = NVLit
noVarUnshiftGt c i (ULam b) le (NVLam nb) = NVLam (noVarUnshiftGt (Succ c) (Succ i) b (LESucc le) nb)
noVarUnshiftGt c i (UPack w e) le (NVPack nw ne) = NVPack (noVarUnshiftGt c i w le nw) (noVarUnshiftGt c i e le ne)
noVarUnshiftGt c i (UOpen p b) le (NVOpen np nb) = NVOpen (noVarUnshiftGt c i p le np) (noVarUnshiftGt (Succ (Succ c)) (Succ (Succ i)) b (LESucc (LESucc le)) nb)
noVarUnshiftGt c i (UIntAdd _ a b) le (NVIntAdd na nb) = NVIntAdd (noVarUnshiftGt c i a le na) (noVarUnshiftGt c i b le nb)
noVarUnshiftGt c i (UApp f a) le (NVApp nf na) = NVApp (noVarUnshiftGt c i f le nf) (noVarUnshiftGt c i a le na)
noVarUnshiftGt c i (UCon _ _ as) le (NVCon nas) = NVCon (noVarUnshiftsGt c i as le nas)
noVarUnshiftGt c i (UNode _ _ as) le (NVNode nas) = NVNode (noVarUnshiftsGt c i as le nas)
noVarUnshiftGt c i (UTyApp f a) le (NVTyApp nf na) = NVTyApp (noVarUnshiftGt c i f le nf) (noVarUnshiftGt c i a le na)
noVarUnshiftGt c i (UBind b) le (NVBind nb) = NVBind (noVarUnshiftGt (Succ c) (Succ i) b (LESucc le) nb)
noVarUnshiftGt c i (UNom u) le (NVNom nu) = NVNom (noVarUnshiftGt c i u le nu)
noVarUnshiftGt c i (UCase s alts) le (NVCase ns nal) = NVCase (noVarUnshiftGt c i s le ns) (noVarUnshiftsGt c i alts le nal)
noVarUnshiftGt c i (UCaseLit e _ arms def) le (NVCaseLit ne na nd) =
    NVCaseLit (noVarUnshiftGt c i e le ne) (noVarUnshiftsGt (Succ c) (Succ i) arms (LESucc le) na) (noVarUnshiftGt (Succ c) (Succ i) def (LESucc le) nd)
noVarUnshiftGt c i (UCaseR s alts) le (NVCaseR ns nal) = NVCaseR (noVarUnshiftGt c i s le ns) (noVarUnshiftsGt c i alts le nal)
noVarUnshiftGt c i (UFam _ args) le (NVFam nas) = NVFam (noVarUnshiftsGt c i args le nas)
noVarUnshiftGt c i (UFix b) le (NVFix nb) = NVFix (noVarUnshiftGt (Succ c) (Succ i) b (LESucc le) nb)
noVarUnshiftGt c i (UPrimOp1 _ _ a) le (NVPrimOp1 na) = NVPrimOp1 (noVarUnshiftGt c i a le na)
noVarUnshiftGt c i (UPrimOp2 _ _ a b) le (NVPrimOp2 na nb) = NVPrimOp2 (noVarUnshiftGt c i a le na) (noVarUnshiftGt c i b le nb)
noVarUnshiftGt c i (UUSum _ a) le (NVUSum na) = NVUSum (noVarUnshiftGt c i a le na)
noVarUnshiftGt c i (UCaseUSum s alts) le (NVCaseUSum ns nal) = NVCaseUSum (noVarUnshiftGt c i s le ns) (noVarUnshiftsGt c i alts le nal)

-- | List form of 'noVarUnshiftGt'.
noVarUnshiftsGt :: foreach (c :: Nat) (i :: Nat) (us :: List U) -> LE (Succ c) i -> NoVarUs c (shiftUs i us) -> NoVarUs c us
noVarUnshiftsGt _ _ [] _ NVNil = NVNil
noVarUnshiftsGt c i (u : us) le (NVCons nu nus) = NVCons (noVarUnshiftGt c i u le nu) (noVarUnshiftsGt c i us le nus)

-- | Helper: unshift @Neq c (shiftVar i x)@ when @c < i@.
neqUnshiftGt :: foreach (c :: Nat) (i :: Nat) (x :: Nat) -> LE (Succ c) i -> Neq c (shiftVar i x) -> Neq c x
neqUnshiftGt Zero (Succ _) Zero _ neq = neq
neqUnshiftGt Zero (Succ _) (Succ _) _ _ = NeqLt (LESucc LEZero)
neqUnshiftGt (Succ _) (Succ _) Zero _ _ = NeqGt (LESucc LEZero)
neqUnshiftGt (Succ c) (Succ i) (Succ x) (LESucc le) (NeqLt (LESucc lt)) = case neqUnshiftGt c i x le (NeqLt lt) of
    NeqLt l -> NeqLt (LESucc l)
    NeqGt l -> NeqGt (LESucc l)
neqUnshiftGt (Succ c) (Succ i) (Succ x) (LESucc le) (NeqGt (LESucc lt)) = case neqUnshiftGt c i x le (NeqGt lt) of
    NeqLt l -> NeqLt (LESucc l)
    NeqGt l -> NeqGt (LESucc l)

-- | Single-step pushout diamond for two coercion 'Insert' steps out of a shared coercion-only context.
type InsertCoerDiamond :: Nat -> Nat -> List Entry -> List Entry -> List Entry -> Type
data InsertCoerDiamond c1 c2 w w1 w2 where
    MkInsertCoerDiamond ::
        forall c1 c2 w w1 w2.
        foreach (c12 :: Nat) (c21 :: Nat) (w12 :: List Entry) (a12 :: Ty) (b12 :: Ty) (a21 :: Ty) (b21 :: Ty) ->
        Insert c12 (ECoer a12 b12) w1 w12 ->
        Insert c21 (ECoer a21 b21) w2 w12 ->
        (foreach (n :: Nat) (t :: Ty) -> shiftTy (addNat n c12) (shiftTy (addNat n c1) t) :~: shiftTy (addNat n c21) (shiftTy (addNat n c2) t)) ->
        InsertCoerDiamond c1 c2 w w1 w2

-- | Build the pushout diamond for two single-step coercion insertions.
insertCoerDiamond ::
    foreach (c1 :: Nat) (c2 :: Nat) (a1 :: Ty) (b1 :: Ty) (a2 :: Ty) (b2 :: Ty) (w :: List Entry) (w1 :: List Entry) (w2 :: List Entry) ->
    CoerCtx w ->
    Insert c1 (ECoer a1 b1) w w1 ->
    Insert c2 (ECoer a2 b2) w w2 ->
    InsertCoerDiamond c1 c2 w w1 w2
insertCoerDiamond Zero Zero a1 b1 a2 b2 w _ _ _ InsZ InsZ =
    MkInsertCoerDiamond
        (Succ Zero)
        Zero
        (ECoer (shiftTy Zero a1) (shiftTy Zero b1) : ECoer a2 b2 : w)
        a2
        b2
        (shiftTy Zero a1)
        (shiftTy Zero b1)
        (InsS InsZ)
        InsZ
        ( \n t ->
            case addNatZeroRTyEq n of
                Refl -> case addNatSuccRTyEq n Zero of
                    Refl -> case addNatZeroRTyEq n of
                        Refl -> shiftShiftTy @n @n (leRefl n) t
        )
insertCoerDiamond Zero (Succ c2) a1 b1 a2 b2 (ECoer x y : w0) _ (ECoer _ _ : w20) _ InsZ (InsS ins2) =
    MkInsertCoerDiamond
        (Succ (Succ c2))
        Zero
        (ECoer (shiftTy (Succ c2) a1) (shiftTy (Succ c2) b1) : ECoer (shiftTy c2 x) (shiftTy c2 y) : w20)
        a2
        b2
        (shiftTy (Succ c2) a1)
        (shiftTy (Succ c2) b1)
        (InsS (InsS ins2))
        InsZ
        ( \n t ->
            case addNatZeroRTyEq n of
                Refl -> case addNatSuccRTyEq n (Succ c2) of
                    Refl -> shiftShiftTy @n @(addNat n (Succ c2)) (leAddNatRTyEq n (Succ c2)) t
        )
insertCoerDiamond (Succ c1) Zero a1 b1 a2 b2 (ECoer x y : w0) (ECoer _ _ : w10) _ _ (InsS ins1) InsZ =
    MkInsertCoerDiamond
        Zero
        (Succ (Succ c1))
        (ECoer (shiftTy (Succ c1) a2) (shiftTy (Succ c1) b2) : ECoer (shiftTy c1 x) (shiftTy c1 y) : w10)
        (shiftTy (Succ c1) a2)
        (shiftTy (Succ c1) b2)
        a1
        b1
        InsZ
        (InsS (InsS ins1))
        ( \n t ->
            case addNatZeroRTyEq n of
                Refl -> case addNatSuccRTyEq n (Succ c1) of
                    Refl -> symEq (shiftShiftTy @n @(addNat n (Succ c1)) (leAddNatRTyEq n (Succ c1)) t)
        )
insertCoerDiamond (Succ c1) (Succ c2) a1 b1 a2 b2 (ECoer x y : w0) (ECoer _ _ : w10) (ECoer _ _ : w20) (CoerCtxCons cc0) (InsS ins1) (InsS ins2) =
    case insertCoerDiamond c1 c2 a1 b1 a2 b2 w0 w10 w20 cc0 ins1 ins2 of
        MkInsertCoerDiamond c12 c21 w120 a12 b12 a21 b21 ins12 ins21 shEq ->
            case shEq Zero x of
                Refl -> case shEq Zero y of
                    Refl ->
                        MkInsertCoerDiamond
                            (Succ c12)
                            (Succ c21)
                            (ECoer (shiftTy c12 (shiftTy c1 x)) (shiftTy c12 (shiftTy c1 y)) : w120)
                            a12
                            b12
                            a21
                            b21
                            (InsS ins12)
                            (InsS ins21)
                            ( \n t ->
                                case addNatShiftRTyEq n c12 of
                                    Refl -> case addNatShiftRTyEq n c1 of
                                        Refl -> case addNatShiftRTyEq n c21 of
                                            Refl -> case addNatShiftRTyEq n c2 of
                                                Refl -> shEq (Succ n) t
                            )

-- | Pushout of a single coercion insertion against an arbitrary 'CoerWk'.
type CoerWkPushoutOne :: Nat -> Thin -> List Entry -> List Entry -> List Entry -> Type
data CoerWkPushoutOne c1 th2 w w1 w2 where
    MkCoerWkPushoutOne ::
        forall c1 th2 w w1 w2.
        foreach (th12 :: Thin) (c21 :: Nat) (w12 :: List Entry) (a21 :: Ty) (b21 :: Ty) ->
        CoerWk th12 w1 w12 ->
        Insert c21 (ECoer a21 b21) w2 w12 ->
        (foreach (n :: Nat) (t :: Ty) -> shiftTyThin (liftThinN n th12) (shiftTy (addNat n c1) t) :~: shiftTy (addNat n c21) (shiftTyThin (liftThinN n th2) t)) ->
        CoerWkPushoutOne c1 th2 w w1 w2

-- | Helper: @liftThinN n (c : cs)@ equals @addNat n c : liftThinN n cs@.
liftThinNConsTyEq :: foreach (n :: Nat) (c :: Nat) (cs :: Thin) -> liftThinN n (c : cs) :~: addNat n c : liftThinN n cs
liftThinNConsTyEq Zero _ _ = Refl
liftThinNConsTyEq (Succ n) c cs = case liftThinNConsTyEq n c cs of Refl -> Refl

-- | Build the pushout of a single coercion insertion against a 'CoerWk'.
coerWkPushoutOne ::
    foreach (c1 :: Nat) (a1 :: Ty) (b1 :: Ty) (th2 :: Thin) (w :: List Entry) (w1 :: List Entry) (w2 :: List Entry) ->
    CoerCtx w ->
    Insert c1 (ECoer a1 b1) w w1 ->
    CoerWk th2 w w2 ->
    CoerWkPushoutOne c1 th2 w w1 w2
coerWkPushoutOne c1 a1 b1 [] w w1 _ _ ins1 CWId =
    MkCoerWkPushoutOne [] c1 w1 a1 b1 CWId ins1 (\n _ -> case liftThinNEmptyTyEq n of Refl -> Refl)
coerWkPushoutOne c1 a1 b1 (c2 : cs2) w w1 w2 cc ins1 (CWStep _ a2 b2 wm ins2 rest2) =
    case insertCoerDiamond c1 c2 a1 b1 a2 b2 w w1 wm cc ins1 ins2 of
        MkInsertCoerDiamond c12 c21 wm1 a12 b12 a21 b21 ins12 ins21 shEq ->
            let ccm = coerWkTarget cc (CWStep c2 a2 b2 wm ins2 CWId)
             in case coerWkPushoutOne c21 a21 b21 cs2 wm wm1 w2 ccm ins21 rest2 of
                    MkCoerWkPushoutOne thm c21' w12 a21' b21' wkm ins21' shRec ->
                        MkCoerWkPushoutOne
                            (c12 : thm)
                            c21'
                            w12
                            a21'
                            b21'
                            (CWStep c12 a12 b12 wm1 ins12 wkm)
                            ins21'
                            ( \n t ->
                                case liftThinNConsTyEq n c12 thm of
                                    Refl -> case liftThinNConsTyEq n c2 cs2 of
                                        Refl -> case shEq n t of
                                            Refl -> shRec n (shiftTy (addNat n c2) t)
                            )

-- | Helper: @liftThinN n [] = []@.
liftThinNEmptyTyEq :: foreach (n :: Nat) -> liftThinN n [] :~: []
liftThinNEmptyTyEq Zero = Refl
liftThinNEmptyTyEq (Succ n) = case liftThinNEmptyTyEq n of Refl -> Refl

-- | Strengthening of 'TyEqAt' across a single coercion insertion at arbitrary cutoff @c@.
tyEqStrengthenOneAt ::
    foreach (sig :: Sig) (sh :: TyShape) (c :: Nat) (w :: List Entry) (wm :: List Entry) (a :: Ty) (b :: Ty) (t1 :: Ty) (t2 :: Ty) ->
    CoerCtx w ->
    Insert c (ECoer a b) w wm ->
    TyEqAt sig sh wm (shiftTy c t1) (shiftTy c t2) ->
    TyEqAt sig sh w t1 t2
tyEqStrengthenOneAt sig ShLeaf c w wm a b t1 t2 cc ins (TEqLeaf s1 s2 lr) =
    case tyShapeShift c t1 of
        Refl -> case tyShapeShift c t2 of
            Refl -> TEqLeaf s1 s2 (leafStrengthen sig w t1 t2 [c] cc (CWStep c a b wm ins CWId) lr)
tyEqStrengthenOneAt _ ShMatchTy c _ _ _ _ t1 t2 _ _ TEqExact =
    case shiftTyInj c t1 TMatchability Refl of
        Refl -> case shiftTyInj c t2 TMatchability Refl of Refl -> TEqExact
tyEqStrengthenOneAt _ ShMultTy c _ _ _ _ t1 t2 _ _ TEqExact =
    case shiftTyInj c t1 TMultiplicity Refl of
        Refl -> case shiftTyInj c t2 TMultiplicity Refl of Refl -> TEqExact
tyEqStrengthenOneAt _ (ShCon d) c _ _ _ _ t1 t2 _ _ TEqExact =
    case shiftTyInj c t1 (TCon d) Refl of
        Refl -> case shiftTyInj c t2 (TCon d) Refl of Refl -> TEqExact
tyEqStrengthenOneAt sig (ShApp shF shA) c w wm a b t1 t2 cc ins eq = case eq of
    TEqApp ef ea -> case shiftTyAppInv c t1 Refl of
        IsApp f1 a1 Refl -> case shiftTyAppInv c t2 Refl of
            IsApp f2 a2 Refl ->
                TEqApp
                    (tyEqStrengthenOneAt sig shF c w wm a b f1 f2 cc ins ef)
                    (tyEqStrengthenOneAt sig shA c w wm a b a1 a2 cc ins ea)
tyEqStrengthenOneAt sig (ShArr tm shMf shMp shA shB) c w wm a b t1 t2 cc ins eq = case eq of
    TEqArr emf emp ea eb -> case shiftTyArrInv c t1 Refl of
        IsArr _ mf1 mp1 h11 h21 a1 b1 Refl -> case shiftTyArrInv c t2 Refl of
            IsArr _ mf2 mp2 h12 h22 a2 b2 Refl ->
                case shiftTyInj c h11 h12 Refl of
                    Refl -> case shiftTyInj c h21 h22 Refl of
                        Refl ->
                            TEqArr
                                (tyEqStrengthenOneAt sig shMf c w wm a b mf1 mf2 cc ins emf)
                                (tyEqStrengthenOneAt sig shMp c w wm a b mp1 mp2 cc ins emp)
                                (tyEqStrengthenOneAt sig shA c w wm a b a1 a2 cc ins ea)
                                (tyEqStrengthenOneAt sig shB c w wm a b b1 b2 cc ins eb)
tyEqStrengthenOneAt sig (ShPi ModeL _ shMp _ shB) c w wm a b t1 t2 cc ins eq = case eq of
    TEqPiLRefl eqv -> case shiftTyInj c t1 t2 Refl of
        Refl -> case shiftTyPiInv c t1 Refl of
            IsPi _ _ _ _ _ Refl -> TEqPiLRefl eqv
    TEqPiL d eqv1 eqv2 decl emp bodyFn -> case shiftTyPiInv c t1 Refl of
        IsPi _ _ mp1 d1 b1 Refl -> case shiftTyPiInv c t2 Refl of
            IsPi _ _ mp2 d2 b2 Refl -> case shiftTyInj c d1 (TCon d) Refl of
                Refl -> case shiftTyInj c d2 (TCon d) Refl of
                    Refl ->
                        TEqPiL
                            d
                            eqv1
                            eqv2
                            decl
                            (tyEqStrengthenOneAt sig shMp c w wm a b mp1 mp2 cc ins emp)
                            ( \arg val ->
                                case shiftGroundValueOne c d val of
                                    Refl -> case shiftTyThinInstTm [c] b1 arg of
                                        Refl -> case shiftTyThinInstTm [c] b2 arg of
                                            Refl -> tyEqStrengthenOneAt sig shB c w wm a b (instTm b1 arg) (instTm b2 arg) cc ins (bodyFn arg val)
                            )
tyEqStrengthenOneAt sig (ShPi ModeP _ shMp _ shB) c w wm a b t1 t2 cc ins eq = case eq of
    TEqPiPRefl eqv -> case shiftTyInj c t1 t2 Refl of
        Refl -> case shiftTyPiInv c t1 Refl of
            IsPi _ _ _ _ _ Refl -> TEqPiPRefl eqv
    TEqPiP d eqv1 eqv2 decl emp bodyFn -> case shiftTyPiInv c t1 Refl of
        IsPi _ _ mp1 d1 b1 Refl -> case shiftTyPiInv c t2 Refl of
            IsPi _ _ mp2 d2 b2 Refl -> case shiftTyInj c d1 (TCon d) Refl of
                Refl -> case shiftTyInj c d2 (TCon d) Refl of
                    Refl ->
                        TEqPiP
                            d
                            eqv1
                            eqv2
                            decl
                            (tyEqStrengthenOneAt sig shMp c w wm a b mp1 mp2 cc ins emp)
                            ( \wk2 i di ->
                                case thinOfWk wk2 of
                                    Is th2 -> case targetOf w wk2 of
                                        Is w2 ->
                                            case coerWkPushoutOne c a b th2 w wm w2 cc ins wk2 of
                                                MkCoerWkPushoutOne th12 c21 w12 a21 b21 wk12 ins21 shComm ->
                                                    let cc2 = coerWkTarget cc wk2
                                                        wk21 = CWStep c21 a21 b21 w12 ins21 CWId
                                                        di' = coerWkTy sig w2 i wk21 di
                                                     in case liftThinNSucc Zero th12 of
                                                            Refl -> case liftThinNZero th12 of
                                                                Refl -> case liftThinNSucc Zero th2 of
                                                                    Refl -> case liftThinNZero th2 of
                                                                        Refl -> case shComm (Succ Zero) b1 of
                                                                            Refl -> case shComm (Succ Zero) b2 of
                                                                                Refl -> case shiftTyThinInstTm [c21] (shiftTyThin (liftThin th2) b1) i of
                                                                                    Refl -> case shiftTyThinInstTm [c21] (shiftTyThin (liftThin th2) b2) i of
                                                                                        Refl ->
                                                                                            tyEqStrengthenOneAt
                                                                                                sig
                                                                                                shB
                                                                                                c21
                                                                                                w2
                                                                                                w12
                                                                                                a21
                                                                                                b21
                                                                                                (instTm (shiftTyThin (liftThin th2) b1) i)
                                                                                                (instTm (shiftTyThin (liftThin th2) b2) i)
                                                                                                cc2
                                                                                                ins21
                                                                                                (bodyFn wk12 (shiftE c21 i) di')
                            )
tyEqStrengthenOneAt sig (ShCoArr sh1 sh2 shB) c w wm a b t1 t2 cc ins eq = case eq of
    TEqCoArrRefl -> case shiftTyInj c t1 t2 Refl of
        Refl -> case shiftTyCoArrInv c t1 Refl of
            IsCoArr _ _ _ _ _ Refl -> TEqCoArrRefl
    TEqCoArr nv1 nv2 el er bodyFn -> case shiftTyCoArrInv c t1 Refl of
        IsCoArr _ _ l1 r1 b1 Refl -> case shiftTyCoArrInv c t2 Refl of
            IsCoArr _ _ l2 r2 b2 Refl ->
                TEqCoArr
                    (noVarUnshiftGt Zero (Succ c) (eraseTy b1) (LESucc LEZero) (case eraseShiftTy (Succ c) b1 of Refl -> nv1))
                    (noVarUnshiftGt Zero (Succ c) (eraseTy b2) (LESucc LEZero) (case eraseShiftTy (Succ c) b2 of Refl -> nv2))
                    (tyEqStrengthenOneAt sig sh1 c w wm a b l1 l2 cc ins el)
                    (tyEqStrengthenOneAt sig sh2 c w wm a b r1 r2 cc ins er)
                    ( \eqSh wk2 lr2 c1 c2 dc1 dc2 ->
                        case thinOfWk wk2 of
                            Is th2 -> case targetOf w wk2 of
                                Is w2 ->
                                    case coerWkPushoutOne c a b th2 w wm w2 cc ins wk2 of
                                        MkCoerWkPushoutOne th12 c21 w12 a21 b21 wk12 ins21 shComm ->
                                            let cc2 = coerWkTarget cc wk2
                                                wk21 = CWStep c21 a21 b21 w12 ins21 CWId
                                                lr12 = tyEqWkAt sig sh1 w2 w12 [c21] (shiftTyThin th2 l1) (shiftTyThin th2 r1) cc2 wk21 lr2
                                                dc1' = coerWkCo sig w2 c1 wk21 dc1
                                                dc2' = coerWkCo sig w2 c2 wk21 dc2
                                             in case liftThinNZero th12 of
                                                    Refl -> case liftThinNZero th2 of
                                                        Refl -> case liftThinNSucc Zero th12 of
                                                            Refl -> case liftThinNSucc Zero th2 of
                                                                Refl -> case shComm Zero l1 of
                                                                    Refl -> case shComm Zero r1 of
                                                                        Refl -> case shComm Zero l2 of
                                                                            Refl -> case shComm Zero r2 of
                                                                                Refl -> case shComm (Succ Zero) b1 of
                                                                                    Refl -> case shComm (Succ Zero) b2 of
                                                                                        Refl -> case shiftTyThinInstCo [c21] (shiftTyThin (liftThin th2) b1) c1 of
                                                                                            Refl -> case shiftTyThinInstCo [c21] (shiftTyThin (liftThin th2) b2) c2 of
                                                                                                Refl ->
                                                                                                    tyEqStrengthenOneAt
                                                                                                        sig
                                                                                                        shB
                                                                                                        c21
                                                                                                        w2
                                                                                                        w12
                                                                                                        a21
                                                                                                        b21
                                                                                                        (instCo (shiftTyThin (liftThin th2) b1) c1)
                                                                                                        (instCo (shiftTyThin (liftThin th2) b2) c2)
                                                                                                        cc2
                                                                                                        ins21
                                                                                                        (bodyFn eqSh wk12 lr12 (shiftCo c21 c1) (shiftCo c21 c2) dc1' dc2')
                    )
tyEqStrengthenOneAt _ ShOther c _ _ _ _ t1 t2 _ _ (TEqOther eqSh) =
    case shiftTyInj c t1 t2 Refl of
        Refl -> case tyShapeShift c t1 of Refl -> TEqOther eqSh

-- | Strengthening of 'TyEqAt' across an arbitrary coercion-only weakening.
tyEqStrengthenWkAt ::
    foreach (sig :: Sig) (sh :: TyShape) (w :: List Entry) (w' :: List Entry) (th :: Thin) (t1 :: Ty) (t2 :: Ty) ->
    CoerCtx w ->
    CoerWk th w w' ->
    TyEqAt sig sh w' (shiftTyThin th t1) (shiftTyThin th t2) ->
    TyEqAt sig sh w t1 t2
tyEqStrengthenWkAt _ _ _ _ [] _ _ _ CWId eq = eq
tyEqStrengthenWkAt sig sh w w' (c : cs) t1 t2 cc (CWStep _ a b wm ins rest) eq =
    let ccm = coerWkTarget cc (CWStep c a b wm ins CWId)
        eqM = tyEqStrengthenWkAt sig sh wm w' cs (shiftTy c t1) (shiftTy c t2) ccm rest eq
     in tyEqStrengthenOneAt sig sh c w wm a b t1 t2 cc ins eqM

-- | Strengthening of 'TyEq' across an arbitrary coercion-only weakening.
tyEqStrengthenWk ::
    foreach (sig :: Sig) (w :: List Entry) (w' :: List Entry) (th :: Thin) (t1 :: Ty) (t2 :: Ty) ->
    CoerCtx w ->
    CoerWk th w w' ->
    TyEq sig w' (shiftTyThin th t1) (shiftTyThin th t2) ->
    TyEq sig w t1 t2
tyEqStrengthenWk sig w w' th t1 t2 cc wk (MkTyEq sh s1 s2 eq) =
    case tyShapeShiftThin th t1 of
        Refl -> case tyShapeShiftThin th t2 of
            Refl -> MkTyEq sh s1 s2 (tyEqStrengthenWkAt sig sh w w' th t1 t2 cc wk eq)

-- | Symmetry of 'TyEqAt'.
tyEqSymAt ::
    foreach (sig :: Sig) (sh :: TyShape) (w :: List Entry) (t1 :: Ty) (t2 :: Ty) ->
    CoerCtx w ->
    TyEqAt sig sh w t1 t2 ->
    TyEqAt sig sh w t2 t1
tyEqSymAt _ ShLeaf _ _ _ _ (TEqLeaf s1 s2 lr) = TEqLeaf s2 s1 (leafSym lr)
tyEqSymAt _ ShMatchTy _ _ _ _ TEqExact = TEqExact
tyEqSymAt _ ShMultTy _ _ _ _ TEqExact = TEqExact
tyEqSymAt _ (ShCon _) _ _ _ _ TEqExact = TEqExact
tyEqSymAt sig (ShApp shF shA) w (TApp f1 a1) (TApp f2 a2) cc (TEqApp ef ea) =
    TEqApp (tyEqSymAt sig shF w f1 f2 cc ef) (tyEqSymAt sig shA w a1 a2 cc ea)
tyEqSymAt sig (ShArr _ shMf shMp shA shB) w (TArr _ mf1 mp1 _ _ a1 b1) (TArr _ mf2 mp2 _ _ a2 b2) cc (TEqArr emf emp ea eb) =
    TEqArr
        (tyEqSymAt sig shMf w mf1 mf2 cc emf)
        (tyEqSymAt sig shMp w mp1 mp2 cc emp)
        (tyEqSymAt sig shA w a1 a2 cc ea)
        (tyEqSymAt sig shB w b1 b2 cc eb)
tyEqSymAt _ (ShPi ModeL _ _ _ _) _ _ _ _ (TEqPiLRefl eqv) = TEqPiLRefl eqv
tyEqSymAt sig (ShPi ModeL _ shMp _ shB) w (TPi ModeL _ mp1 _ b1) (TPi ModeL _ mp2 _ b2) cc (TEqPiL d eqv1 eqv2 decl emp bodyFn) =
    TEqPiL
        d
        eqv2
        eqv1
        decl
        (tyEqSymAt sig shMp w mp1 mp2 cc emp)
        (\arg val -> tyEqSymAt sig shB w (instTm b1 arg) (instTm b2 arg) cc (bodyFn arg val))
tyEqSymAt _ (ShPi ModeP _ _ _ _) _ _ _ _ (TEqPiPRefl eqv) = TEqPiPRefl eqv
tyEqSymAt sig (ShPi ModeP _ shMp _ shB) w (TPi ModeP _ mp1 _ b1) (TPi ModeP _ mp2 _ b2) cc (TEqPiP d eqv1 eqv2 decl emp bodyFn) =
    TEqPiP
        d
        eqv2
        eqv1
        decl
        (tyEqSymAt sig shMp w mp1 mp2 cc emp)
        ( \wk i di ->
            case thinOfWk wk of
                Is th -> case targetOf w wk of
                    Is w' -> tyEqSymAt sig shB w' (instTm (shiftTyThin (liftThin th) b1) i) (instTm (shiftTyThin (liftThin th) b2) i) (coerWkTarget cc wk) (bodyFn wk i di)
        )
tyEqSymAt _ (ShCoArr _ _ _) _ _ _ _ TEqCoArrRefl = TEqCoArrRefl
tyEqSymAt sig (ShCoArr sh1 sh2 shB) w (TCoArr _ _ l1 r1 b1) (TCoArr _ _ l2 r2 b2) cc (TEqCoArr nv1 nv2 el er bodyFn) =
    TEqCoArr
        nv2
        nv1
        (tyEqSymAt sig sh1 w l1 l2 cc el)
        (tyEqSymAt sig sh2 w r1 r2 cc er)
        ( \eqSh wk l2r2 c2 c1 dc2 dc1 ->
            case eqSh of
                Refl ->
                    case thinOfWk wk of
                        Is th -> case targetOf w wk of
                            Is w' ->
                                let cc' = coerWkTarget cc wk
                                    el' = tyEqWkAt sig sh1 w w' th l1 l2 cc wk el
                                    er' = tyEqWkAt sig sh1 w w' th r1 r2 cc wk er
                                    l1r1 = tyEqTransAt sig sh1 w' (shiftTyThin th l1) (shiftTyThin th l2) (shiftTyThin th r1) cc' el' (tyEqTransAt sig sh1 w' (shiftTyThin th l2) (shiftTyThin th r2) (shiftTyThin th r1) cc' l2r2 (tyEqSymAt sig sh1 w' (shiftTyThin th r1) (shiftTyThin th r2) cc' er'))
                                 in tyEqSymAt sig shB w' (instCo (shiftTyThin (liftThin th) b1) c1) (instCo (shiftTyThin (liftThin th) b2) c2) cc' (bodyFn Refl wk l1r1 c1 c2 dc1 dc2)
        )
tyEqSymAt _ ShOther _ _ _ _ (TEqOther eqSh) = TEqOther eqSh

-- | Symmetry of 'TyEq'.
tyEqSym :: foreach (sig :: Sig) (w :: List Entry) (t1 :: Ty) (t2 :: Ty) -> CoerCtx w -> TyEq sig w t1 t2 -> TyEq sig w t2 t1
tyEqSym sig w t1 t2 cc (MkTyEq sh s1 s2 eq) = MkTyEq sh s2 s1 (tyEqSymAt sig sh w t1 t2 cc eq)

-- | Transitivity of 'TyEqAt'.
tyEqTransAt ::
    foreach (sig :: Sig) (sh :: TyShape) (w :: List Entry) (t1 :: Ty) (t2 :: Ty) (t3 :: Ty) ->
    CoerCtx w ->
    TyEqAt sig sh w t1 t2 ->
    TyEqAt sig sh w t2 t3 ->
    TyEqAt sig sh w t1 t3
tyEqTransAt sig ShLeaf _ t1 t2 t3 _ (TEqLeaf s1 _ lr12) (TEqLeaf _ s3 lr23) =
    TEqLeaf s1 s3 (leafTrans sig t1 t2 t3 lr12 lr23)
tyEqTransAt _ ShMatchTy _ _ _ _ _ TEqExact TEqExact = TEqExact
tyEqTransAt _ ShMultTy _ _ _ _ _ TEqExact TEqExact = TEqExact
tyEqTransAt _ (ShCon _) _ _ _ _ _ TEqExact TEqExact = TEqExact
tyEqTransAt sig (ShApp shF shA) w (TApp f1 a1) (TApp f2 a2) (TApp f3 a3) cc (TEqApp ef12 ea12) (TEqApp ef23 ea23) =
    TEqApp (tyEqTransAt sig shF w f1 f2 f3 cc ef12 ef23) (tyEqTransAt sig shA w a1 a2 a3 cc ea12 ea23)
tyEqTransAt sig (ShArr _ shMf shMp shA shB) w (TArr _ mf1 mp1 _ _ a1 b1) (TArr _ mf2 mp2 _ _ a2 b2) (TArr _ mf3 mp3 _ _ a3 b3) cc (TEqArr emf12 emp12 ea12 eb12) (TEqArr emf23 emp23 ea23 eb23) =
    TEqArr
        (tyEqTransAt sig shMf w mf1 mf2 mf3 cc emf12 emf23)
        (tyEqTransAt sig shMp w mp1 mp2 mp3 cc emp12 emp23)
        (tyEqTransAt sig shA w a1 a2 a3 cc ea12 ea23)
        (tyEqTransAt sig shB w b1 b2 b3 cc eb12 eb23)
tyEqTransAt _ (ShPi ModeL _ _ _ _) _ _ _ _ _ (TEqPiLRefl _) eq23 = eq23
tyEqTransAt _ (ShPi ModeL _ _ _ _) _ _ _ _ _ eq12 (TEqPiLRefl _) = eq12
tyEqTransAt sig (ShPi ModeL _ shMp _ shB) w (TPi ModeL _ mp1 _ b1) (TPi ModeL _ mp2 _ b2) (TPi ModeL _ mp3 _ b3) cc (TEqPiL d eqv1 _ decl1 emp12 body12) (TEqPiL _ _ eqv3 decl2 emp23 body23) =
    case groundDeclUnique decl1 decl2 of
        Refl ->
            TEqPiL
                d
                eqv1
                eqv3
                decl1
                (tyEqTransAt sig shMp w mp1 mp2 mp3 cc emp12 emp23)
                (\arg val -> tyEqTransAt sig shB w (instTm b1 arg) (instTm b2 arg) (instTm b3 arg) cc (body12 arg val) (body23 arg val))
tyEqTransAt _ (ShPi ModeP _ _ _ _) _ _ _ _ _ (TEqPiPRefl _) eq23 = eq23
tyEqTransAt _ (ShPi ModeP _ _ _ _) _ _ _ _ _ eq12 (TEqPiPRefl _) = eq12
tyEqTransAt sig (ShPi ModeP _ shMp _ shB) w (TPi ModeP _ mp1 _ b1) (TPi ModeP _ mp2 _ b2) (TPi ModeP _ mp3 _ b3) cc (TEqPiP d eqv1 _ decl1 emp12 body12) (TEqPiP _ _ eqv3 decl2 emp23 body23) =
    case groundDeclUnique decl1 decl2 of
        Refl ->
            TEqPiP
                d
                eqv1
                eqv3
                decl1
                (tyEqTransAt sig shMp w mp1 mp2 mp3 cc emp12 emp23)
                ( \wk i di ->
                    case thinOfWk wk of
                        Is th -> case targetOf w wk of
                            Is w' ->
                                tyEqTransAt
                                    sig
                                    shB
                                    w'
                                    (instTm (shiftTyThin (liftThin th) b1) i)
                                    (instTm (shiftTyThin (liftThin th) b2) i)
                                    (instTm (shiftTyThin (liftThin th) b3) i)
                                    (coerWkTarget cc wk)
                                    (body12 wk i di)
                                    (body23 wk i di)
                )
tyEqTransAt _ (ShCoArr _ _ _) _ _ _ _ _ TEqCoArrRefl eq23 = eq23
tyEqTransAt _ (ShCoArr _ _ _) _ _ _ _ _ eq12 TEqCoArrRefl = eq12
tyEqTransAt sig (ShCoArr sh1 sh2 shB) w (TCoArr _ _ l1 r1 b1) (TCoArr _ _ l2 r2 b2) (TCoArr _ _ l3 r3 b3) cc (TEqCoArr nv1 _ el12 er12 body12) (TEqCoArr _ nv3 el23 er23 body23) =
    TEqCoArr
        nv1
        nv3
        (tyEqTransAt sig sh1 w l1 l2 l3 cc el12 el23)
        (tyEqTransAt sig sh2 w r1 r2 r3 cc er12 er23)
        ( \eqSh wk l1r1 c1 c3 dc1 dc3 ->
            case eqSh of
                Refl ->
                    case thinOfWk wk of
                        Is th -> case targetOf w wk of
                            Is w' ->
                                let cc' = coerWkTarget cc wk
                                    l2' = shiftTyThin th l2
                                    r2' = shiftTyThin th r2
                                    wkTop = coerWkTop l2' r2' w'
                                    wkFull = coerWkComp wk wkTop
                                    el12' = tyEqWkAt sig sh1 w w' th l1 l2 cc wk el12
                                    er12' = tyEqWkAt sig sh1 w w' th r1 r2 cc wk er12
                                    l2r2' = tyEqTransAt sig sh1 w' l2' (shiftTyThin th l1) r2' cc' (tyEqSymAt sig sh1 w' (shiftTyThin th l1) l2' cc' el12') (tyEqTransAt sig sh1 w' (shiftTyThin th l1) (shiftTyThin th r1) r2' cc' l1r1 er12')
                                    l1r1Top = tyEqWkAt sig sh1 w' (ECoer l2' r2' : w') [Zero] (shiftTyThin th l1) (shiftTyThin th r1) cc' wkTop l1r1
                                    l2r2Top = tyEqWkAt sig sh1 w' (ECoer l2' r2' : w') [Zero] l2' r2' cc' wkTop l2r2'
                                    dc1Top = coerWkCo sig w' c1 wkTop dc1
                                    dc2Top = CVar EHere
                                    dc3Top = coerWkCo sig w' c3 wkTop dc3
                                 in case shiftTyThinAppend th [Zero] l1 of
                                        Refl -> case shiftTyThinAppend th [Zero] r1 of
                                            Refl -> case shiftTyThinAppend th [Zero] l2 of
                                                Refl -> case shiftTyThinAppend th [Zero] r2 of
                                                    Refl -> case shiftTyThinAppend th [Zero] l3 of
                                                        Refl -> case shiftTyThinAppend th [Zero] r3 of
                                                            Refl -> case liftThinAppend th [Zero] of
                                                                Refl -> case shiftTyThinAppend (liftThin th) [Succ Zero] b1 of
                                                                    Refl -> case shiftTyThinAppend (liftThin th) [Succ Zero] b2 of
                                                                        Refl -> case shiftTyThinAppend (liftThin th) [Succ Zero] b3 of
                                                                            Refl -> case shiftTyThinInstCo [Zero] (shiftTyThin (liftThin th) b1) c1 of
                                                                                Refl -> case shiftTyThinInstCo [Zero] (shiftTyThin (liftThin th) b3) c3 of
                                                                                    Refl ->
                                                                                        let step12 = body12 Refl wkFull l1r1Top (shiftCo Zero c1) (CoVar Zero) dc1Top dc2Top
                                                                                            step23 = body23 Refl wkFull l2r2Top (CoVar Zero) (shiftCo Zero c3) dc2Top dc3Top
                                                                                            combined =
                                                                                                tyEqTransAt
                                                                                                    sig
                                                                                                    shB
                                                                                                    (ECoer l2' r2' : w')
                                                                                                    (shiftTy Zero (instCo (shiftTyThin (liftThin th) b1) c1))
                                                                                                    (instCo (shiftTy (Succ Zero) (shiftTyThin (liftThin th) b2)) (CoVar Zero))
                                                                                                    (shiftTy Zero (instCo (shiftTyThin (liftThin th) b3) c3))
                                                                                                    (CoerCtxCons cc')
                                                                                                    step12
                                                                                                    step23
                                                                                         in tyEqStrengthenTopAt
                                                                                                sig
                                                                                                shB
                                                                                                w'
                                                                                                l2'
                                                                                                r2'
                                                                                                (instCo (shiftTyThin (liftThin th) b1) c1)
                                                                                                (instCo (shiftTyThin (liftThin th) b3) c3)
                                                                                                cc'
                                                                                                combined
        )
tyEqTransAt _ ShOther _ _ _ _ _ (TEqOther _) (TEqOther eqSh) = TEqOther eqSh

-- | Transitivity of 'TyEq'.
tyEqTrans :: foreach (sig :: Sig) (w :: List Entry) (t1 :: Ty) (t2 :: Ty) (t3 :: Ty) -> CoerCtx w -> TyEq sig w t1 t2 -> TyEq sig w t2 t3 -> TyEq sig w t1 t3
tyEqTrans sig w t1 t2 t3 cc (MkTyEq sh1 s1 s2 eq12) (MkTyEq _ s2' s3 eq23) =
    case s2 of
        Refl -> case s2' of
            Refl -> MkTyEq sh1 s1 s3 (tyEqTransAt sig sh1 w t1 t2 t3 cc eq12 eq23)

--------------------------------------------------------------------------------
-- Part 4: Datatype spine constructors and projections
--------------------------------------------------------------------------------

-- | Pointwise 'TyEq' across two lists of type arguments.
type TyEqList :: Sig -> List Entry -> List Ty -> List Ty -> Type
data TyEqList sig w ts1 ts2 where
    TENil :: TyEqList sig w [] []
    TECons :: TyEq sig w t1 t2 -> TyEqList sig w ts1 ts2 -> TyEqList sig w (t1 : ts1) (t2 : ts2)

-- | Build 'TyEq' across two datatype spines @tConApp d ts1@ and @tConApp d ts2@.
tyEqConApp :: foreach (sig :: Sig) (w :: List Entry) (d :: Nat) (ts1 :: List Ty) (ts2 :: List Ty) -> TyEqList sig w ts1 ts2 -> TyEq sig w (tConApp d ts1) (tConApp d ts2)
tyEqConApp sig w d ts1 ts2 eqs = go (TCon d) (TCon d) ts1 ts2 (tyEqRefl sig w (TCon d)) eqs
  where
    go :: foreach (f1 :: Ty) (f2 :: Ty) (xs :: List Ty) (ys :: List Ty) -> TyEq sig w f1 f2 -> TyEqList sig w xs ys -> TyEq sig w (applyTyArgs f1 xs) (applyTyArgs f2 ys)
    go _ _ [] [] eqF TENil = eqF
    go f1 f2 (a1 : xs) (a2 : ys) (MkTyEq shF sF1 sF2 eqF) (TECons (MkTyEq shA sA1 sA2 eqA) rest) =
        go (TApp f1 a1) (TApp f2 a2) xs ys (MkTyEq (ShApp shF shA) (case sF1 of Refl -> case sA1 of Refl -> Refl) (case sF2 of Refl -> case sA2 of Refl -> Refl) (TEqApp eqF eqA)) rest

-- | Project the three arguments from a 'TyEq' on a 3-argument equality spine @tConApp d [a1, l1, r1] ~ tConApp d [a2, l2, r2]@.
type TyEq3 :: Sig -> List Entry -> Ty -> Ty -> Ty -> Ty -> Ty -> Ty -> Type
data TyEq3 sig w a1 a2 l1 l2 r1 r2 where
    TyEq3 :: TyEq sig w a1 a2 -> TyEq sig w l1 l2 -> TyEq sig w r1 r2 -> TyEq3 sig w a1 a2 l1 l2 r1 r2

-- | Extract the three argument equalities from a 'TyEq' between two equality spines.
tyEqConAppEq3 ::
    foreach (a1 :: Ty) (l1 :: Ty) (r1 :: Ty) ->
    TyEq sig w (tConApp d [a1, l1, r1]) (tConApp d [a2, l2, r2]) ->
    TyEq3 sig w a1 a2 l1 l2 r1 r2
tyEqConAppEq3 a1 l1 r1 (MkTyEq _ Refl Refl eq) = case eq of
    TEqApp (TEqApp (TEqApp TEqExact eqA) eqL) eqR ->
        TyEq3 (MkTyEq (tyShape a1) Refl Refl eqA) (MkTyEq (tyShape l1) Refl Refl eqL) (MkTyEq (tyShape r1) Refl Refl eqR)

-- | Count nested 'ShApp' applications in a 'TyShape'.
appDepth :: TyShape -> Nat
appDepth (ShApp f _) = Succ (appDepth f)
appDepth _ = Zero

-- | @appDepth@ of @applyTyArgs f ts@ adds @lenTys ts@ to @appDepth (tyShape f)@.
appDepthApply :: foreach (f :: Ty) (ts :: List Ty) -> appDepth (tyShape (applyTyArgs f ts)) :~: addDepth (appDepth (tyShape f)) (lenTys ts)
appDepthApply _ [] = Refl
appDepthApply f (a : ts) = case appDepthApply (TApp f a) ts of Refl -> Refl

-- | Tail-recursive addition matching @applyTyArgs@ depth accumulation.
addDepth :: Nat -> Nat -> Nat
addDepth acc Zero = acc
addDepth acc (Succ n) = addDepth (Succ acc) n

-- | @addDepth@ is injective in its second argument when the first argument matches.
addDepthInjR :: foreach (acc :: Nat) (m :: Nat) (n :: Nat) -> addDepth acc m :~: addDepth acc n -> m :~: n
addDepthInjR _ Zero Zero _ = Refl
addDepthInjR acc Zero (Succ n) eq = case addDepthGt acc n eq of {}
addDepthInjR acc (Succ m) Zero eq = case addDepthGt acc m (symEq eq) of {}
addDepthInjR acc (Succ m) (Succ n) eq = case addDepthInjR (Succ acc) m n eq of Refl -> Refl

-- | Symmetry of propositional equality.
symEq :: a :~: b -> b :~: a
symEq Refl = Refl

-- | @acc@ cannot equal @addDepth (Succ acc) n@.
addDepthGt :: foreach (acc :: Nat) (n :: Nat) -> acc :~: addDepth (Succ acc) n -> Void
addDepthGt Zero n eq = case addDepthSucc Zero n of
    Refl -> case eq of {}
addDepthGt (Succ acc) n eq = case addDepthSucc (Succ acc) n of
    Refl -> case eq of
        Refl -> addDepthGt acc n Refl

-- | Pull one 'Succ' out of the accumulator of 'addDepth'.
addDepthSucc :: foreach (acc :: Nat) (n :: Nat) -> addDepth (Succ acc) n :~: Succ (addDepth acc n)
addDepthSucc _ Zero = Refl
addDepthSucc acc (Succ n) = addDepthSucc (Succ acc) n

-- | Project the @k@-th argument from a 'TyEq' between two @tConApp@ spines (supports 'CNthCon' and 'CFieldR').
tyEqConAppProj ::
    foreach (d1 :: Nat) (d2 :: Nat) (ts1 :: List Ty) (ts2 :: List Ty) ->
    TyEq sig w (tConApp d1 ts1) (tConApp d2 ts2) ->
    Lookup ts1 k t1 ->
    Lookup ts2 k t2 ->
    TyEq sig w t1 t2
tyEqConAppProj d1 d2 ts1 ts2 eq@(MkTyEq _ s1 s2 _) l1 l2 =
    let lenEq =
            case appDepthApply (TCon d1) ts1 of
                Refl -> case appDepthApply (TCon d2) ts2 of
                    Refl -> case s1 of
                        Refl -> case s2 of
                            Refl -> addDepthInjR Zero (lenTys ts1) (lenTys ts2) Refl
     in lookupTyEqList (tyEqApplyArgsEq (TCon d1) (TCon d2) ts1 ts2 lenEq eq) l1 l2

-- | Look up matching elements in 'TyEqList'.
lookupTyEqList :: TyEqList sig w ts1 ts2 -> Lookup ts1 k t1 -> Lookup ts2 k t2 -> TyEq sig w t1 t2
lookupTyEqList TENil l1 _ = case l1 of {}
lookupTyEqList (TECons eq _) LHere LHere = eq
lookupTyEqList (TECons _ rest) (LThere l1) (LThere l2) = lookupTyEqList rest l1 l2

-- | Decompose 'TyEq' on equal-length @applyTyArgs@ into pointwise argument equalities.
tyEqApplyArgsEq ::
    foreach (f1 :: Ty) (f2 :: Ty) (ts1 :: List Ty) (ts2 :: List Ty) ->
    lenTys ts1 :~: lenTys ts2 ->
    TyEq sig w (applyTyArgs f1 ts1) (applyTyArgs f2 ts2) ->
    TyEqList sig w ts1 ts2
tyEqApplyArgsEq _ _ [] [] _ _ = TENil
tyEqApplyArgsEq f1 f2 (a1 : ts1) (a2 : ts2) Refl eq =
    case tyEqApplyHead (TApp f1 a1) (TApp f2 a2) ts1 ts2 Refl eq of
        MkTyEq _ Refl Refl (TEqApp _ eqA) ->
            TECons (MkTyEq (tyShape a1) Refl Refl eqA) (tyEqApplyArgsEq (TApp f1 a1) (TApp f2 a2) ts1 ts2 Refl eq)
tyEqApplyArgsEq _ _ [] (_ : _) eq _ = case eq of {}
tyEqApplyArgsEq _ _ (_ : _) [] eq _ = case eq of {}

-- | Extract the head equality from equal-length @applyTyArgs f1 ts1 ≈ applyTyArgs f2 ts2@.
tyEqApplyHead ::
    foreach (f1 :: Ty) (f2 :: Ty) (ts1 :: List Ty) (ts2 :: List Ty) ->
    lenTys ts1 :~: lenTys ts2 ->
    TyEq sig w (applyTyArgs f1 ts1) (applyTyArgs f2 ts2) ->
    TyEq sig w f1 f2
tyEqApplyHead _ _ [] [] _ eq = eq
tyEqApplyHead f1 f2 (a1 : ts1) (a2 : ts2) Refl eq =
    case tyEqApplyHead (TApp f1 a1) (TApp f2 a2) ts1 ts2 Refl eq of
        MkTyEq _ Refl Refl (TEqApp eqF _) -> MkTyEq (tyShape f1) Refl Refl eqF
tyEqApplyHead _ _ [] (_ : _) eq _ = case eq of {}
tyEqApplyHead _ _ (_ : _) [] eq _ = case eq of {}

--------------------------------------------------------------------------------
-- Part 5: Semantic worlds and world merging
--------------------------------------------------------------------------------

-- | A coercion-only 'WfCtx' whose every equation holds in 'TyEq'.
type FunExtWorld :: Sig -> List Entry -> Type
data FunExtWorld sig w where
    WEmpty :: FunExtWorld sig []
    WCons ::
        forall sig w t1 t2.
        FunExtWorld sig w ->
        WfEntry sig w (ECoer t1 t2) ->
        TyEq sig w t1 t2 ->
        FunExtWorld sig (ECoer t1 t2 : w)

-- | Every semantic world is a coercion-only context.
worldCoerCtx :: FunExtWorld sig w -> CoerCtx w
worldCoerCtx WEmpty = CoerCtxNil
worldCoerCtx (WCons fw _ _) = CoerCtxCons (worldCoerCtx fw)

-- | Every semantic world is a well-formed kernel context.
worldWfCtx :: FunExtWorld sig w -> WfCtx sig w
worldWfCtx WEmpty = EmptyCtx
worldWfCtx (WCons fw we _) = ExtendCtx we (worldWfCtx fw)

-- | Every nominal coercion variable in a semantic world has 'TyEq'-related endpoints.
worldLookupEq ::
    foreach (sig :: Sig) (w :: List Entry) ->
    FunExtWorld sig w ->
    LookupEntry w x (ECoer t1 t2) ->
    TyEq sig w t1 t2
worldLookupEq _ [] WEmpty l = case l of {}
worldLookupEq sig (ECoer a b : w) (WCons fw _ eq) EHere =
    tyEqWk sig w (ECoer a b : w) [Zero] a b (worldCoerCtx fw) (coerWkTop a b w) eq
worldLookupEq sig (ECoer a b : w) (WCons fw _ _) (EThere l) =
    case lookupEntryOf w l of
        Is en -> case shiftEntryCoerInv en Refl of
            IsCoerEntry t10 t20 Refl ->
                tyEqWk sig w (ECoer a b : w) [Zero] t10 t20 (worldCoerCtx fw) (coerWkTop a b w) (worldLookupEq sig w fw l)

-- | Recover the looked-up entry from a 'LookupEntry' witness.
lookupEntryOf :: foreach (w :: List Entry) -> LookupEntry w x en -> Is en
lookupEntryOf (en : _) EHere = Is (shiftEntry Zero en)
lookupEntryOf (_ : w) (EThere l) = case lookupEntryOf w l of Is en -> Is (shiftEntry Zero en)

-- | Inversion of @shiftEntry Zero en = ECoer t1 t2@.
type IsCoerEntry :: Entry -> Ty -> Ty -> Type
data IsCoerEntry en t1 t2 where
    IsCoerEntry ::
        forall en.
        foreach (t10 :: Ty) (t20 :: Ty) ->
        en :~: ECoer t10 t20 ->
        IsCoerEntry en (shiftTy Zero t10) (shiftTy Zero t20)

-- | If @shiftEntry Zero en@ is an 'ECoer', then @en@ is an 'ECoer'.
shiftEntryCoerInv :: foreach (en :: Entry) -> shiftEntry Zero en :~: ECoer t1 t2 -> IsCoerEntry en t1 t2
shiftEntryCoerInv (ECoer t10 t20) Refl = IsCoerEntry t10 t20 Refl
shiftEntryCoerInv (EType _) eq = case eq of {}
shiftEntryCoerInv (ETerm _) eq = case eq of {}
shiftEntryCoerInv (ERet _) eq = case eq of {}
shiftEntryCoerInv (ETypeR _) eq = case eq of {}
shiftEntryCoerInv (ECoerR _ _) eq = case eq of {}
shiftEntryCoerInv (ESizeOrd _) eq = case eq of {}
shiftEntryCoerInv (ESizeSub _ _) eq = case eq of {}

-- | Result of merging two semantic worlds into a common semantic world.
type MergedWorld :: Sig -> List Entry -> List Entry -> Type
data MergedWorld sig w1 w2 where
    MergedWorld ::
        forall sig w1 w2.
        foreach (w3 :: List Entry) (th1 :: Thin) (th2 :: Thin) ->
        FunExtWorld sig w3 ->
        CoerWk th1 w1 w3 ->
        CoerWk th2 w2 w3 ->
        MergedWorld sig w1 w2

-- | Merge any two semantic worlds into a common semantic world.
mergeWorlds ::
    foreach (sig :: Sig) (w1 :: List Entry) (w2 :: List Entry) ->
    FunExtWorld sig w1 ->
    FunExtWorld sig w2 ->
    MergedWorld sig w1 w2
mergeWorlds _ [] w2 WEmpty fw2 =
    case coerWkFromEmpty w2 (worldCoerCtx fw2) of
        CoerWkFromEmpty th1 wk1 -> MergedWorld w2 th1 [] fw2 wk1 CWId
mergeWorlds sig (ECoer t1 t2 : w1) w2 (WCons fw1 (NomEntry k1 k2) eq1) fw2 =
    case mergeWorlds sig w1 w2 fw1 fw2 of
        MergedWorld w3 th1 th2 fw3 wk1 wk2 ->
            let t1' = shiftTyThin th1 t1
                t2' = shiftTyThin th1 t2
                we' = NomEntry (coerWkKind sig w1 t1 wk1 k1) (coerWkKind sig w1 t2 wk1 k2)
                eq' = tyEqWk sig w1 w3 th1 t1 t2 (worldCoerCtx fw1) wk1 eq1
                fw3' = WCons fw3 we' eq'
                wk2' = coerWkComp wk2 (coerWkTop t1' t2' w3)
             in case shiftEntryCoerThin th1 t1 t2 of
                    Refl -> MergedWorld (ECoer t1' t2' : w3) (liftThin th1) (appendThin th2 [Zero]) fw3' (coerWkLift (ECoer t1 t2) wk1) wk2'

--------------------------------------------------------------------------------
-- Part 6: Fragment-F kinding and Lemmas 4', 5, and K
--------------------------------------------------------------------------------

-- | A syntactically closed type with no free variables of any sort.
type ClosedTy :: Ty -> Type
data ClosedTy t where
    CTMatchTy :: ClosedTy TMatchability
    CTMultTy :: ClosedTy TMultiplicity
    CTMatch :: ClosedTy (TTm (EMatch m))
    CTMultOne :: ClosedTy TMultOne
    CTMultMany :: ClosedTy TMultMany
    CTCon :: ClosedTy (TCon d)
    CTApp :: ClosedTy f -> ClosedTy a -> ClosedTy (TApp f a)
    CTArr :: ClosedTy mf -> ClosedTy mp -> ClosedTy a -> ClosedTy b -> ClosedTy (TArr tm mf mp TypeHeadLifted TypeHeadLifted a b)

-- | A syntactically closed kind invariant under shifting and substitution.
type ClosedKind :: Kind -> Type
data ClosedKind k where
    CKType :: ClosedKind KType
    CKTy :: ClosedTy t -> ClosedKind (KVal t)
    CKFun :: ClosedTy mf -> ClosedKind k1 -> ClosedKind k2 -> ClosedKind (KFun mf k1 k2)

-- | Every closed fragment-F index kind is a 'ClosedKind'.
idxKindFToClosed :: IdxKindF sig k -> ClosedKind k
idxKindFToClosed (IKFData _) = CKTy CTCon
idxKindFToClosed (IKFFun _ _) = CKTy (CTArr CTMatch CTMultMany CTCon CTCon)
idxKindFToClosed IKFMatch = CKTy CTMatchTy
idxKindFToClosed IKFMult = CKTy CTMultTy

-- | Shifting leaves a 'ClosedTy' unchanged.
closedTyShift :: foreach (c :: Nat) -> ClosedTy t -> shiftTy c t :~: t
closedTyShift _ CTMatchTy = Refl
closedTyShift _ CTMultTy = Refl
closedTyShift _ CTMatch = Refl
closedTyShift _ CTMultOne = Refl
closedTyShift _ CTMultMany = Refl
closedTyShift _ CTCon = Refl
closedTyShift c (CTApp cf ca) = case closedTyShift c cf of
    Refl -> case closedTyShift c ca of Refl -> Refl
closedTyShift c (CTArr cmf cmp ca cb) = case closedTyShift c cmf of
    Refl -> case closedTyShift c cmp of
        Refl -> case closedTyShift c ca of
            Refl -> case closedTyShift c cb of Refl -> Refl

-- | Substituting leaves a 'ClosedTy' unchanged.
closedTySubst :: foreach (c :: Nat) (s :: Repl) -> ClosedTy t -> substTy c s t :~: t
closedTySubst _ _ CTMatchTy = Refl
closedTySubst _ _ CTMultTy = Refl
closedTySubst _ _ CTMatch = Refl
closedTySubst _ _ CTMultOne = Refl
closedTySubst _ _ CTMultMany = Refl
closedTySubst _ _ CTCon = Refl
closedTySubst c s (CTApp cf ca) = case closedTySubst c s cf of
    Refl -> case closedTySubst c s ca of Refl -> Refl
closedTySubst c s (CTArr cmf cmp ca cb) = case closedTySubst c s cmf of
    Refl -> case closedTySubst c s cmp of
        Refl -> case closedTySubst c s ca of
            Refl -> case closedTySubst c s cb of Refl -> Refl

-- | Shifting leaves a 'ClosedKind' unchanged.
closedKindShift :: foreach (c :: Nat) -> ClosedKind k -> shiftKind c k :~: k
closedKindShift _ CKType = Refl
closedKindShift c (CKTy ct) = case closedTyShift c ct of Refl -> Refl
closedKindShift c (CKFun cmf ck1 ck2) = case closedTyShift c cmf of
    Refl -> case closedKindShift c ck1 of
        Refl -> case closedKindShift (Succ c) ck2 of Refl -> Refl

-- | Substituting leaves a 'ClosedKind' unchanged.
closedKindSubst :: foreach (c :: Nat) (s :: Repl) -> ClosedKind k -> substKind c s k :~: k
closedKindSubst _ _ CKType = Refl
closedKindSubst c s (CKTy ct) = case closedTySubst c s ct of Refl -> Refl
closedKindSubst c s (CKFun cmf ck1 ck2) = case closedTySubst c s cmf of
    Refl -> case closedKindSubst c s ck1 of
        Refl -> case closedKindSubst (Succ c) (shiftRepl Zero s) ck2 of Refl -> Refl

-- | Thinning leaves a 'ClosedKind' unchanged.
closedKindShiftThin :: foreach (th :: Thin) -> ClosedKind k -> shiftKindThin th k :~: k
closedKindShiftThin [] _ = Refl
closedKindShiftThin (c : cs) ck = case closedKindShift c ck of Refl -> closedKindShiftThin cs ck

-- | Thinning-based closing substitutions leave a 'ClosedKind' unchanged.
closedKindActThin :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) -> ClosedKind k -> actKindThin th c sl k :~: k
closedKindActThin th c [] ck = closedKindShiftThin (liftThinN c th) ck
closedKindActThin th c (item : rest) ck =
    case closedKindActThin th (Succ c) rest ck of
        Refl -> closedKindSubst c (shiftReplN c (closeItemRepl item)) ck

-- | Fragment-F well-kinded type or leaf derivation in an arbitrary context @g@.
type FKinded :: Sig -> List Entry -> Ty -> Kind -> Type
data FKinded sig g t k where
    FKLeaf ::
        tyShape t :~: ShLeaf ->
        ClosedKind k ->
        HasKind sig g t k ->
        FKinded sig g t k
    FKMatchTy :: FKinded sig g TMatchability KType
    FKMultTy :: FKinded sig g TMultiplicity KType
    FKCon :: HasKind sig g (TCon d) k -> FKinded sig g (TCon d) k
    FKApp ::
        FKinded sig g f (KFun m k1 k2) ->
        FKinded sig g a k1 ->
        HasKind sig g (TApp f a) (substKind Zero (typeRepl a) k2) ->
        FKinded sig g (TApp f a) (substKind Zero (typeRepl a) k2)
    FKArr ::
        FKinded sig g mf (KVal TMatchability) ->
        FKinded sig g mp (KVal TMultiplicity) ->
        FKinded sig g a KType ->
        FKinded sig g b KType ->
        FKinded sig g (TArr tm mf mp TypeHeadLifted TypeHeadLifted a b) KType
    FKPi ::
        forall sig g tm vis mp d b dom.
        mkRetFun tm vis mp (TCon d) b :~: TPi tm vis mp (TCon d) b ->
        GroundDecl sig dom d ->
        HasKind sig g (TCon d) KType ->
        FKinded sig g mp (KVal TMultiplicity) ->
        FKinded sig (ERet (TCon d) : g) b KType ->
        FKinded sig g (TPi tm vis mp (TCon d) b) KType
    FKCoArr ::
        WfResultKind sig g k1 ->
        WfResultKind sig g k2 ->
        FKinded sig g l k1 ->
        FKinded sig g r k2 ->
        FKinded sig (ECoer l r : g) b KType ->
        FKinded sig g (TCoArr k1 k2 l r b) KType

-- | Forget the fragment-F structure of an 'FKinded' derivation to obtain 'HasKind'.
fKindedToHasKind :: FKinded sig g t k -> HasKind sig g t k
fKindedToHasKind (FKLeaf _ _ hk) = hk
fKindedToHasKind FKMatchTy = KMatchability
fKindedToHasKind FKMultTy = KMultiplicity
fKindedToHasKind (FKCon hk) = hk
fKindedToHasKind (FKApp _ _ hk) = hk
fKindedToHasKind (FKArr fmf fmp fa fb) = kArrLifted (fKindedToHasKind fmf) (fKindedToHasKind fmp) (fKindedToHasKind fa) (fKindedToHasKind fb)
fKindedToHasKind (FKPi eqPi _ kd fmp fb) = KPi eqPi (fKindedToHasKind fmp) kd (fKindedToHasKind fb)
fKindedToHasKind (FKCoArr wrk1 wrk2 fl fr fb) = KCoArr wrk1 wrk2 (fKindedToHasKind fl) (fKindedToHasKind fr) (fKindedToHasKind fb)

-- | Shift a coercion @n@ times at index zero.
shiftCoN :: Nat -> Co -> Co
shiftCoN Zero co = co
shiftCoN (Succ n) co = shiftCo Zero (shiftCoN n co)

-- | Shifting @coerRepl co@ @n@ times at index zero equals @coerRepl (shiftCoN n co)@.
shiftReplNCoer :: foreach (n :: Nat) (co :: Co) -> shiftReplN n (coerRepl co) :~: coerRepl (shiftCoN n co)
shiftReplNCoer Zero _ = Refl
shiftReplNCoer (Succ n) co = case shiftReplNCoer n co of Refl -> Refl

-- | Build 'CoerAt' for an 'ECoer' entry sitting immediately below an innermost-first prefix @pre@.
coerAtAppendOne :: foreach (a :: Ty) (b :: Ty) (w :: List Entry) (pre :: List Entry) -> CoerAt (appendCtx pre (ECoer a b : w)) (lenCtx pre)
coerAtAppendOne _ _ _ [] = CAHere
coerAtAppendOne a b w (_ : pre) = CAThere (coerAtAppendOne a b w pre)

-- | Applying a well-typed 'CloseSub' preserves 'tyShape' of any well-kinded type.
tyShapeActTyThin ::
    foreach (sig :: Sig) (g :: List Entry) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl :: List CloseItem) (t :: Ty) ->
    CloseSub m sig g w0 w th sl ->
    HasKind sig (appendCtx g w0) t k ->
    tyShape (actTyThin th Zero sl t) :~: tyShape t
tyShapeActTyThin sig g w0 w th sl t sub hk = tyShapeActTyThinLoc sig g w0 w th sl [] t sub hk

-- | Single-binder version of 'tyShapeActTyThin'.
tyShapeActTyThinAt1 ::
    foreach (sig :: Sig) (g :: List Entry) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl :: List CloseItem) (en :: Entry) (t :: Ty) ->
    CloseSub m sig g w0 w th sl ->
    HasKind sig (en : appendCtx g w0) t k ->
    tyShape (actTyThin th (Succ Zero) sl t) :~: tyShape t
tyShapeActTyThinAt1 sig g w0 w th sl en t sub hk = tyShapeActTyThinLoc sig g w0 w th sl [en] t sub hk

-- | General local-prefix version of 'tyShapeActTyThin'.
tyShapeActTyThinLoc ::
    foreach (sig :: Sig) (g :: List Entry) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl :: List CloseItem) (loc :: List Entry) (t :: Ty) ->
    CloseSub m sig g w0 w th sl ->
    HasKind sig (appendCtx loc (appendCtx g w0)) t k ->
    tyShape (actTyThin th (lenCtx loc) sl t) :~: tyShape t
tyShapeActTyThinLoc _ [] _ _ th [] loc t (CSId _) _ = tyShapeShiftThin (liftThinN (lenCtx loc) th) t
tyShapeActTyThinLoc sig (en : g) w0 w th (MkCloseItem _ _ : rest) loc t (CSCons _ sub hit) hk =
    case appendCtxAssoc loc [en] (appendCtx g w0) of
        Refl -> case lenAppendOne loc en of
            Refl ->
                let eqRec = tyShapeActTyThinLoc sig g w0 w th rest (appendCtx loc [en]) t sub hk
                 in case eqRec of
                        Refl -> case hit of
                            CHTerm (Is e) ns de ->
                                case shiftReplNCoh (lenCtx loc) (RANom (CoRefl unitBody)) e of
                                    Refl ->
                                        let shLeaf = case tyShapeReflectShiftEN (lenCtx loc) e of
                                                Refl -> tyShapeReflectTyped e de ns
                                         in tyShapeSubstLeaf
                                                (lenCtx loc)
                                                (reflect (shiftEN (lenCtx loc) e))
                                                (shiftEvidenceN (lenCtx loc) (RANom (CoRefl unitBody)))
                                                (shiftEN (lenCtx loc) e)
                                                (actTyThin th (Succ (lenCtx loc)) rest t)
                                                shLeaf
                            CHRet (Is e) ns de ->
                                case shiftReplNCoh (lenCtx loc) (RANom (CoRefl unitBody)) e of
                                    Refl ->
                                        let shLeaf = case tyShapeReflectShiftEN (lenCtx loc) e of
                                                Refl -> tyShapeReflectTyped e de ns
                                         in tyShapeSubstLeaf
                                                (lenCtx loc)
                                                (reflect (shiftEN (lenCtx loc) e))
                                                (shiftEvidenceN (lenCtx loc) (RANom (CoRefl unitBody)))
                                                (shiftEN (lenCtx loc) e)
                                                (actTyThin th (Succ (lenCtx loc)) rest t)
                                                shLeaf
                            CHCoer (Is co) _ ->
                                let hkMid = closeSubKindLoc sig g w0 w th rest (appendCtx loc [en]) t sub hk
                                 in case actLocAppendOne th rest loc en of
                                        Refl -> case appendCtxAssoc (actLocShift1 th rest loc) [actEntryThin th Zero rest en] w of
                                            Refl -> case lenActLocShift1 th rest loc of
                                                Refl -> case actEntryThin th Zero rest en of
                                                    ECoer ea eb ->
                                                        let nv = coerNoVarKind sig (lenCtx loc) (coerAtAppendOne ea eb w (actLocShift1 th rest loc)) hkMid
                                                         in case shiftReplNCoer (lenCtx loc) co of
                                                                Refl -> tyShapeSubstCoer (lenCtx loc) (shiftCoN (lenCtx loc) co) (actTyThin th (Succ (lenCtx loc)) rest t) nv

-- | Helper: type canonical ground values in any coercion-only context.
groundValueInCoer ::
    foreach (sig :: Sig) (w :: List Entry) (d :: Nat) (arg :: Expr) ->
    CoerCtx w ->
    GroundDecl sig dom d ->
    GroundValue dom d arg ->
    HasTypeM Irrel sig w arg (TCon d)
groundValueInCoer sig w d arg cc decl val =
    case coerWkFromEmpty w cc of
        CoerWkFromEmpty th wk ->
            case shiftGroundValueThin th d val of
                Refl -> case shiftConThin th d of
                    Refl -> coerWkTy sig [] arg wk (toIrrel (groundValueHasType decl val))

-- | Construct 'TyEq' between two leaf types with matching kinding and joinable erasures.
tyEqFromJoinKinded ::
    foreach (sig :: Sig) (w :: List Entry) (t1 :: Ty) (t2 :: Ty) ->
    CoerCtx w ->
    KindAgree sig w t1 t2 ->
    JoinNom sig (eraseTy t1) (eraseTy t2) ->
    tyShape t1 :~: ShLeaf ->
    tyShape t2 :~: ShLeaf ->
    TyEq sig w t1 t2
tyEqFromJoinKinded _ _ _ _ _ ka j s1 s2 = MkTyEq ShLeaf s1 s2 (TEqLeaf s1 s2 (LeafJoin ka j))

{- | Lemma K (closing-pair semantic type equality on fragment F):
applying any two well-typed closing substitutions with pairwise joinable
erasures to a fragment-F kinded type yields 'TyEq'-related closed types.
-}
lemmaK ::
    foreach (sig :: Sig) (g :: List Entry) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl1 :: List CloseItem) (sl2 :: List CloseItem) (t :: Ty) ->
    CoerCtx w ->
    CloseSub Irrel sig g w0 w th sl1 ->
    CloseSub Irrel sig g w0 w th sl2 ->
    All2 (JoinNom sig) (eraseCloseSub sl1) (eraseCloseSub sl2) ->
    FKinded sig (appendCtx g w0) t k ->
    TyEq sig w (actTyThin th Zero sl1 t) (actTyThin th Zero sl2 t)
lemmaK sig g w0 w th sl1 sl2 t _ sub1 sub2 joins (FKLeaf eqSh ck hk) =
    let hk1 = closeSubKind sig g w0 w th sl1 t sub1 hk
        hk2 = closeSubKind sig g w0 w th sl2 t sub2 hk
     in case closedKindActThin th Zero sl1 ck of
            Refl -> case closedKindActThin th Zero sl2 ck of
                Refl ->
                    let ka =
                            KindAgree
                                (\h -> case kindUnique h hk1 of Refl -> hk2)
                                (\h -> case kindUnique h hk2 of Refl -> hk1)
                     in case tyShapeActTyThin sig g w0 w th sl1 t sub1 hk of
                            Refl -> case tyShapeActTyThin sig g w0 w th sl2 t sub2 hk of
                                Refl -> case eqSh of
                                    Refl -> case eraseActTyThin th Zero sl1 t of
                                        Refl -> case eraseActTyThin th Zero sl2 t of
                                            Refl ->
                                                MkTyEq
                                                    ShLeaf
                                                    Refl
                                                    Refl
                                                    (TEqLeaf Refl Refl (LeafJoin ka (joinNomActUThin th Zero (eraseCloseSub sl1) (eraseCloseSub sl2) (eraseTy t) (eraseTy t) joins joinNomRefl)))
lemmaK _ _ _ _ th sl1 sl2 TMatchability _ _ _ _ FKMatchTy =
    case actTyThinMatch th Zero sl1 of
        Refl -> case actTyThinMatch th Zero sl2 of
            Refl -> MkTyEq ShMatchTy Refl Refl TEqExact
lemmaK _ _ _ _ th sl1 sl2 TMultiplicity _ _ _ _ FKMultTy =
    case actTyThinMult th Zero sl1 of
        Refl -> case actTyThinMult th Zero sl2 of
            Refl -> MkTyEq ShMultTy Refl Refl TEqExact
lemmaK _ _ _ _ th sl1 sl2 (TCon d) _ _ _ _ (FKCon _) =
    case actTyThinCon th Zero sl1 d of
        Refl -> case actTyThinCon th Zero sl2 d of
            Refl -> MkTyEq (ShCon d) Refl Refl TEqExact
lemmaK sig g w0 w th sl1 sl2 (TApp f a) cc sub1 sub2 joins (FKApp ff fa _) =
    case actTyThinApp th Zero sl1 f a of
        Refl -> case actTyThinApp th Zero sl2 f a of
            Refl -> case lemmaK sig g w0 w th sl1 sl2 f cc sub1 sub2 joins ff of
                MkTyEq shF sF1 sF2 eqF -> case lemmaK sig g w0 w th sl1 sl2 a cc sub1 sub2 joins fa of
                    MkTyEq shA sA1 sA2 eqA ->
                        MkTyEq
                            (ShApp shF shA)
                            (case sF1 of Refl -> case sA1 of Refl -> Refl)
                            (case sF2 of Refl -> case sA2 of Refl -> Refl)
                            (TEqApp eqF eqA)
lemmaK sig g w0 w th sl1 sl2 (TArr tm mf mp h1 h2 a b) cc sub1 sub2 joins (FKArr fmf fmp fa fb) =
    case actTyThinArr th Zero sl1 tm mf mp h1 h2 a b of
        Refl -> case actTyThinArr th Zero sl2 tm mf mp h1 h2 a b of
            Refl -> case actTyThinTypeHeadLifted th Zero sl1 of
                Refl -> case actTyThinTypeHeadLifted th Zero sl2 of
                    Refl -> case lemmaK sig g w0 w th sl1 sl2 mf cc sub1 sub2 joins fmf of
                        MkTyEq shMf smf1 smf2 emf -> case lemmaK sig g w0 w th sl1 sl2 mp cc sub1 sub2 joins fmp of
                            MkTyEq shMp smp1 smp2 emp -> case lemmaK sig g w0 w th sl1 sl2 a cc sub1 sub2 joins fa of
                                MkTyEq shA sa1 sa2 ea -> case lemmaK sig g w0 w th sl1 sl2 b cc sub1 sub2 joins fb of
                                    MkTyEq shB sb1 sb2 eb ->
                                        MkTyEq
                                            (ShArr tm shMf shMp shA shB)
                                            (case smf1 of Refl -> case smp1 of Refl -> case sa1 of Refl -> case sb1 of Refl -> Refl)
                                            (case smf2 of Refl -> case smp2 of Refl -> case sa2 of Refl -> case sb2 of Refl -> Refl)
                                            (TEqArr emf emp ea eb)
lemmaK sig g w0 w th sl1 sl2 (TPi ModeL vis mp (TCon d) b) cc sub1 sub2 joins (FKPi _ decl _ fmp fb) =
    case actTyThinPi th Zero sl1 ModeL vis mp (TCon d) b of
        Refl -> case actTyThinPi th Zero sl2 ModeL vis mp (TCon d) b of
            Refl -> case actTyThinCon th Zero sl1 d of
                Refl -> case actTyThinCon th Zero sl2 d of
                    Refl -> case lemmaK sig g w0 w th sl1 sl2 mp cc sub1 sub2 joins fmp of
                        MkTyEq shMp smp1 smp2 emp ->
                            let hb = fKindedToHasKind fb
                             in case tyShapeActTyThinAt1 sig g w0 w th sl1 (ERet (TCon d)) b sub1 hb of
                                    Refl -> case tyShapeActTyThinAt1 sig g w0 w th sl2 (ERet (TCon d)) b sub2 hb of
                                        Refl ->
                                            MkTyEq
                                                (ShPi ModeL (retClass vis) shMp (ShCon d) (tyShape b))
                                                (case smp1 of Refl -> Refl)
                                                (case smp2 of Refl -> Refl)
                                                ( TEqPiL
                                                    d
                                                    Refl
                                                    Refl
                                                    decl
                                                    emp
                                                    ( \arg val ->
                                                        case actEntryThinRet th Zero sl1 (TCon d) of
                                                            Refl -> case actEntryThinRet th Zero sl2 (TCon d) of
                                                                Refl ->
                                                                    let dArg = groundValueInCoer sig w d arg cc decl val
                                                                        sub1' = CSCons (Is (ERet (TCon d))) sub1 (CHRet (Is arg) Refl dArg)
                                                                        sub2' = CSCons (Is (ERet (TCon d))) sub2 (CHRet (Is arg) Refl dArg)
                                                                        joins' = ACons2 (joinNomRefl @sig @(eraseE arg)) joins
                                                                     in case lemmaK sig (ERet (TCon d) : g) w0 w th (MkCloseItem (RANom (CoRefl unitBody)) arg : sl1) (MkCloseItem (RANom (CoRefl unitBody)) arg : sl2) b cc sub1' sub2' joins' fb of
                                                                            MkTyEq _ s1' _ eqB ->
                                                                                case tyShapeInstTmGround (actTyThin th (Succ Zero) sl1 b) arg val of
                                                                                    Refl -> case s1' of Refl -> eqB
                                                    )
                                                )
lemmaK sig g w0 w th sl1 sl2 (TPi ModeP vis mp (TCon d) b) cc sub1 sub2 joins (FKPi _ decl _ fmp fb) =
    case actTyThinPi th Zero sl1 ModeP vis mp (TCon d) b of
        Refl -> case actTyThinPi th Zero sl2 ModeP vis mp (TCon d) b of
            Refl -> case actTyThinCon th Zero sl1 d of
                Refl -> case actTyThinCon th Zero sl2 d of
                    Refl -> case lemmaK sig g w0 w th sl1 sl2 mp cc sub1 sub2 joins fmp of
                        MkTyEq shMp smp1 smp2 emp ->
                            let hb = fKindedToHasKind fb
                             in case tyShapeActTyThinAt1 sig g w0 w th sl1 (ERet (TCon d)) b sub1 hb of
                                    Refl -> case tyShapeActTyThinAt1 sig g w0 w th sl2 (ERet (TCon d)) b sub2 hb of
                                        Refl ->
                                            MkTyEq
                                                (ShPi ModeP (retClass vis) shMp (ShCon d) (tyShape b))
                                                (case smp1 of Refl -> Refl)
                                                (case smp2 of Refl -> Refl)
                                                ( TEqPiP
                                                    d
                                                    Refl
                                                    Refl
                                                    decl
                                                    emp
                                                    ( \wk2 arg dArg ->
                                                        case thinOfWk wk2 of
                                                            Is th2 -> case targetOf w wk2 of
                                                                Is w' ->
                                                                    let cc' = coerWkTarget cc wk2
                                                                        sub1W = closeSubWk sig g w0 w th sl1 sub1 wk2
                                                                        sub2W = closeSubWk sig g w0 w th sl2 sub2 wk2
                                                                        joinsW = joinNomShiftCloseSub th2 sl1 sl2 joins
                                                                        th' = appendThin th th2
                                                                        sl1W = shiftCloseSubThin th2 sl1
                                                                        sl2W = shiftCloseSubThin th2 sl2
                                                                     in case actEntryThinRet th' Zero sl1W (TCon d) of
                                                                            Refl -> case actEntryThinRet th' Zero sl2W (TCon d) of
                                                                                Refl -> case actTyThinCon th' Zero sl1W d of
                                                                                    Refl -> case actTyThinCon th' Zero sl2W d of
                                                                                        Refl ->
                                                                                            let sub1' = CSCons (Is (ERet (TCon d))) sub1W (CHRet (Is arg) Refl dArg)
                                                                                                sub2' = CSCons (Is (ERet (TCon d))) sub2W (CHRet (Is arg) Refl dArg)
                                                                                                joins' = ACons2 (joinNomRefl @sig @(eraseE arg)) joinsW
                                                                                             in case liftThinNSucc Zero th2 of
                                                                                                    Refl -> case liftThinNZero th2 of
                                                                                                        Refl -> case actTyThinWk th th2 (Succ Zero) sl1 b of
                                                                                                            Refl -> case actTyThinWk th th2 (Succ Zero) sl2 b of
                                                                                                                Refl ->
                                                                                                                    case lemmaK sig (ERet (TCon d) : g) w0 w' th' (MkCloseItem (RANom (CoRefl unitBody)) arg : sl1W) (MkCloseItem (RANom (CoRefl unitBody)) arg : sl2W) b cc' sub1' sub2' joins' fb of
                                                                                                                        MkTyEq _ s1' _ eqB ->
                                                                                                                            case tyShapeInstTmTyped (shiftTyThin (liftThin th2) (actTyThin th (Succ Zero) sl1 b)) arg dArg Refl of
                                                                                                                                Refl -> case tyShapeShiftThin (liftThin th2) (actTyThin th (Succ Zero) sl1 b) of
                                                                                                                                    Refl -> case s1' of Refl -> eqB
                                                    )
                                                )
lemmaK sig g w0 w th sl1 sl2 (TCoArr k1 k2 l r b) cc sub1 sub2 joins (FKCoArr _ _ fl fr fb) =
    case actTyThinCoArr th Zero sl1 k1 k2 l r b of
        Refl -> case actTyThinCoArr th Zero sl2 k1 k2 l r b of
            Refl -> case lemmaK sig g w0 w th sl1 sl2 l cc sub1 sub2 joins fl of
                MkTyEq sh1 sl1Eq sl2Eq el -> case lemmaK sig g w0 w th sl1 sl2 r cc sub1 sub2 joins fr of
                    MkTyEq sh2 sr1Eq sr2Eq er ->
                        case actEntryThinCoer th Zero sl1 l r of
                            Refl -> case actEntryThinCoer th Zero sl2 l r of
                                Refl ->
                                    let hb = fKindedToHasKind fb
                                        hb1 = closeSubKindAt1 sig g w0 w th sl1 (ECoer l r) b sub1 hb
                                        hb2 = closeSubKindAt1 sig g w0 w th sl2 (ECoer l r) b sub2 hb
                                        nv1 = coerNoVarKind sig Zero CAHere hb1
                                        nv2 = coerNoVarKind sig Zero CAHere hb2
                                     in case tyShapeActTyThinAt1 sig g w0 w th sl1 (ECoer l r) b sub1 hb of
                                            Refl -> case tyShapeActTyThinAt1 sig g w0 w th sl2 (ECoer l r) b sub2 hb of
                                                Refl ->
                                                    MkTyEq
                                                        (ShCoArr sh1 sh2 (tyShape b))
                                                        (case sl1Eq of Refl -> case sr1Eq of Refl -> Refl)
                                                        (case sl2Eq of Refl -> case sr2Eq of Refl -> Refl)
                                                        ( TEqCoArr
                                                            nv1
                                                            nv2
                                                            el
                                                            er
                                                            ( \_ wk2 _ c1 c2 dc1 dc2 ->
                                                                case thinOfWk wk2 of
                                                                    Is th2 -> case targetOf w wk2 of
                                                                        Is w' ->
                                                                            let cc' = coerWkTarget cc wk2
                                                                                sub1W = closeSubWk sig g w0 w th sl1 sub1 wk2
                                                                                sub2W = closeSubWk sig g w0 w th sl2 sub2 wk2
                                                                                joinsW = joinNomShiftCloseSub th2 sl1 sl2 joins
                                                                                th' = appendThin th th2
                                                                                sl1W = shiftCloseSubThin th2 sl1
                                                                                sl2W = shiftCloseSubThin th2 sl2
                                                                             in case liftThinNZero th2 of
                                                                                    Refl -> case liftThinNSucc Zero th2 of
                                                                                        Refl -> case actEntryThinCoer th' Zero sl1W l r of
                                                                                            Refl -> case actEntryThinCoer th' Zero sl2W l r of
                                                                                                Refl -> case actTyThinWk th th2 Zero sl1 l of
                                                                                                    Refl -> case actTyThinWk th th2 Zero sl1 r of
                                                                                                        Refl -> case actTyThinWk th th2 Zero sl2 l of
                                                                                                            Refl -> case actTyThinWk th th2 Zero sl2 r of
                                                                                                                Refl -> case actTyThinWk th th2 (Succ Zero) sl1 b of
                                                                                                                    Refl -> case actTyThinWk th th2 (Succ Zero) sl2 b of
                                                                                                                        Refl ->
                                                                                                                            let sub1' = CSCons (Is (ECoer l r)) sub1W (CHCoer (Is c1) dc1)
                                                                                                                                sub2' = CSCons (Is (ECoer l r)) sub2W (CHCoer (Is c2) dc2)
                                                                                                                                joins' = ACons2 (joinNomRefl @sig @(eraseE (ETy unitBody))) joinsW
                                                                                                                             in case lemmaK sig (ECoer l r : g) w0 w' th' (MkCloseItem (RANom c1) (ETy unitBody) : sl1W) (MkCloseItem (RANom c2) (ETy unitBody) : sl2W) b cc' sub1' sub2' joins' fb of
                                                                                                                                    MkTyEq _ s1' _ eqB ->
                                                                                                                                        case tyShapeInstCo (shiftTyThin (liftThin th2) (actTyThin th (Succ Zero) sl1 b)) c1 (noVarZeroLiftThin th2 (actTyThin th (Succ Zero) sl1 b) nv1) of
                                                                                                                                            Refl -> case tyShapeShiftThin (liftThin th2) (actTyThin th (Succ Zero) sl1 b) of
                                                                                                                                                Refl -> case s1' of Refl -> eqB
                                                            )
                                                        )

-- | Lemma 4' (coercion instance on 'TyEq'): instantiating a coercion binder by two typed coercions yields 'TyEq'-related types.
tyEqCoInstSame ::
    foreach (sig :: Sig) (w :: List Entry) (t1 :: Ty) (t2 :: Ty) (b :: Ty) (c1 :: Co) (c2 :: Co) ->
    CoerCtx w ->
    FKinded sig (ECoer t1 t2 : w) b KType ->
    CoHas sig w c1 t1 t2 ->
    CoHas sig w c2 t1 t2 ->
    TyEq sig w (instCo b c1) (instCo b c2)
tyEqCoInstSame sig w t1 t2 b c1 c2 cc fb dc1 dc2 =
    lemmaK
        sig
        [ECoer t1 t2]
        w
        w
        []
        [MkCloseItem (RANom c1) (ETy unitBody)]
        [MkCloseItem (RANom c2) (ETy unitBody)]
        b
        cc
        (CSCons (Is (ECoer t1 t2)) (CSId CWId) (CHCoer (Is c1) dc1))
        (CSCons (Is (ECoer t1 t2)) (CSId CWId) (CHCoer (Is c2) dc2))
        (ACons2 (joinNomRefl @sig @(eraseE (ETy unitBody))) ANil2)
        fb

-- | Lemma 5 (index moves): substituting two nominally joinable terms into a fragment-F kinded body yields 'TyEq'-related types.
tyEqIndexMove ::
    foreach (sig :: Sig) (w :: List Entry) (a :: Ty) (b :: Ty) (e1 :: Expr) (e2 :: Expr) ->
    CoerCtx w ->
    isSizeTy a :~: False ->
    FKinded sig (ERet a : w) b KType ->
    HasTypeM Irrel sig w e1 a ->
    HasTypeM Irrel sig w e2 a ->
    JoinNom sig (eraseE e1) (eraseE e2) ->
    TyEq sig w (instTm b e1) (instTm b e2)
tyEqIndexMove sig w a b e1 e2 cc ns fb de1 de2 je =
    lemmaK
        sig
        [ERet a]
        w
        w
        []
        [MkCloseItem (RANom (CoRefl unitBody)) e1]
        [MkCloseItem (RANom (CoRefl unitBody)) e2]
        b
        cc
        (CSCons (Is (ERet a)) (CSId CWId) (CHRet (Is e1) ns de1))
        (CSCons (Is (ERet a)) (CSId CWId) (CHRet (Is e2) ns de2))
        (ACons2 je ANil2)
        fb

--------------------------------------------------------------------------------
-- Part 7: Apartness refutation (all nine Apart constructors)
--------------------------------------------------------------------------------

-- | Two 'TyHead' witnesses for the same type carry identical head tags.
tyHeadUnique :: TyHead t h1 -> TyHead t h2 -> h1 :~: h2
tyHeadUnique THArr THArr = Refl
tyHeadUnique THAll THAll = Refl
tyHeadUnique THPi THPi = Refl
tyHeadUnique THCoArr THCoArr = Refl
tyHeadUnique THCoArrR THCoArrR = Refl
tyHeadUnique THCon THCon = Refl
tyHeadUnique THPro THPro = Refl
tyHeadUnique (THApp _) (THApp _) = Refl
tyHeadUnique THMatchability THMatchability = Refl
tyHeadUnique THPrim THPrim = Refl
tyHeadUnique THExists THExists = Refl
tyHeadUnique THMultiplicity THMultiplicity = Refl
tyHeadUnique THMultOne THMultOne = Refl
tyHeadUnique THMultMany THMultMany = Refl
tyHeadUnique THMultMul THMultMul = Refl
tyHeadUnique THSize THSize = Refl
tyHeadUnique THExtSize THExtSize = Refl
tyHeadUnique THSize0 THSize0 = Refl
tyHeadUnique THSizeUp THSizeUp = Refl
tyHeadUnique THSizeFin THSizeFin = Refl
tyHeadUnique THSizeInfty THSizeInfty = Refl
tyHeadUnique THSizeLtFin THSizeLtFin = Refl
tyHeadUnique THSizeLtExt THSizeLtExt = Refl
tyHeadUnique THSizeLeFin THSizeLeFin = Refl
tyHeadUnique THSizeLeExt THSizeLeExt = Refl
tyHeadUnique THSizeSub THSizeSub = Refl
tyHeadUnique THDelayedFin THDelayedFin = Refl
tyHeadUnique THDelayedExt THDelayedExt = Refl
tyHeadUnique THSizeArr THSizeArr = Refl
tyHeadUnique THSort THSort = Refl
tyHeadUnique THTypeHeadType THTypeHeadType = Refl
tyHeadUnique THTypeHeadConstraint THTypeHeadConstraint = Refl
tyHeadUnique THLevity THLevity = Refl
tyHeadUnique THLevLifted THLevLifted = Refl
tyHeadUnique THLevUnlifted THLevUnlifted = Refl
tyHeadUnique THRuntimeRep THRuntimeRep = Refl
tyHeadUnique THRepBoxed THRepBoxed = Refl
tyHeadUnique THRepScalar THRepScalar = Refl
tyHeadUnique THRepTuple THRepTuple = Refl
tyHeadUnique THRepSum THRepSum = Refl
tyHeadUnique THStatePrim THStatePrim = Refl
tyHeadUnique THUTuple THUTuple = Refl
tyHeadUnique THUSum THUSum = Refl

-- | Helper: 'TypeHeadLifted' is closed under 'actTyThin'.
actTyThinTypeHeadLifted :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) -> actTyThin th c sl TypeHeadLifted :~: TypeHeadLifted
actTyThinTypeHeadLifted th c [] = shiftThinHelper (liftThinN c th)
  where
    shiftThinHelper :: foreach (th0 :: Thin) -> shiftTyThin th0 TypeHeadLifted :~: TypeHeadLifted
    shiftThinHelper [] = Refl
    shiftThinHelper (_ : cs) = shiftThinHelper cs
actTyThinTypeHeadLifted th c (_ : rest) = case actTyThinTypeHeadLifted th (Succ c) rest of Refl -> Refl

-- | Equal 'retClass' implies equal 'retHeadTag'.
retClassHeadTag :: foreach (v1 :: RetVis) (v2 :: RetVis) -> retClass v1 :~: retClass v2 -> retHeadTag v1 :~: retHeadTag v2
retClassHeadTag Required Required Refl = Refl
retClassHeadTag Specified Specified Refl = Refl
retClassHeadTag Specified Inferred Refl = Refl
retClassHeadTag Inferred Specified Refl = Refl
retClassHeadTag Inferred Inferred Refl = Refl
retClassHeadTag Dictionary Dictionary Refl = Refl

-- | Helper: no 'IdxKindF' is a primitive index kind @KTy (KClassVal h) (TPrim p)@.
idxKindNotPrim :: IdxKindF sig (KTy (KClassVal h) (TPrim p)) -> Void
idxKindNotPrim ik = case ik of {}

-- | Predicate identifying datatype heads and applications (@TCon@ or @TApp@).
isConOrApp :: Ty -> Bool
isConOrApp (TCon _) = True
isConOrApp (TApp _ _) = True
isConOrApp (TTm _) = False
isConOrApp (TPro _ _ _ _) = False
isConOrApp (TVar _) = False
isConOrApp TMultOne = False
isConOrApp TMultMany = False
isConOrApp (TMultMul _ _) = False
isConOrApp TMatchability = False
isConOrApp TMultiplicity = False
isConOrApp (TArr _ _ _ _ _ _ _) = False
isConOrApp (TPi _ _ _ _ _) = False
isConOrApp (TCoArr _ _ _ _ _) = False
isConOrApp (TSolo _) = False
isConOrApp (TPrim _) = False
isConOrApp (TAll _ _ _ _) = False
isConOrApp (TExists _ _ _) = False
isConOrApp (TCoArrR _ _ _) = False
isConOrApp (TCApp _ _) = False
isConOrApp (TCast _ _) = False
isConOrApp (THidden _) = False
isConOrApp (TFam _ _) = False
isConOrApp TSize = False
isConOrApp TExtSize = False
isConOrApp TSize0 = False
isConOrApp (TSizeUp _) = False
isConOrApp (TSizeMax _ _) = False
isConOrApp (TSizeFin _) = False
isConOrApp TSizeInfty = False
isConOrApp (TSizeLt _ _ _) = False
isConOrApp (TSizeLe _ _ _) = False
isConOrApp (TSizeSub _ _) = False
isConOrApp (TDelayed _ _ _ _) = False
isConOrApp (TSizeArr _ _) = False
isConOrApp TSort = False
isConOrApp (TTypeHead _ _) = False
isConOrApp TLevity = False
isConOrApp (TLevVal _) = False
isConOrApp TRuntimeRep = False
isConOrApp (TRepBoxed _) = False
isConOrApp (TRepScalar _) = False
isConOrApp (TRepTuple _) = False
isConOrApp (TRepSum _) = False
isConOrApp (TStatePrim _) = False
isConOrApp (TUnboxedTuple _ _) = False
isConOrApp (TUnboxedSum _ _) = False

-- | Every spine @applyTyArgs f ts@ rooted at a 'TCon' or 'TApp' satisfies 'isConOrApp'.
applyTyArgsConOrApp :: foreach (f :: Ty) (ts :: List Ty) -> isConOrApp f :~: True -> isConOrApp (applyTyArgs f ts) :~: True
applyTyArgsConOrApp _ [] eq = eq
applyTyArgsConOrApp f (a : rest) _ = applyTyArgsConOrApp (TApp f a) rest Refl

-- | Subset of 'TyHead' constructors that have 'ShLeaf' shape.
type LeafHead :: Ty -> Nat -> Type
data LeafHead t h where
    LHPro :: forall h i. foreach (d :: Nat) (ts :: List Ty) (fs :: List Ty) -> TyHead (TPro d i ts fs) h -> LeafHead (TPro d i ts fs) h
    LHMultOne :: TyHead TMultOne h -> LeafHead TMultOne h
    LHMultMany :: TyHead TMultMany h -> LeafHead TMultMany h
    LHMultMul :: forall h. foreach (p :: Ty) (q :: Ty) -> TyHead (TMultMul p q) h -> LeafHead (TMultMul p q) h

-- | Restrict a 'TyHead' witness to the four leaf-shaped heads using @tyShape t :~: ShLeaf@.
tyHeadToLeaf :: foreach (t :: Ty) -> TyHead t h -> tyShape t :~: ShLeaf -> LeafHead t h
tyHeadToLeaf t h eq = case h of
    THPro -> case t of TPro d _ ts fs -> LHPro d ts fs THPro
    THMultOne -> LHMultOne THMultOne
    THMultMany -> LHMultMany THMultMany
    THMultMul -> case t of TMultMul p q -> LHMultMul p q THMultMul
    THArr -> case eq of {}
    THAll -> case eq of {}
    THPi -> case eq of {}
    THCoArr -> case eq of {}
    THCoArrR -> case eq of {}
    THCon -> case eq of {}
    THApp _ -> case eq of {}
    THMatchability -> case eq of {}
    THPrim -> case eq of {}
    THExists -> case eq of {}
    THMultiplicity -> case eq of {}
    THSize -> case eq of {}
    THExtSize -> case eq of {}
    THSize0 -> case eq of {}
    THSizeUp -> case eq of {}
    THSizeFin -> case eq of {}
    THSizeInfty -> case eq of {}
    THSizeLtFin -> case eq of {}
    THSizeLtExt -> case eq of {}
    THSizeLeFin -> case eq of {}
    THSizeLeExt -> case eq of {}
    THSizeSub -> case eq of {}
    THDelayedFin -> case eq of {}
    THDelayedExt -> case eq of {}
    THSizeArr -> case eq of {}
    THSort -> case eq of {}
    THTypeHeadType -> case eq of {}
    THTypeHeadConstraint -> case eq of {}
    THLevity -> case eq of {}
    THLevLifted -> case eq of {}
    THLevUnlifted -> case eq of {}
    THRuntimeRep -> case eq of {}
    THRepBoxed -> case eq of {}
    THRepScalar -> case eq of {}
    THRepTuple -> case eq of {}
    THRepSum -> case eq of {}
    THStatePrim -> case eq of {}
    THUTuple -> case eq of {}
    THUSum -> case eq of {}

-- | 'False' cannot equal 'True'.
falseNotTrue :: False :~: True -> Void
falseNotTrue eq = case eq of {}

-- | Helper: @TPro d i ts fs@ cannot have kind @KVal TMultiplicity@.
proNotMultKind :: foreach (d :: Nat) (ts :: List Ty) -> HasKind sig w (TPro d i ts fs) (KVal TMultiplicity) -> Void
proNotMultKind d ts (KPro _ _ _ _ _) = falseNotTrue (applyTyArgsConOrApp (TCon d) ts Refl)

-- | Refute 'ApartHead' when both types are leaves in 'LeafRel'.
leafRefutesApartHead ::
    LeafRel sig w t1 t2 ->
    LeafHead t1 h1 ->
    LeafHead t2 h2 ->
    Neq h1 h2 ->
    Void
leafRefutesApartHead _ (LHPro _ _ _ THPro) (LHPro _ _ _ THPro) neq = neqIrrefl neq
leafRefutesApartHead _ (LHMultOne THMultOne) (LHMultOne THMultOne) neq = neqIrrefl neq
leafRefutesApartHead _ (LHMultMany THMultMany) (LHMultMany THMultMany) neq = neqIrrefl neq
leafRefutesApartHead _ (LHMultMul _ _ THMultMul) (LHMultMul _ _ THMultMul) neq = neqIrrefl neq
leafRefutesApartHead (LeafJoin _ j) (LHPro _ _ fs THPro) (LHMultOne THMultOne) _ =
    nodeNotConNom [] (eraseTys fs) (joinNomSym j)
leafRefutesApartHead (LeafJoin _ j) (LHPro _ _ fs THPro) (LHMultMany THMultMany) _ =
    nodeNotConNom [] (eraseTys fs) (joinNomSym j)
leafRefutesApartHead (LeafJoin _ j) (LHPro _ _ fs THPro) (LHMultMul p q THMultMul) _ =
    nodeNotConNom [UNom (eraseTy p), UNom (eraseTy q)] (eraseTys fs) (joinNomSym j)
leafRefutesApartHead (LeafJoin _ j) (LHMultOne THMultOne) (LHPro _ _ fs THPro) _ =
    nodeNotConNom [] (eraseTys fs) j
leafRefutesApartHead (LeafJoin _ j) (LHMultMany THMultMany) (LHPro _ _ fs THPro) _ =
    nodeNotConNom [] (eraseTys fs) j
leafRefutesApartHead (LeafJoin _ j) (LHMultMul p q THMultMul) (LHPro _ _ fs THPro) _ =
    nodeNotConNom [UNom (eraseTy p), UNom (eraseTy q)] (eraseTys fs) j
leafRefutesApartHead (LeafIdx _ _ h1 KMultOne _ _) (LHPro d ts _ THPro) (LHMultOne THMultOne) _ = proNotMultKind d ts h1
leafRefutesApartHead (LeafIdx _ _ h1 KMultMany _ _) (LHPro d ts _ THPro) (LHMultMany THMultMany) _ = proNotMultKind d ts h1
leafRefutesApartHead (LeafIdx _ _ h1 (KMultMul _ _) _ _) (LHPro d ts _ THPro) (LHMultMul _ _ THMultMul) _ = proNotMultKind d ts h1
leafRefutesApartHead (LeafIdx _ _ KMultOne h2 _ _) (LHMultOne THMultOne) (LHPro d ts _ THPro) _ = proNotMultKind d ts h2
leafRefutesApartHead (LeafIdx _ _ KMultMany h2 _ _) (LHMultMany THMultMany) (LHPro d ts _ THPro) _ = proNotMultKind d ts h2
leafRefutesApartHead (LeafIdx _ _ (KMultMul _ _) h2 _ _) (LHMultMul _ _ THMultMul) (LHPro d ts _ THPro) _ = proNotMultKind d ts h2
leafRefutesApartHead lr (LHMultOne THMultOne) (LHMultMany THMultMany) _ =
    case nodeJoinNom [] [] (leafMultJoin lr KMultOne) of {}
leafRefutesApartHead lr (LHMultMany THMultMany) (LHMultOne THMultOne) _ =
    case nodeJoinNom [] [] (leafMultJoin lr KMultMany) of {}
leafRefutesApartHead lr (LHMultOne THMultOne) (LHMultMul p q THMultMul) _ =
    case nodeJoinNom [] [UNom (eraseTy p), UNom (eraseTy q)] (leafMultJoin lr KMultOne) of {}
leafRefutesApartHead lr (LHMultMul p q THMultMul) (LHMultOne THMultOne) _ =
    case nodeJoinNom [] [UNom (eraseTy p), UNom (eraseTy q)] (leafMultJoin (leafSym lr) KMultOne) of {}
leafRefutesApartHead lr (LHMultMany THMultMany) (LHMultMul p q THMultMul) _ =
    case nodeJoinNom [] [UNom (eraseTy p), UNom (eraseTy q)] (leafMultJoin lr KMultMany) of {}
leafRefutesApartHead lr (LHMultMul p q THMultMul) (LHMultMany THMultMany) _ =
    case nodeJoinNom [] [UNom (eraseTy p), UNom (eraseTy q)] (leafMultJoin (leafSym lr) KMultMany) of {}

-- | Extract 'JoinNom' from 'LeafRel' between two multiplicity leaves.
leafMultJoin :: LeafRel sig w t1 t2 -> HasKind sig w t1 (KVal TMultiplicity) -> JoinNom sig (eraseTy t1) (eraseTy t2)
leafMultJoin (LeafJoin _ j) _ = j
leafMultJoin (LeafIdx _ _ h1 _ _ (IEMult j)) hk = case kindUnique hk h1 of Refl -> j
leafMultJoin (LeafIdx _ _ h1 _ _ (IEData _ _)) hk = case kindUnique hk h1 of {}
leafMultJoin (LeafIdx _ _ h1 _ _ (IEFun _ _ _)) hk = case kindUnique hk h1 of {}
leafMultJoin (LeafIdx _ _ h1 _ _ (IEMatch _)) hk = case kindUnique hk h1 of {}

-- | Refute 'ApartHead' from a 'TyEq' proof by linear dispatch on 'TyShape'.
tyEqRefutesApartHead ::
    foreach (t1 :: Ty) (t2 :: Ty) ->
    TyEq sig w t1 t2 ->
    TyHead t1 h1 ->
    TyHead t2 h2 ->
    Neq h1 h2 ->
    Void
tyEqRefutesApartHead t1 t2 (MkTyEq ShLeaf s1 s2 (TEqLeaf _ _ lr)) h1 h2 neq =
    leafRefutesApartHead lr (tyHeadToLeaf t1 h1 s1) (tyHeadToLeaf t2 h2 s2) neq
tyEqRefutesApartHead _ _ (MkTyEq ShMatchTy _ _ TEqExact) h1 h2 neq =
    case tyHeadUnique h1 h2 of Refl -> neqIrrefl neq
tyEqRefutesApartHead _ _ (MkTyEq ShMultTy _ _ TEqExact) h1 h2 neq =
    case tyHeadUnique h1 h2 of Refl -> neqIrrefl neq
tyEqRefutesApartHead _ _ (MkTyEq (ShCon _) _ _ TEqExact) h1 h2 neq =
    case tyHeadUnique h1 h2 of Refl -> neqIrrefl neq
tyEqRefutesApartHead _ _ (MkTyEq (ShApp _ _) _ _ (TEqApp _ _)) (THApp _) (THApp _) neq =
    neqIrrefl neq
tyEqRefutesApartHead _ _ (MkTyEq (ShArr _ _ _ _ _) _ _ (TEqArr _ _ _ _)) THArr THArr neq =
    neqIrrefl neq
tyEqRefutesApartHead t1 t2 (MkTyEq (ShPi ModeL _ _ _ _) _ _ eq) h1 h2 neq =
    case eq of
        TEqPiLRefl _ -> case tyHeadUnique h1 h2 of Refl -> neqIrrefl neq
        TEqPiL _ eqv1 eqv2 _ _ _ -> case t1 of
            TPi ModeL v1 _ _ _ -> case t2 of
                TPi ModeL v2 _ _ _ -> case h1 of
                    THPi -> case h2 of
                        THPi -> case eqv1 of
                            Refl -> case retClassHeadTag v1 v2 (symEq eqv2) of Refl -> neqIrrefl neq
tyEqRefutesApartHead t1 t2 (MkTyEq (ShPi ModeP _ _ _ _) _ _ eq) h1 h2 neq =
    case eq of
        TEqPiPRefl _ -> case tyHeadUnique h1 h2 of Refl -> neqIrrefl neq
        TEqPiP _ eqv1 eqv2 _ _ _ -> case t1 of
            TPi ModeP v1 _ _ _ -> case t2 of
                TPi ModeP v2 _ _ _ -> case h1 of
                    THPi -> case h2 of
                        THPi -> case eqv1 of
                            Refl -> case retClassHeadTag v1 v2 (symEq eqv2) of Refl -> neqIrrefl neq
tyEqRefutesApartHead _ _ (MkTyEq (ShCoArr _ _ _) _ _ eq) h1 h2 neq =
    case eq of
        TEqCoArrRefl -> case tyHeadUnique h1 h2 of Refl -> neqIrrefl neq
        TEqCoArr _ _ _ _ _ -> case h1 of
            THCoArr -> case h2 of
                THCoArr -> neqIrrefl neq
tyEqRefutesApartHead _ _ (MkTyEq ShOther _ _ (TEqOther _)) h1 h2 neq =
    case tyHeadUnique h1 h2 of Refl -> neqIrrefl neq

-- | Semantic type equality refutes every 'Apart' judgment (supports 'EAbsurd' and consistency).
tyEqRefutesApart ::
    foreach (sig :: Sig) (w :: List Entry) (t1 :: Ty) (t2 :: Ty) ->
    TyEq sig w t1 t2 ->
    Apart t1 t2 ->
    Void
tyEqRefutesApart _ _ t1 t2 eq ap = case ap of
    ApartLit _ ord -> case t1 of
        TTm (ELit a) -> case eq of
            MkTyEq _ Refl Refl (TEqLeaf Refl Refl lr) -> case lr of
                LeafJoin _ j -> case litJoinNom j of
                    Refl -> case ord of
                        Left eqTrue -> case litLTIrrefl a of Refl -> case eqTrue of {}
                        Right eqTrue -> case litLTIrrefl a of Refl -> case eqTrue of {}
                LeafIdx _ ik (KTm TyLit _ Refl) _ _ _ -> idxKindNotPrim ik
    ApartMatch neq -> case eq of
        MkTyEq _ Refl Refl (TEqLeaf Refl Refl lr) -> case lr of
            LeafJoin _ j -> joinNomRefutesDiffMatch j neq
            LeafIdx _ _ h1 _ _ ie -> case kindUnique h1 (KTm TyMatch (RuntimeType (KRepBoxed KLevVal) KMatchability) Refl) of
                Refl -> case ie of IEMatch j -> joinNomRefutesDiffMatch j neq
    ApartScalarRep neq -> case eq of
        MkTyEq _ Refl Refl (TEqOther Refl) -> neqIrrefl neq
    ApartArrMatch neq -> case eq of
        MkTyEq _ Refl Refl (TEqArr (TEqLeaf Refl Refl lr) _ _ _) -> case lr of
            LeafJoin _ j -> joinNomRefutesDiffMatch j neq
            LeafIdx _ _ h1 _ _ ie -> case kindUnique h1 (KTm TyMatch (RuntimeType (KRepBoxed KLevVal) KMatchability) Refl) of
                Refl -> case ie of IEMatch j -> joinNomRefutesDiffMatch j neq
    ApartArrMode neq -> case eq of
        MkTyEq _ Refl Refl (TEqArr _ _ _ _) -> neqIrrefl neq
    ApartAllMode neq -> case eq of
        MkTyEq _ Refl Refl (TEqOther Refl) -> neqIrrefl neq
    ApartPiMode neq -> case t1 of
        TPi ModeL _ _ _ _ -> case t2 of
            TPi ModeL _ _ _ _ -> neqIrrefl neq
            TPi ModeP _ _ _ _ -> case eq of MkTyEq _ Refl s2 _ -> case s2 of {}
        TPi ModeP _ _ _ _ -> case t2 of
            TPi ModeP _ _ _ _ -> neqIrrefl neq
            TPi ModeL _ _ _ _ -> case eq of MkTyEq _ Refl s2 _ -> case s2 of {}
    ApartPro neq -> case t1 of
        TPro d1 i1 ts1 fs1 -> case t2 of
            TPro _ _ _ fs2 -> case eq of
                MkTyEq _ Refl Refl (TEqLeaf Refl Refl lr) -> case lr of
                    LeafJoin _ j -> joinNomRefutesDiffCon (eraseTys fs1) (eraseTys fs2) j neq
                    LeafIdx _ _ (KPro _ _ _ _ _) _ _ ie -> case ie of
                        IEData _ obs -> allObsRefutesDiffCon (Succ d1) i1 (eraseTys fs1) (eraseTys fs2) obs neq
                        IEFun _ _ _ -> falseNotTrue (applyTyArgsConOrApp (TCon d1) ts1 Refl)
                        IEMatch _ -> falseNotTrue (applyTyArgsConOrApp (TCon d1) ts1 Refl)
                        IEMult _ -> falseNotTrue (applyTyArgsConOrApp (TCon d1) ts1 Refl)
    ApartCon neq -> case eq of
        MkTyEq _ Refl Refl TEqExact -> neqIrrefl neq
    ApartHead h1 h2 neq -> tyEqRefutesApartHead t1 t2 eq h1 h2 neq

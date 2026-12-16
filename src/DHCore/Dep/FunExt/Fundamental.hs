{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ImportQualifiedPost #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns -Wunused-imports -Werror #-}

{- | Consistency-free Fundamental Lemma (@T-sem@) and Corollaries 1 through 3
for fragment F of function extensionality, together with the standalone
Stage B @CFunExt@ semantic step 'funExtSemStep'.

See Note [Fundamental lemma T-sem and standalone Stage B step].
-}
module DHCore.Dep.FunExt.Fundamental (
    -- * R-Dep masking and closing-pair alignment
    appendModeCtx (..),
    appendBools (..),
    JoinAtMask (..),
    CPModeOk (..),
    cpModeToJoinMask,
    cpModeWk,
    cpModeDiagLeft,
    cpModeDiagRight,
    cpModeSym,
    lemmaKMasked,

    -- * Erased and syntax action helpers
    uBulletClosed,
    apartActTyThin,
    actTyThinLower,
    actTyThinInstTm,
    actTyThinInstCo,
    actTyThinReflect,
    actTyThinConApp,
    actTyThinShiftN,

    -- * Fundamental lemma T-sem and standalone Stage B step
    FundTermRes (..),
    fundTerm,
    fundCo,
    fundRCo,
    funExtSemStep,

    -- * Corollaries 1 through 3
    funExtEmptyConsistent,
    funExtBoolErasedCanonical,
    funExtNatErasedCanonical,
    funExtClosedCoSound,
    funExtClosedRCoSound,
    funExtRefutesClosedApart,
    funExtRefutesClosedApartR,
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.AlmostDevoid (
    DevoidCo (..),
    DevoidCos (..),
    DevoidRArg (..),
    DevoidRArgs (..),
    DevoidRCo (..),
    devoidUnion,
    lookupMask (..),
 )
import DHCore.Dep.AppendixC.Scoping (ScopedU (..), ScopedUs (..))
import DHCore.Dep.Context (Insert (..), Is (..), Is2 (..), coEnds, isConSpineVal, rcoEnds, typeOfD)
import DHCore.Dep.Erase (
    eraseE (..),
    eraseEs (..),
    eraseReflect,
    eraseShiftTy,
    eraseTy (..),
    eraseUnreflect,
    retClass (..),
    shiftUN (..),
 )
import DHCore.Dep.EraseCoerFree (NoVarU (..))
import DHCore.Dep.FunExt.ClosedErase (
    CloseItem (..),
    ClosedU,
    CoerCtx (..),
    closeItemRepl (..),
    coerCtxClosedTy,
    eraseCloseSub (..),
    parNomStarAppLeft,
    parNomStarAppRight,
 )
import DHCore.Dep.FunExt.FixUnfold (eraseUnfoldNatFixN, eraseUnfoldNatFixR)
import DHCore.Dep.FunExt.Fundamental.Closure (
    CPModeOk (..),
    CastTrickRes (..),
    FundTermRes (..),
    JoinAtMask (..),
    SameLenClose (..),
    actCoThinCoInstArg,
    actEThinApplyArgs,
    actEntryThinTerm,
    actTyThinArrLifted,
    actTyThinConApp,
    actTyThinConsShiftLocal,
    actTyThinEq3,
    actTyThinFCCoArrBody,
    actTyThinInstCo,
    actTyThinInstCoAt,
    actTyThinInstTm,
    actTyThinLookupNat,
    actTyThinLower,
    actTyThinMatchFlag,
    actTyThinMatchTy,
    actTyThinMultMany,
    actTyThinMultTy,
    actTyThinProNil,
    actTyThinProOne,
    actTyThinReflect,
    actTyThinShift2,
    actTyThinShiftCommLocal,
    actTyThinShiftN,
    actUThinApp,
    actUThinCase,
    actUThinCaseR,
    actUThinClosed,
    actUThinCon,
    actUThinFix,
    actUThinLam,
    actUThinSubstZero,
    apartActTyThin,
    appendBools (..),
    appendModeCtx (..),
    castTrick2,
    closeSubKindIdx,
    closeSubKindType,
    closeSubKindTypeAt1,
    closeSubKindTypeLoc,
    coerNoVarKindTop,
    coerNoVarTyTop,
    cpModeDiagLeft,
    cpModeDiagRight,
    cpModeLeftJoinMask,
    cpModeRelCtx,
    cpModeSym,
    cpModeToJoinMask,
    cpModeWk,
    eraseApplyArgs,
    fCallArgsTs,
    fHasKindIdxIsLeaf,
    groundDeclIdxIs,
    groundDeclKindLocal,
    idxKindFActThinTy,
    idxKindFHasKindLocal,
    instCoTransCancel,
    isSizeTyActThin,
    joinAtMaskDiagShift,
    kindAgreeSame,
    lamsLenTelLift,
    lemmaKMasked,
    liftThinNConsTop,
    lookupActTys,
    natValueClosed,
    noVarActUThinAbove,
    noVarShiftAboveLocal,
    parNomStarBeta,
    parNomStarCaseNullary,
    parNomStarCaseRNullary,
    parNomStarCaseRUnary,
    parNomStarCaseUnary,
    parNomStarCon1,
    parNomStarUnroll,
    semRelExpandBoth,
    semRelNotSize,
    shiftEntryThinCoer,
    shiftTyReflectNatValue,
    shiftTyThinFCCoArrBody,
    shiftTyThinReflectNatValue,
    shiftTyThinShiftAt1,
    shiftUThinClosed,
    substShiftCoZero,
    substUNoVarAny,
    symEqLocal,
    tConSpineEq,
    tbkToModeLRestriction,
    tyEqNotSize,
    uBulletClosed,
 )
import DHCore.Dep.FunExt.Fundamental.NatRecursor (
    actTyThinConsInstCo,
    actTyThinConsInstTm,
    actUThinWkErase,
    addNatSuccR,
    addNatZeroR,
    fixNatLoop,
    fixNatRLoop,
    lbkStatus,
    mkCPModeFromLBK,
    mkCPModeFromTBK,
    rdepModeOfGround,
    semRelStrengthenWk,
    tbkStatus,
    telCtxAppend,
 )
import DHCore.Dep.FunExt.GroundArrow (
    GroundDatatype (..),
    GroundDecl (..),
    GroundSettlement (..),
    GroundValue (..),
 )
import DHCore.Dep.FunExt.IdxEq (
    AllObservationsList (..),
    IdxEq (..),
    IdxKindF (..),
    allObsConCong,
    groundDeclUnique,
 )
import DHCore.Dep.FunExt.Nat (natValue (..))
import DHCore.Dep.FunExt.Overlay (
    FCallArgs (..),
    FCoFunExtPremise (..),
    FCoHas (..),
    FHasKind (..),
    FHasType (..),
    FNatRSuccAlt (..),
    FNatSuccAlt (..),
    FProCoArgs (..),
    FRCoHas (..),
    FRoleArgsEq (..),
    ModeCtx,
    VarStatus (..),
    coerModeCtx (..),
    eqAltTy (..),
    eqLeft (..),
    eqRight (..),
    fCoHasToCoHas,
    fHasKindToHasKind,
    fHasTypeToHasType,
    fRCoHasToRCoHas,
    fieldBinderStatus (..),
    mkRetFunNatRSucc,
    modeOfGround (..),
 )
import DHCore.Dep.FunExt.SemRel (
    ClosingHit (..),
    ClosingPair (..),
    Ent (..),
    EntWitness (..),
    EntryRel (..),
    EqOrientation (..),
    NominalEqDecl (..),
    ReachesLam (..),
    SemRel (..),
    SemRelArr (..),
    SemRelAt,
    SemRelCoArr (..),
    SemRelEq (..),
    SemRelGround (..),
    SemRelPi (..),
    UBulletU,
    WorldWk (..),
    closingPairDiagLeft,
    closingPairLeft,
    closingPairLookup,
    closingPairRight,
    closingPairWk,
    closingPairWorld,
    groundEnt,
    groundValueInWorld,
    idxEqToSemRelData,
    semRelEmptyVoid,
    semRelIndexInv,
    semRelStrengthenTop,
    semRelToIdxEqData,
    semRelToIdxEqFun,
    worldWkComp,
    worldWkTarget,
    worldWkTargetCtx,
    worldWkThin,
    worldWkToCoerWk,
    worldWkTop,
 )
import DHCore.Dep.FunExt.TyEq (
    ClosedKind (..),
    ClosedTy (..),
    FunExtWorld (..),
    LeafRel (..),
    TyEq (..),
    TyEqArr (..),
    TyEqAt,
    TyEqCoArr (..),
    TyEqLeaf (..),
    TyEqList (..),
    TyEqPiL (..),
    TyEqPiP (..),
    TyShape (..),
    closedKindActThin,
    groundValueInCoer,
    idxKindFToClosed,
    leafToIdxEq,
    noVarZeroLiftThin,
    tyEqConApp,
    tyEqConAppProj,
    tyEqFromJoinKinded,
    tyEqRefl,
    tyEqRefutesApart,
    tyEqStrengthenTop,
    tyEqStrengthenWk,
    tyEqSym,
    tyEqTrans,
    tyEqWk,
    tyShape (..),
    tyShapeActTyThin,
    tyShapeActTyThinLoc,
    tyShapeInstCo,
    tyShapeInstTmGround,
    tyShapeInstTmTyped,
    tyShapeReflectTyped,
    tyShapeShift,
    tyShapeShiftThin,
    worldCoerCtx,
 )
import DHCore.Dep.FunExt.World (
    CloseHit (..),
    CloseSub (..),
    CoerWk (..),
    Thin,
    actCoThin (..),
    actEThin (..),
    actEntryThinCoer,
    actEntryThinRet,
    actEsThin (..),
    actRCoThin (..),
    actTyThin (..),
    actTyThinArr,
    actTyThinCoArr,
    actTyThinCon,
    actTyThinPi,
    actTyThinWk,
    actTysThin (..),
    actUThin (..),
    appendCtx (..),
    appendThin (..),
    closeSubCo,
    closeSubKind,
    closeSubRCo,
    closeSubTy,
    closeSubWk,
    coerCtxRel,
    coerWkCo,
    coerWkComp,
    coerWkKind,
    coerWkLift,
    coerWkTop,
    eraseActEThin,
    eraseActTyThin,
    isSizeTy (..),
    joinNomShiftThin,
    liftThin (..),
    liftThinN (..),
    liftThinNSucc,
    liftThinNZero,
    shiftCloseSubThin (..),
    shiftCoThin (..),
    shiftEThin (..),
    shiftRCoThin (..),
    shiftTyThin (..),
    shiftTyThinAppend,
    shiftTyThinInstCo,
    thinOfWk,
    toIrrelCloseSub,
 )
import DHCore.Dep.Lemmas (shiftShiftE, shiftShiftTy, shiftSubstE, substShiftE, substShiftTy)
import DHCore.Dep.LocalContext (WfEntry (..))
import DHCore.Dep.Logical.FixNatSyntax (
    arrsTy (..),
    lamsE (..),
    lamsLen (..),
    natCaseN (..),
    natCaseR (..),
    natFixN (..),
    natFixR (..),
    shiftIhTy (..),
    shiftLamBs (..),
    telCtx (..),
    telLift (..),
 )
import DHCore.Dep.Meta (reflectKind)
import DHCore.Dep.Par (JoinNom, joinNomRefl, joinNomStar, joinNomSubst2, stepParNom)
import DHCore.Dep.Prim.RuntimeRep (LevityVal (..), SortTyCon (..))
import DHCore.Dep.Rel (toIrrel)
import DHCore.Dep.Sig (Lookup (..), Sig)
import DHCore.Dep.StrictFields (FieldStep (..), LazySlot (..))
import DHCore.Dep.Subst (HitM (..), SubstAtM (..), kindSubst)
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    KTyClass (..),
    KType,
    KVal,
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (..),
    RetVis (..),
    SlotTag (..),
    TermMode (..),
    Ty (..),
    addNat (..),
    allTagTmLen (..),
    applyArgs (..),
    applyTyArgs (..),
    coerRepl (..),
    instCo (..),
    instTm (..),
    lowerTy (..),
    reflect (..),
    shiftCo (..),
    shiftE (..),
    shiftEN (..),
    shiftKind (..),
    shiftRCo (..),
    shiftRepl (..),
    shiftReplN (..),
    shiftTy (..),
    shiftTyN (..),
    substCo (..),
    substE (..),
    substTy (..),
    tConApp (..),
    tConSpine (..),
    termRepl (..),
    typeRepl (..),
    unitBody (..),
    unreflect (..),
    unreflects (..),
 )
import DHCore.Dep.Typing (
    Apart,
    CoHas (..),
    Entry (..),
    FunView (..),
    HasKind (..),
    HasTypeM (..),
    LookupEntry (..),
    RCoHas (..),
    Step (..),
    TypeRetKind (..),
    WfResultKind (..),
    lenCtx (..),
    liftedResult,
    relCtx (..),
    shiftEntry (..),
    substKindTRK,
    wfKTyLifted,
 )
import DHCore.Dep.Untyped (U (..), applyU (..), shiftU (..), substU (..))
import DHCore.Dep.Weaken (kindWk)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void, absurd)
import GHC.List (List)

{- Note [Fundamental lemma T-sem and standalone Stage B step]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module proves the consistency-free Fundamental Lemma @T-sem@ for the
fragment-F overlay ("DHCore.Dep.FunExt.Overlay"), following the split of
logical terms and coercion/kinding derivations:

  1. Standalone R-Dep Lemma K ('lemmaKMasked') in
     "DHCore.Dep.FunExt.Fundamental.Closure": every 'FHasKind' derivation
     maps any mode-aligned closing pair to 'TyEq'-related closed types
     without calling term or coercion semantics. Entries whose types are in
     @U_F@ (or coercion entries) have joinable erasures; non-ground entries
     are absent from @eraseTy@ by R-Dep ('MaskFree'), so their substitution
     slots are dead ('substUNoVarAny').
  2. Mutually inductive @T-sem@ ('fundTerm', 'fundCo', 'fundRCo'):
       * 'fundTerm' yields both @TyEq@ on the closed types and @SemRel@ on
         the closed erased terms;
       * 'fundCo' and 'fundRCo' yield single-sided @TyEq@ on the closed
         endpoints;
       * Peano recursors ('FTyFixNat', 'FTyFixNatR') recurse structurally on
         the numeral @n :: Nat@ in
         "DHCore.Dep.FunExt.Fundamental.NatRecursor", using
         "DHCore.Dep.FunExt.FixUnfold" for open unrolling.
  3. The standalone Stage B step ('funExtSemStep') proves @TyEq@ on
     @D1 ->L D2@ from 'FCoFunExtPremise'.
  4. Corollaries 1 through 3: empty consistency, canonical Boolean erasures,
     closed coercion soundness, and full @Apart@ refutation in every world.
-}

--------------------------------------------------------------------------------
-- Part 4c: Mutually inductive Fundamental Lemma T-sem (fundTerm, fundCo, fundRCo)
--------------------------------------------------------------------------------

-- | Recover the base semantic world @w0@ from a 'ClosingPair'.
closingPairBaseWorld :: ClosingPair sig g w0 w th sl1 sl2 -> FunExtWorld sig w0
closingPairBaseWorld (CPId fw0 _) = fw0
closingPairBaseWorld (CPCons _ rest _) = closingPairBaseWorld rest

-- | Weaken a 'CoerCtx' across a coercion-only weakening.
coerWkCtx :: CoerWk th w w' -> CoerCtx w -> CoerCtx w'
coerWkCtx CWId cc = cc
coerWkCtx (CWStep _ _ _ _ ins rest) cc = coerWkCtx rest (insertCoerCtxLocal ins cc)
  where
    insertCoerCtxLocal :: Insert c (ECoer a b) g1 g2 -> CoerCtx g1 -> CoerCtx g2
    insertCoerCtxLocal InsZ cc0 = CoerCtxCons cc0
    insertCoerCtxLocal (InsS ins0) (CoerCtxCons cc0) = CoerCtxCons (insertCoerCtxLocal ins0 cc0)

-- | Helper: @actTyThin@ distributes over @TTm e@.
actTyThinTmLocal :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (e :: Expr) -> actTyThin th c sl (TTm e) :~: TTm (actEThin th c sl e)
actTyThinTmLocal th c [] e = go (liftThinN c th) e
  where
    go :: foreach (th0 :: Thin) (e0 :: Expr) -> shiftTyThin th0 (TTm e0) :~: TTm (shiftEThin th0 e0)
    go [] _ = Refl
    go (k : ks) e0 = go ks (shiftE k e0)
actTyThinTmLocal th c (_ : rest) e = case actTyThinTmLocal th (Succ c) rest e of Refl -> Refl

-- | A constructor that steps in a primitive slot cannot promote all its fields.
fieldNotPromotedLocal ::
    foreach (ord :: List SlotTag) (es :: List Expr) ->
    FieldStep ELit red ord es fs -> allTagTmLen ord es :~: False
fieldNotPromotedLocal [] _ s = case s of {}
fieldNotPromotedLocal (TagTm : ord) es s = case s of
    FieldPastLazy LazyTm q -> case es of _ : rest -> fieldNotPromotedLocal ord rest q
    FieldPastErased t _ -> case t of {}
fieldNotPromotedLocal (TagPrim : _) _ _ = Refl
fieldNotPromotedLocal (TagTy : _) _ _ = Refl
fieldNotPromotedLocal (TagTyK : _) _ _ = Refl
fieldNotPromotedLocal (TagTyArr : _) _ _ = Refl
fieldNotPromotedLocal (TagCo : _) _ _ = Refl

-- | A stepping expression always reflects to its embedded term form 'TTm'.
stepReflectLocal :: forall sig g e'. foreach (e :: Expr) -> Step sig g e e' -> reflect e :~: TTm e
stepReflectLocal (EMatch _) st = case st of {}
stepReflectLocal EMultOne st = case st of {}
stepReflectLocal EMultMany st = case st of {}
stepReflectLocal (EMultMul _ _) st = case st of {}
stepReflectLocal ESize0 st = case st of {}
stepReflectLocal (ESizeUp _) st = case st of {}
stepReflectLocal (ESizeMax _ _) st = case st of {}
stepReflectLocal (ESizeFin _) st = case st of {}
stepReflectLocal ESizeInfty st = case st of {}
stepReflectLocal (ELit _) st = case st of {}
stepReflectLocal (EVar _) st = case st of {}
stepReflectLocal (ECon _ _ _ ord xs kos es) (SConField st) = case xs of
    _ : _ -> Refl
    [] -> case kos of
        _ : _ -> Refl
        [] -> case fieldNotPromotedLocal ord es st of Refl -> Refl
stepReflectLocal (EAbsurd _ _) st = case st of {}
stepReflectLocal (ETy _) st = case st of {}
stepReflectLocal (ELam _ _ _ _) _ = Refl
stepReflectLocal (ELamR _ _ _ _ _) _ = Refl
stepReflectLocal (EApp _ _) _ = Refl
stepReflectLocal (ETLam _ _ _) _ = Refl
stepReflectLocal (ETApp _ _) _ = Refl
stepReflectLocal (ECoLam _ _ _) _ = Refl
stepReflectLocal (ECoLamR _ _ _) _ = Refl
stepReflectLocal (ECoApp _ _) _ = Refl
stepReflectLocal (ECoAppR _ _) _ = Refl
stepReflectLocal (ECast _ _) _ = Refl
stepReflectLocal (ECastR _ _) _ = Refl
stepReflectLocal (ESubMult _ _) _ = Refl
stepReflectLocal (EPack _ _ _) _ = Refl
stepReflectLocal (EUnpack _ _ _ _ _) _ = Refl
stepReflectLocal (EPrivateField _ _ _) _ = Refl
stepReflectLocal (EObservedCase _ _ _ _ _) _ = Refl
stepReflectLocal (EObservedField _ _ _) _ = Refl
stepReflectLocal (EUnpackNested _ _ _ _) _ = Refl
stepReflectLocal (EUnpackCase _ _ _ _) _ = Refl
stepReflectLocal (EUnpackPack _ _ _ _ _) _ = Refl
stepReflectLocal (ECaseMatch _ _ _ _) _ = Refl
stepReflectLocal (ESolo _) st = case st of {}
stepReflectLocal (ECaseSolo _ _) _ = Refl
stepReflectLocal (EIntAdd _ _ _) _ = Refl
stepReflectLocal (EPrimOp1 _ _ _) _ = Refl
stepReflectLocal (EPrimOp2 _ _ _ _) _ = Refl
stepReflectLocal (EUTuple _ _ _) _ = Refl
stepReflectLocal (ECaseUTuple _ _ _) _ = Refl
stepReflectLocal (EUSum _ _ _ _) _ = Refl
stepReflectLocal (ECaseUSum _ _ _) _ = Refl
stepReflectLocal (ECaseLit _ _ _ _ _) _ = Refl
stepReflectLocal (ECase _ _ _ _) _ = Refl
stepReflectLocal (ECaseR _ _ _ _ _ _) _ = Refl
stepReflectLocal (ELet _ _ _ _) _ = Refl
stepReflectLocal (EFix _ _) _ = Refl
stepReflectLocal (ESizeOrdLam _ _) _ = Refl
stepReflectLocal (ESizeSubLam _ _ _) _ = Refl
stepReflectLocal (ESizeOrdApp _ _) _ = Refl
stepReflectLocal (ESizeSubApp _ _) _ = Refl
stepReflectLocal (EDelay _ _ _ _) _ = Refl
stepReflectLocal (EForce _ _ _) _ = Refl
stepReflectLocal (ECoerceSize _ _) _ = Refl
stepReflectLocal (ECloseCo _ _) _ = Refl

-- | Extract the target context of a 'CoerWk'.
coerWkTargetIs :: foreach (w :: List Entry) -> CoerWk th w w' -> Is w'
coerWkTargetIs w CWId = Is w
coerWkTargetIs _ (CWStep _ _ _ wm _ rest) = coerWkTargetIs wm rest

-- | Appending a single thinning step reduces the trailing shift to 'shiftTy'.
shiftTyThinAppendOne ::
    foreach (th1 :: Thin) (c :: Nat) (t :: Ty) ->
    shiftTyThin (appendThin th1 [c]) t :~: shiftTy c (shiftTyThin th1 t)
shiftTyThinAppendOne th1 c t = case shiftTyThinAppend th1 [c] t of Refl -> Refl

-- | Single-step shift at zero commutes with 'instCo'.
shiftTyInstCoZero ::
    foreach (b :: Ty) (c :: Co) ->
    shiftTy Zero (instCo b c) :~: instCo (shiftTy (Succ Zero) b) (shiftCo Zero c)
shiftTyInstCoZero b c = shiftTyThinInstCo [Zero] b c

-- | Weakening 'actTyThin' at zero by @[Zero]@ equals 'shiftTy Zero'.
actTyThinWkZero ::
    foreach (th :: Thin) (sl :: List CloseItem) (t :: Ty) ->
    actTyThin (appendThin th [Zero]) Zero (shiftCloseSubThin [Zero] sl) t :~: shiftTy Zero (actTyThin th Zero sl t)
actTyThinWkZero th sl t = case actTyThinWk th [Zero] Zero sl t of Refl -> Refl

-- | Weakening 'actTyThin' at @Succ Zero@ by @[Zero]@ equals @shiftTy (Succ Zero)@.
actTyThinWkSuccZero ::
    foreach (th :: Thin) (sl :: List CloseItem) (t :: Ty) ->
    actTyThin (appendThin th [Zero]) (Succ Zero) (shiftCloseSubThin [Zero] sl) t :~: shiftTy (Succ Zero) (actTyThin th (Succ Zero) sl t)
actTyThinWkSuccZero th sl t = case actTyThinWk th [Zero] (Succ Zero) sl t of Refl -> Refl

-- | Every fragment-F index kind's underlying type satisfies @reflect (unreflect k0) == k0@.
idxKindReflectUnreflect :: IdxKindF sig (KVal k0) -> reflect (unreflect k0) :~: k0
idxKindReflectUnreflect (IKFData _) = Refl
idxKindReflectUnreflect (IKFFun _ _) = Refl
idxKindReflectUnreflect IKFMatch = Refl
idxKindReflectUnreflect IKFMult = Refl

-- | Narrow 'SemRelAt' at an equality shape to its concrete 'SemRelEq' constructor type.
asSemRelEq ::
    SemRelAt sig (ShApp (ShApp (ShApp (ShCon d) shK) ShLeaf) ShLeaf) w t u1 u2 ->
    SemRelEq sig d w t u1 u2
asSemRelEq x = x

-- | Narrow 'TyEqAt' at a logical dependent-Pi shape so retained constructors check directly.
asTyEqPiL ::
    (sh :~: ShPi ModeL vc shMp shA shB) ->
    TyEqAt sig sh w t1 t2 ->
    TyEqPiL sig vc (TyEqAt sig shMp) (TyEqAt sig shB) w t1 t2
asTyEqPiL Refl x = x

-- | Narrow 'TyEqAt' at a programmatic dependent-Pi shape so retained constructors check directly.
asTyEqPiP ::
    (sh :~: ShPi ModeP vc shMp shA shB) ->
    TyEqAt sig sh w t1 t2 ->
    TyEqPiP sig vc (TyEqAt sig shMp) (TyEqAt sig shB) w t1 t2
asTyEqPiP Refl x = x

-- | Every well-kinded datatype-indexed type has shape 'ShLeaf'.
hasKindDataIdxIsLeaf ::
    forall w d.
    foreach (sig :: Sig) (t :: Ty) ->
    HasKind sig w t (KVal (TCon d)) ->
    tyShape t :~: ShLeaf
hasKindDataIdxIsLeaf _ _ (KVarT _ _) = Refl
hasKindDataIdxIsLeaf _ _ (KVarTR _ _) = Refl
hasKindDataIdxIsLeaf _ _ (KVarR _ _) = Refl
hasKindDataIdxIsLeaf _ _ (KVarO _ _) = Refl
hasKindDataIdxIsLeaf _ _ (KHidden trk _) = case trk of {}
hasKindDataIdxIsLeaf _ _ (KIdxFamily _ _ _) = Refl
hasKindDataIdxIsLeaf _ (TApp _ a) (KApp _ _ trk) =
    case substKindTRK @Zero @(typeRepl a) trk :: TypeRetKind (KVal (TCon d)) of {}
hasKindDataIdxIsLeaf _ (TCApp _ co) (KCApp _ _ trk) =
    case substKindTRK @Zero @(coerRepl co) trk :: TypeRetKind (KVal (TCon d)) of {}
hasKindDataIdxIsLeaf _ _ (KCast sh _ _) = case sh of {}
hasKindDataIdxIsLeaf _ _ (KPro _ _ _ _ _) = Refl
hasKindDataIdxIsLeaf _ _ (KTm _ _ _) = Refl

-- | Every closed fragment-F index kind has a non-size type.
idxKindNotSize :: IdxKindF sig (KVal a) -> isSizeTy a :~: False
idxKindNotSize (IKFData _) = Refl
idxKindNotSize (IKFFun _ _) = Refl
idxKindNotSize IKFMatch = Refl
idxKindNotSize IKFMult = Refl

-- | Congruence of @actUThin@ on 'JoinNom' under identical erased substitutions.
joinNomActUThin ::
    foreach (th :: Thin) (c :: Nat) (us :: List U) (u1 :: U) (u2 :: U) ->
    JoinNom sig u1 u2 ->
    JoinNom sig (actUThin th c us u1) (actUThin th c us u2)
joinNomActUThin th c [] u1 u2 j = joinNomShiftThin (liftThinN c th) u1 u2 j
joinNomActUThin th c (u0 : rest) u1 u2 j =
    joinNomSubst2 c (shiftUN Zero c u0) (shiftUN Zero c u0) (actUThin th (Succ c) rest u1) (actUThin th (Succ c) rest u2) joinNomRefl (joinNomActUThin th (Succ c) rest u1 u2 j)

-- | Helper: @NoVarU Zero u@ is preserved by @shiftU (Succ Zero)@.
noVarZeroShiftAt1 :: foreach (u :: U) -> NoVarU Zero u -> NoVarU Zero (shiftU (Succ Zero) u)
noVarZeroShiftAt1 u nv = noVarShiftAboveLocal Zero (Succ Zero) u (LESucc LEZero) nv

-- | Build an all-@True@ forbidden mask matching the length of a local prefix @gExtra@.
allTrueMask :: List Entry -> List Bool
allTrueMask [] = []
allTrueMask (_ : rest) = True : allTrueMask rest

-- | Strip a prefix @gExtra@ from a 'LookupEntry' whose index is not marked @True@ in @allTrueMask gExtra@.
stripLookupExtra ::
    foreach (gExtra :: List Entry) (gRest :: List Entry) (x :: Nat) (en :: Entry) ->
    lookupMask (allTrueMask gExtra) x :~: False ->
    LookupEntry (appendCtx gExtra gRest) x en ->
    StrippedLookup gExtra gRest en
stripLookupExtra [] _ x en _ lk = MkStrippedLookup x en lk Refl
stripLookupExtra (_ : _) _ Zero _ eq _ = case eq of {}
stripLookupExtra (_ : gExtra) gRest (Succ x) _ eq (EThere lk) =
    case lookupEntryOfLocal2 (appendCtx gExtra gRest) lk of
        Is en0 -> case stripLookupExtra gExtra gRest x en0 eq lk of
            MkStrippedLookup x0 en1 lk0 Refl -> MkStrippedLookup x0 en1 lk0 Refl
  where
    lookupEntryOfLocal2 :: foreach (g0 :: List Entry) -> LookupEntry g0 x0 en0 -> Is en0
    lookupEntryOfLocal2 (e0 : _) EHere = Is (shiftEntry Zero e0)
    lookupEntryOfLocal2 (_ : g0) (EThere l0) = case lookupEntryOfLocal2 g0 l0 of Is e0 -> Is (shiftEntry Zero e0)

-- | Result of stripping an all-forbidden prefix @gExtra@ from a 'LookupEntry'.
type StrippedLookup :: List Entry -> List Entry -> Entry -> Type
data StrippedLookup gExtra gRest en where
    MkStrippedLookup ::
        forall gExtra gRest en.
        foreach (x0 :: Nat) (en0 :: Entry) ->
        LookupEntry gRest x0 en0 ->
        en :~: shiftEntryNLocal (lenCtx gExtra) en0 ->
        StrippedLookup gExtra gRest en

-- | Repeatedly shift an 'Entry' at zero @n@ times.
shiftEntryNLocal :: Nat -> Entry -> Entry
shiftEntryNLocal Zero en = en
shiftEntryNLocal (Succ n) en = shiftEntry Zero (shiftEntryNLocal n en)

-- | Helper: @shiftEntryNLocal n (ECoer l r) :~: ECoer (shiftTyN n l) (shiftTyN n r)@.
shiftEntryNCoer :: foreach (n :: Nat) (l :: Ty) (r :: Ty) -> shiftEntryNLocal n (ECoer l r) :~: ECoer (shiftTyN n l) (shiftTyN n r)
shiftEntryNCoer Zero _ _ = Refl
shiftEntryNCoer (Succ n) l r = case shiftEntryNCoer n l r of Refl -> Refl

-- | Repeatedly shift a 'Kind' at zero @n@ times.
shiftKindNLocal :: Nat -> Kind -> Kind
shiftKindNLocal Zero k0 = k0
shiftKindNLocal (Succ m) k0 = shiftKind Zero (shiftKindNLocal m k0)

-- | Helper: @shiftEntryNLocal n en :~: ECoer l r@ implies @en :~: ECoer l0 r0@ with @l = shiftTyN n l0@, @r = shiftTyN n r0@.
shiftEntryNCoerInv :: foreach (n :: Nat) (en :: Entry) (l :: Ty) (r :: Ty) -> shiftEntryNLocal n en :~: ECoer l r -> ShiftCoerInv n en l r
shiftEntryNCoerInv Zero (ECoer l r) _ _ Refl = MkShiftCoerInv l r Refl Refl Refl
shiftEntryNCoerInv (Succ n) en l r eq = case en of
    ECoer l0 r0 -> case shiftEntryNCoer n l0 r0 of
        Refl -> case eq of Refl -> MkShiftCoerInv l0 r0 Refl Refl Refl
    EType k -> case shiftEntryNType n k of Refl -> case eq of {}
    ETerm a -> case shiftEntryNTerm n a of Refl -> case eq of {}
    ERet a -> case shiftEntryNRet n a of Refl -> case eq of {}
    ETypeR a -> case shiftEntryNTypeR n a of Refl -> case eq of {}
    ECoerR a b -> case shiftEntryNCoerR n a b of Refl -> case eq of {}
    ESizeOrd p -> case shiftEntryNSizeOrd n p of Refl -> case eq of {}
    ESizeSub a b -> case shiftEntryNSizeSub n a b of Refl -> case eq of {}
  where
    shiftEntryNType :: foreach (m :: Nat) (k0 :: Kind) -> shiftEntryNLocal m (EType k0) :~: EType (shiftKindNLocal m k0)
    shiftEntryNType Zero _ = Refl
    shiftEntryNType (Succ m) k0 = case shiftEntryNType m k0 of Refl -> Refl
    shiftEntryNTerm :: foreach (m :: Nat) (a0 :: Ty) -> shiftEntryNLocal m (ETerm a0) :~: ETerm (shiftTyN m a0)
    shiftEntryNTerm Zero _ = Refl
    shiftEntryNTerm (Succ m) a0 = case shiftEntryNTerm m a0 of Refl -> Refl
    shiftEntryNRet :: foreach (m :: Nat) (a0 :: Ty) -> shiftEntryNLocal m (ERet a0) :~: ERet (shiftTyN m a0)
    shiftEntryNRet Zero _ = Refl
    shiftEntryNRet (Succ m) a0 = case shiftEntryNRet m a0 of Refl -> Refl
    shiftEntryNTypeR :: foreach (m :: Nat) (a0 :: Ty) -> shiftEntryNLocal m (ETypeR a0) :~: ETypeR (shiftTyN m a0)
    shiftEntryNTypeR Zero _ = Refl
    shiftEntryNTypeR (Succ m) a0 = case shiftEntryNTypeR m a0 of Refl -> Refl
    shiftEntryNCoerR :: foreach (m :: Nat) (a0 :: Ty) (b0 :: Ty) -> shiftEntryNLocal m (ECoerR a0 b0) :~: ECoerR (shiftTyN m a0) (shiftTyN m b0)
    shiftEntryNCoerR Zero _ _ = Refl
    shiftEntryNCoerR (Succ m) a0 b0 = case shiftEntryNCoerR m a0 b0 of Refl -> Refl
    shiftEntryNSizeOrd :: foreach (m :: Nat) (p0 :: Ty) -> shiftEntryNLocal m (ESizeOrd p0) :~: ESizeOrd (shiftTyN m p0)
    shiftEntryNSizeOrd Zero _ = Refl
    shiftEntryNSizeOrd (Succ m) p0 = case shiftEntryNSizeOrd m p0 of Refl -> Refl
    shiftEntryNSizeSub :: foreach (m :: Nat) (a0 :: Ty) (b0 :: Ty) -> shiftEntryNLocal m (ESizeSub a0 b0) :~: ESizeSub (shiftTyN m a0) (shiftTyN m b0)
    shiftEntryNSizeSub Zero _ _ = Refl
    shiftEntryNSizeSub (Succ m) a0 b0 = case shiftEntryNSizeSub m a0 b0 of Refl -> Refl

-- | Inversion result of 'shiftEntryNCoerInv'.
type ShiftCoerInv :: Nat -> Entry -> Ty -> Ty -> Type
data ShiftCoerInv n en l r where
    MkShiftCoerInv ::
        forall n en l r.
        foreach (l0 :: Ty) (r0 :: Ty) ->
        en :~: ECoer l0 r0 ->
        l :~: shiftTyN n l0 ->
        r :~: shiftTyN n r0 ->
        ShiftCoerInv n en l r

-- | Helper: @actTyThin th n sl (shiftTyN n t) :~: shiftTyN n (actTyThin th Zero sl t)@.
actTyThinShiftNComm ::
    foreach (th :: Thin) (n :: Nat) (sl :: List CloseItem) (t :: Ty) ->
    actTyThin th n sl (shiftTyN n t) :~: shiftTyN n (actTyThin th Zero sl t)
actTyThinShiftNComm _ Zero _ _ = Refl
actTyThinShiftNComm th (Succ n) sl t =
    case actTyThinShiftCommLocal Zero n th sl (shiftTyN n t) LEZero of
        Refl -> case actTyThinShiftNComm th n sl t of Refl -> Refl

-- | Helper: @tyShape (shiftTyN n t) :~: tyShape t@.
tyShapeShiftN :: foreach (n :: Nat) (t :: Ty) -> tyShape (shiftTyN n t) :~: tyShape t
tyShapeShiftN Zero _ = Refl
tyShapeShiftN (Succ n) t = case tyShapeShift Zero (shiftTyN n t) of Refl -> tyShapeShiftN n t

-- | Length of a list of types (top-level for type-level reduction).
tyListLen :: List Ty -> Nat
tyListLen [] = Zero
tyListLen (_ : xs) = Succ (tyListLen xs)

-- | Application depth of a 'TyShape' (top-level for type-level reduction).
shapeAppDepth :: TyShape -> Nat
shapeAppDepth (ShApp f _) = Succ (shapeAppDepth f)
shapeAppDepth _ = Zero

-- | Helper: @shapeAppDepth (tyShape (applyTyArgs f xs)) :~: addNat (tyListLen xs) (shapeAppDepth (tyShape f))@.
depthApplyTyArgs :: foreach (f :: Ty) (xs :: List Ty) -> shapeAppDepth (tyShape (applyTyArgs f xs)) :~: addNat (tyListLen xs) (shapeAppDepth (tyShape f))
depthApplyTyArgs _ [] = Refl
depthApplyTyArgs f (x : xs) = case depthApplyTyArgs (TApp f x) xs of
    Refl -> addNatSuccR (tyListLen xs) (shapeAppDepth (tyShape f))

-- | Helper: @tyShape@ of @tConApp@ projects to each argument's @tyShape@.
tyShapeConAppProj ::
    foreach (d1 :: Nat) (d2 :: Nat) (ts1 :: List Ty) (ts2 :: List Ty) ->
    tyShape (tConApp d1 ts1) :~: tyShape (tConApp d2 ts2) ->
    Lookup ts1 k t1 ->
    Lookup ts2 k t2 ->
    tyShape t1 :~: tyShape t2
tyShapeConAppProj d1 d2 ts1 ts2 eq l1 l2 =
    let eqLen =
            case depthApplyTyArgs (TCon d1) ts1 of
                Refl -> case depthApplyTyArgs (TCon d2) ts2 of
                    Refl -> case addNatZeroR (tyListLen ts1) of
                        Refl -> case addNatZeroR (tyListLen ts2) of
                            Refl -> case eq of Refl -> Refl
     in go (TCon d1) (TCon d2) ts1 ts2 eqLen eq l1 l2
  where
    eqApplyHead :: foreach (f1 :: Ty) (f2 :: Ty) (xs1 :: List Ty) (xs2 :: List Ty) -> tyListLen xs1 :~: tyListLen xs2 -> tyShape (applyTyArgs f1 xs1) :~: tyShape (applyTyArgs f2 xs2) -> tyShape f1 :~: tyShape f2
    eqApplyHead _ _ [] [] _ eq0 = eq0
    eqApplyHead _ _ [] (_ : _) eqLen0 _ = case eqLen0 of {}
    eqApplyHead _ _ (_ : _) [] eqLen0 _ = case eqLen0 of {}
    eqApplyHead f1 f2 (x1 : xs1) (x2 : xs2) eqLen0 eq0 =
        case eqApplyHead (TApp f1 x1) (TApp f2 x2) xs1 xs2 (case eqLen0 of Refl -> Refl) eq0 of
            Refl -> Refl
    go :: foreach (f1 :: Ty) (f2 :: Ty) (xs1 :: List Ty) (xs2 :: List Ty) -> tyListLen xs1 :~: tyListLen xs2 -> tyShape (applyTyArgs f1 xs1) :~: tyShape (applyTyArgs f2 xs2) -> Lookup xs1 k t1 -> Lookup xs2 k t2 -> tyShape t1 :~: tyShape t2
    go f1 f2 (x1 : xs1) (x2 : xs2) eqLen0 eq0 LHere LHere =
        case eqApplyHead (TApp f1 x1) (TApp f2 x2) xs1 xs2 (case eqLen0 of Refl -> Refl) eq0 of
            Refl -> Refl
    go f1 f2 (x1 : xs1) (x2 : xs2) eqLen0 eq0 (LThere l1') (LThere l2') =
        go (TApp f1 x1) (TApp f2 x2) xs1 xs2 (case eqLen0 of Refl -> Refl) eq0 l1' l2'

-- | Helper: @relCtx@ over an all-coercion prefix plus a mode-aligned fragment-F context is the identity.
relCtxExtra :: CoerCtx gExtra -> relCtx gRest :~: gRest -> relCtx (appendCtx gExtra gRest) :~: appendCtx gExtra gRest
relCtxExtra CoerCtxNil eq = eq
relCtxExtra (CoerCtxCons rest) eq = case relCtxExtra rest eq of Refl -> Refl

-- | Helper: any 'FCoHas' derivation devoid of the extra coercion prefix @gExtra@ preserves 'tyShape' under @actTyThin th (lenCtx gExtra) sl1@.
fCoHasDevoidShape ::
    foreach
        (sig :: Sig)
        (gExtra :: List Entry)
        (g :: List Entry)
        (mctx :: ModeCtx)
        (w0 :: List Entry)
        (w :: List Entry)
        (th :: Thin)
        (sl1 :: List CloseItem)
        (sl2 :: List CloseItem)
        (co :: Co)
        (t1 :: Ty)
        (t2 :: Ty) ->
    CoerCtx gExtra ->
    DevoidCo (allTrueMask gExtra) co ->
    FCoHas sig (appendCtx gExtra (appendCtx g w0)) mctxAll co t1 t2 ->
    CPModeOk sig g mctx w0 w th sl1 sl2 ->
    ClosingPair sig g w0 w th sl1 sl2 ->
    tyShape (actTyThin th (lenCtx gExtra) sl1 t1) :~: tyShape (actTyThin th (lenCtx gExtra) sl1 t2)
fCoHasDevoidShape _ _ _ _ _ _ _ _ _ (CoRefl _) _ _ _ _ (FCRefl _) _ _ = Refl
fCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 (CoSym c) t2 t1 ccE (DCSym dc) (FCSym fc) ok cp =
    symEqLocal (fCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 c t1 t2 ccE dc fc ok cp)
fCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 (CoTrans c1 c2) t1 t3 ccE (DCTrans dc1 dc2) (FCTrans fc1 fc2) ok cp =
    case coEnds sig (appendCtx gExtra (appendCtx g w0)) c1 (fCoHasToCoHas fc1) of
        Is2 _ t2 ->
            case fCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 c1 t1 t2 ccE dc1 fc1 ok cp of
                Refl -> fCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 c2 t2 t3 ccE dc2 fc2 ok cp
fCoHasDevoidShape sig gExtra g _ w0 w th sl1 sl2 (CoVar x) t1 t2 _ (DCVar eqF) (FCVar lk) _ cp =
    case stripLookupExtra gExtra (appendCtx g w0) x (ECoer t1 t2) eqF lk of
        MkStrippedLookup x0 en0 lk0 eqEn ->
            case shiftEntryNCoerInv (lenCtx gExtra) en0 t1 t2 (symEqLocal eqEn) of
                MkShiftCoerInv l0 r0 Refl Refl Refl ->
                    case closingPairLookup sig g w0 w th sl1 sl2 x0 (ECoer l0 r0) cp lk0 of
                        CHitCoer _ _ (MkTyEq _ s1 s2 _) ->
                            case actTyThinShiftNComm th (lenCtx gExtra) sl1 l0 of
                                Refl -> case actTyThinShiftNComm th (lenCtx gExtra) sl1 r0 of
                                    Refl -> case tyShapeShiftN (lenCtx gExtra) (actTyThin th Zero sl1 l0) of
                                        Refl -> case tyShapeShiftN (lenCtx gExtra) (actTyThin th Zero sl1 r0) of
                                            Refl -> case s1 of Refl -> case s2 of Refl -> Refl
fCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 (CoCon d [cK, cL, cR]) _ _ ccE (DCCon (DCsCons dK (DCsCons dL (DCsCons dR DCsNil)))) (FCConEq _ fcK fcL fcR _ _) ok cp =
    case coEnds sig (appendCtx gExtra (appendCtx g w0)) cK (fCoHasToCoHas fcK) of
        Is2 k1 k2 -> case coEnds sig (appendCtx gExtra (appendCtx g w0)) cL (fCoHasToCoHas fcL) of
            Is2 l1 l2 -> case coEnds sig (appendCtx gExtra (appendCtx g w0)) cR (fCoHasToCoHas fcR) of
                Is2 r1 r2 ->
                    case actTyThinEq3 th (lenCtx gExtra) sl1 d k1 l1 r1 of
                        Refl -> case actTyThinEq3 th (lenCtx gExtra) sl1 d k2 l2 r2 of
                            Refl -> case fCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 cK k1 k2 ccE dK fcK ok cp of
                                Refl -> case fCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 cL l1 l2 ccE dL fcL ok cp of
                                    Refl -> case fCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 cR r1 r2 ccE dR fcR ok cp of
                                        Refl -> Refl
fCoHasDevoidShape _ gExtra _ _ _ _ th sl1 _ (CoPro d i [] _) (TPro _ _ [] fs1) (TPro _ _ [] fs2) _ _ (FCPro _ fargs _ _) _ _ =
    case fargs of
        FProCoNil -> case actTyThinProNil th (lenCtx gExtra) sl1 d i of Refl -> Refl
        FProCoNat _ _ _ _ -> case fs1 of
            [n1] -> case fs2 of
                [n2] -> case actTyThinProOne th (lenCtx gExtra) sl1 d i n1 of
                    Refl -> case actTyThinProOne th (lenCtx gExtra) sl1 d i n2 of Refl -> Refl
fCoHasDevoidShape sig gExtra g _ w0 w th sl1 _ (CoStep e e') _ _ ccE _ (FCStep ik _ d' _) ok cp =
    let sub1 = toIrrelCloseSub (closingPairLeft cp)
        fw0 = closingPairBaseWorld cp
     in case relCtxExtra ccE (cpModeRelCtx ok (worldCoerCtx fw0)) of
            Refl ->
                let hk' = reflectKind sig (appendCtx gExtra (appendCtx g w0)) e' d' (liftedResult (idxKindFHasKindLocal ik))
                 in case actTyThinTmLocal th (lenCtx gExtra) sl1 e of
                        Refl -> case tyShapeActTyThinLoc sig g w0 w th sl1 gExtra (reflect e') sub1 hk' of
                            Refl -> symEqLocal (tyShapeReflectTyped e' d' (idxKindNotSize ik))
fCoHasDevoidShape sig gExtra g _ w0 w th sl1 _ (CoCall f kos) _ _ ccE _ (FCCall _ fargs d1 d2) ok cp =
    let sub1 = toIrrelCloseSub (closingPairLeft cp)
        fw0 = closingPairBaseWorld cp
        ik = fCallArgsResIdx fargs
     in case fCallArgsTs sig (appendCtx gExtra (appendCtx g w0)) kos fargs of
            Is2 ts1 ts2 -> case relCtxExtra ccE (cpModeRelCtx ok (worldCoerCtx fw0)) of
                Refl ->
                    let hk1 = reflectKind sig (appendCtx gExtra (appendCtx g w0)) (applyArgs f (unreflects ts1)) d1 (liftedResult (idxKindFHasKindLocal ik))
                        hk2 = reflectKind sig (appendCtx gExtra (appendCtx g w0)) (applyArgs f (unreflects ts2)) d2 (liftedResult (idxKindFHasKindLocal ik))
                     in case tyShapeActTyThinLoc sig g w0 w th sl1 gExtra (reflect (applyArgs f (unreflects ts1))) sub1 hk1 of
                            Refl -> case tyShapeActTyThinLoc sig g w0 w th sl1 gExtra (reflect (applyArgs f (unreflects ts2))) sub1 hk2 of
                                Refl -> case tyShapeReflectTyped (applyArgs f (unreflects ts1)) d1 (idxKindNotSize ik) of
                                    Refl -> case tyShapeReflectTyped (applyArgs f (unreflects ts2)) d2 (idxKindNotSize ik) of Refl -> Refl
fCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 (CoCoArr e1 e2 b) (TCoArr k1 k1' t1 s1 b1) (TCoArr k2 k2' t2 s2 _) ccE (DCCoArr d1 d2 dbOuter) (FCCoArr _ _ _ _ _ _ _ _ _ hb2 _ _ fe1 fe2 fb dbInner) ok cp =
    let sub1 = toIrrelCloseSub (closingPairLeft cp)
     in case coEnds sig (ECoer t1 s1 : appendCtx gExtra (appendCtx g w0)) b (fCoHasToCoHas fb) of
            Is2 _ b2 ->
                let cTrans = CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))
                 in case actTyThinCoArr th (lenCtx gExtra) sl1 k1 k1' t1 s1 b1 of
                        Refl -> case actTyThinCoArr th (lenCtx gExtra) sl1 k2 k2' t2 s2 (instCo (shiftTy (Succ Zero) b2) cTrans) of
                            Refl -> case fCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 e1 t1 t2 ccE d1 fe1 ok cp of
                                Refl -> case fCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 e2 s1 s2 ccE d2 fe2 ok cp of
                                    Refl ->
                                        let dbUnion = devoidUnion (True : []) (False : allTrueMask gExtra) b dbInner dbOuter
                                            hkB2Loc = closeSubKindTypeLoc sig g w0 w th sl1 (ECoer t1 s1 : gExtra) b2 sub1 (fHasKindToHasKind hb2)
                                         in case actEntryThinCoer th (lenCtx gExtra) sl1 t1 s1 of
                                                Refl -> case fCoHasDevoidShape sig (ECoer t1 s1 : gExtra) g mctx w0 w th sl1 sl2 b b1 b2 (CoerCtxCons ccE) dbUnion fb ok cp of
                                                    eqB ->
                                                        case actTyThinInstCoAt th (Succ (lenCtx gExtra)) sl1 (shiftTy (Succ Zero) b2) cTrans of
                                                            Refl -> case actTyThinShiftCommLocal (Succ Zero) (Succ (lenCtx gExtra)) th sl1 b2 (LESucc LEZero) of
                                                                Refl -> case eraseShiftTy (Succ Zero) (actTyThin th (Succ (lenCtx gExtra)) sl1 b2) of
                                                                    Refl -> case tyShapeInstCo (shiftTy (Succ Zero) (actTyThin th (Succ (lenCtx gExtra)) sl1 b2)) (actCoThin th (Succ (lenCtx gExtra)) sl1 cTrans) (noVarZeroShiftAt1 (eraseTy (actTyThin th (Succ (lenCtx gExtra)) sl1 b2)) (coerNoVarKindTop sig hkB2Loc)) of
                                                                        Refl -> case tyShapeShift (Succ Zero) (actTyThin th (Succ (lenCtx gExtra)) sl1 b2) of
                                                                            Refl -> case eqB of Refl -> Refl
fCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 (CoNth _ c0) _ _ ccE (DCNth dc) (FCNthCon fc sp1 sp2 l1 l2) ok cp =
    case coEnds sig (appendCtx gExtra (appendCtx g w0)) c0 (fCoHasToCoHas fc) of
        Is2 u1 u2 -> case isConSpineVal (tConSpine u1) sp1 of
            Is2 d1 ts1 -> case isConSpineVal (tConSpine u2) sp2 of
                Is2 d2 ts2 ->
                    case tConSpineEq u1 sp1 of
                        Refl -> case tConSpineEq u2 sp2 of
                            Refl ->
                                let eq = fCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 c0 (tConApp d1 ts1) (tConApp d2 ts2) ccE dc fc ok cp
                                 in case actTyThinConApp th (lenCtx gExtra) sl1 d1 ts1 of
                                        Refl -> case actTyThinConApp th (lenCtx gExtra) sl1 d2 ts2 of
                                            Refl -> tyShapeConAppProj d1 d2 (actTysThin th (lenCtx gExtra) sl1 ts1) (actTysThin th (lenCtx gExtra) sl1 ts2) eq (lookupActTys th (lenCtx gExtra) sl1 ts1 l1) (lookupActTys th (lenCtx gExtra) sl1 ts2 l2)
fCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 (CoFieldR Zero _ _ _ _ r0) _ _ ccE (DCFieldR _ dr) (FCFieldREq _ fr _ l1 l2) ok cp =
    case rcoEnds sig (appendCtx gExtra (appendCtx g w0)) r0 (fRCoHasToRCoHas fr) of
        Is2 (TApp (TApp (TApp (TCon d) k1) a1) b1) (TApp (TApp (TApp (TCon _) k2) a2) b2) ->
            let eq = fRCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 r0 (tConApp d [k1, a1, b1]) (tConApp d [k2, a2, b2]) ccE dr fr ok cp
             in case actTyThinEq3 th (lenCtx gExtra) sl1 d k1 a1 b1 of
                    Refl -> case actTyThinEq3 th (lenCtx gExtra) sl1 d k2 a2 b2 of
                        Refl -> tyShapeConAppProj d d [actTyThin th (lenCtx gExtra) sl1 k1, actTyThin th (lenCtx gExtra) sl1 a1, actTyThin th (lenCtx gExtra) sl1 b1] [actTyThin th (lenCtx gExtra) sl1 k2, actTyThin th (lenCtx gExtra) sl1 a2, actTyThin th (lenCtx gExtra) sl1 b2] eq (lookupActTys th (lenCtx gExtra) sl1 [k1, a1, b1] l1) (lookupActTys th (lenCtx gExtra) sl1 [k2, a2, b2] l2)
fCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 (CoCoArrL r0) t1 u1 ccE (DCCoArrL dr) (FCCoArrL fr) ok cp =
    case rcoEnds sig (appendCtx gExtra (appendCtx g w0)) r0 (fRCoHasToRCoHas fr) of
        Is2 (TCoArr k1 k1' _ t2 b1) (TCoArr k2 k2' _ u2 b2) ->
            case actTyThinCoArr th (lenCtx gExtra) sl1 k1 k1' t1 t2 b1 of
                Refl -> case actTyThinCoArr th (lenCtx gExtra) sl1 k2 k2' u1 u2 b2 of
                    Refl -> case fRCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 r0 (TCoArr k1 k1' t1 t2 b1) (TCoArr k2 k2' u1 u2 b2) ccE dr fr ok cp of Refl -> Refl
fCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 (CoCoArrR r0) t2 u2 ccE (DCCoArrR dr) (FCCoArrR fr) ok cp =
    case rcoEnds sig (appendCtx gExtra (appendCtx g w0)) r0 (fRCoHasToRCoHas fr) of
        Is2 (TCoArr k1 k1' t1 _ b1) (TCoArr k2 k2' u1 _ b2) ->
            case actTyThinCoArr th (lenCtx gExtra) sl1 k1 k1' t1 t2 b1 of
                Refl -> case actTyThinCoArr th (lenCtx gExtra) sl1 k2 k2' u1 u2 b2 of
                    Refl -> case fRCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 r0 (TCoArr k1 k1' t1 t2 b1) (TCoArr k2 k2' u1 u2 b2) ccE dr fr ok cp of Refl -> Refl

-- | Companion shape-preservation lemma for 'FRCoHas' under 'DevoidRCo'.
fRCoHasDevoidShape ::
    foreach
        (sig :: Sig)
        (gExtra :: List Entry)
        (g :: List Entry)
        (mctx :: ModeCtx)
        (w0 :: List Entry)
        (w :: List Entry)
        (th :: Thin)
        (sl1 :: List CloseItem)
        (sl2 :: List CloseItem)
        (rco :: RCo)
        (t1 :: Ty)
        (t2 :: Ty) ->
    CoerCtx gExtra ->
    DevoidRCo (allTrueMask gExtra) rco ->
    FRCoHas sig (appendCtx gExtra (appendCtx g w0)) mctxAll rco t1 t2 ->
    CPModeOk sig g mctx w0 w th sl1 sl2 ->
    ClosingPair sig g w0 w th sl1 sl2 ->
    tyShape (actTyThin th (lenCtx gExtra) sl1 t1) :~: tyShape (actTyThin th (lenCtx gExtra) sl1 t2)
fRCoHasDevoidShape _ _ _ _ _ _ _ _ _ (RCoRefl _) _ _ _ _ (FRCRefl _) _ _ = Refl
fRCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 (RCoSym r) t2 t1 ccE (DRCSym dr) (FRCSym fr) ok cp =
    symEqLocal (fRCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 r t1 t2 ccE dr fr ok cp)
fRCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 (RCoTrans r1 r2) t1 t3 ccE (DRCTrans dr1 dr2) (FRCTrans fr1 fr2) ok cp =
    case rcoEnds sig (appendCtx gExtra (appendCtx g w0)) r1 (fRCoHasToRCoHas fr1) of
        Is2 _ t2 ->
            case fRCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 r1 t1 t2 ccE dr1 fr1 ok cp of
                Refl -> fRCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 r2 t2 t3 ccE dr2 fr2 ok cp
fRCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 (RCoSub co) t1 t2 ccE (DRCSub dc) (FRCSub fc) ok cp =
    fCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 co t1 t2 ccE dc fc ok cp
fRCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 (RCoCon d rargs) _ _ ccE (DRCCon dras) (FRCConEq _ _ _ (FRoleArgsEq fcK fcL fcR) _ _) ok cp =
    case rargs of
        [RANom cK, RANom cL, RANom cR] ->
            case dras of
                DRAsCons (DRANom dK) (DRAsCons (DRANom dL) (DRAsCons (DRANom dR) DRAsNil)) ->
                    case coEnds sig (appendCtx gExtra (appendCtx g w0)) cK (fCoHasToCoHas fcK) of
                        Is2 k1 k2 -> case coEnds sig (appendCtx gExtra (appendCtx g w0)) cL (fCoHasToCoHas fcL) of
                            Is2 l1 l2 -> case coEnds sig (appendCtx gExtra (appendCtx g w0)) cR (fCoHasToCoHas fcR) of
                                Is2 r1 r2 ->
                                    case actTyThinEq3 th (lenCtx gExtra) sl1 d k1 l1 r1 of
                                        Refl -> case actTyThinEq3 th (lenCtx gExtra) sl1 d k2 l2 r2 of
                                            Refl -> case fCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 cK k1 k2 ccE dK fcK ok cp of
                                                Refl -> case fCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 cL l1 l2 ccE dL fcL ok cp of
                                                    Refl -> case fCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 cR r1 r2 ccE dR fcR ok cp of
                                                        Refl -> Refl
fRCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 (RCoFunDom r0) a1 a2 ccE (DRCFunDom dr) (FRCFunDom v1 v2 fr) ok cp =
    case rcoEnds sig (appendCtx gExtra (appendCtx g w0)) r0 (fRCoHasToRCoHas fr) of
        Is2 t1 t2 ->
            let eq = fRCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 r0 t1 t2 ccE dr fr ok cp
             in case v1 of
                    OrdinaryFun -> case v2 of
                        OrdinaryFun -> case t1 of
                            TArr tm1 mf1 mp1 h11 h12 _ b1 -> case t2 of
                                TArr tm2 mf2 mp2 h21 h22 _ b2 ->
                                    case actTyThinArr th (lenCtx gExtra) sl1 tm1 mf1 mp1 h11 h12 a1 b1 of
                                        Refl -> case actTyThinArr th (lenCtx gExtra) sl1 tm2 mf2 mp2 h21 h22 a2 b2 of
                                            Refl -> case eq of Refl -> Refl
                        RetainedFun -> case t1 of
                            TArr tm1 mf1 mp1 h11 h12 _ b1 -> case t2 of
                                TPi tm2 vis2 mp2 _ b2 ->
                                    case actTyThinArr th (lenCtx gExtra) sl1 tm1 mf1 mp1 h11 h12 a1 b1 of
                                        Refl -> case actTyThinPi th (lenCtx gExtra) sl1 tm2 vis2 mp2 a2 b2 of
                                            Refl -> case eq of {}
                    RetainedFun -> case v2 of
                        RetainedFun -> case t1 of
                            TPi tm1 vis1 mp1 _ b1 -> case t2 of
                                TPi tm2 vis2 mp2 _ b2 ->
                                    case actTyThinPi th (lenCtx gExtra) sl1 tm1 vis1 mp1 a1 b1 of
                                        Refl -> case actTyThinPi th (lenCtx gExtra) sl1 tm2 vis2 mp2 a2 b2 of
                                            Refl -> case eq of Refl -> Refl
                        OrdinaryFun -> case t1 of
                            TPi tm1 vis1 mp1 _ b1 -> case t2 of
                                TArr tm2 mf2 mp2 h21 h22 _ b2 ->
                                    case actTyThinPi th (lenCtx gExtra) sl1 tm1 vis1 mp1 a1 b1 of
                                        Refl -> case actTyThinArr th (lenCtx gExtra) sl1 tm2 mf2 mp2 h21 h22 a2 b2 of
                                            Refl -> case eq of {}
fRCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 (RCoFunInst r0 e) _ _ ccE (DRCFunInst dr) (FRCFunInst v1 v2 fr hk1 hk2 fe) ok cp =
    case rcoEnds sig (appendCtx gExtra (appendCtx g w0)) r0 (fRCoHasToRCoHas fr) of
        Is2 t1 t2 ->
            let sub1 = toIrrelCloseSub (closingPairLeft cp)
                eq = fRCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 r0 t1 t2 ccE dr fr ok cp
             in case v1 of
                    OrdinaryFun -> case v2 of
                        OrdinaryFun -> case t1 of
                            TArr tm1 mf1 mp1 h11 h12 a1 b1 -> case t2 of
                                TArr tm2 mf2 mp2 h21 h22 a2 b2 ->
                                    case actTyThinArr th (lenCtx gExtra) sl1 tm1 mf1 mp1 h11 h12 a1 b1 of
                                        Refl -> case actTyThinArr th (lenCtx gExtra) sl1 tm2 mf2 mp2 h21 h22 a2 b2 of
                                            Refl -> case substShiftTy Zero (termRepl (ECastR e (RCoSym (RCoFunDom r0)))) b1 of
                                                Refl -> case substShiftTy Zero (termRepl e) b2 of
                                                    Refl -> case eq of Refl -> Refl
                        RetainedFun -> case t1 of
                            TArr tm1 mf1 mp1 h11 h12 a1 b1 -> case t2 of
                                TPi tm2 vis2 mp2 a2 b2 ->
                                    case actTyThinArr th (lenCtx gExtra) sl1 tm1 mf1 mp1 h11 h12 a1 b1 of
                                        Refl -> case actTyThinPi th (lenCtx gExtra) sl1 tm2 vis2 mp2 a2 b2 of
                                            Refl -> case eq of {}
                    RetainedFun -> case v2 of
                        RetainedFun -> case t1 of
                            TPi tm1 vis1 mp1 a1 b1 -> case t2 of
                                TPi tm2 vis2 mp2 a2 b2 ->
                                    case hk1 of
                                        FKPi _ decl1 _ _ fb1 -> case hk2 of
                                            FKPi _ _ _ _ fb2 ->
                                                case actTyThinPi th (lenCtx gExtra) sl1 tm1 vis1 mp1 a1 b1 of
                                                    Refl -> case actTyThinPi th (lenCtx gExtra) sl1 tm2 vis2 mp2 a2 b2 of
                                                        Refl ->
                                                            let de2 = fHasTypeToHasType fe
                                                                de1 = TyCastR de2 (RCSym (RCFunDom v1 v2 (fRCoHasToRCoHas fr))) (liftedResult (groundDeclKindLocal decl1))
                                                             in case tyShapeActTyThinLoc sig g w0 w th sl1 gExtra (instTm b1 (ECastR e (RCoSym (RCoFunDom r0)))) sub1 (kindSubst sig Zero (ERet a1 : appendCtx gExtra (appendCtx g w0)) (appendCtx gExtra (appendCtx g w0)) (RANom (CoRefl unitBody)) (ECastR e (RCoSym (RCoFunDom r0))) b1 (SZ (Is (ERet a1)) (HitRet (Is (ECastR e (RCoSym (RCoFunDom r0)))) (toIrrel de1))) (fHasKindToHasKind fb1)) of
                                                                    Refl -> case tyShapeActTyThinLoc sig g w0 w th sl1 gExtra (instTm b2 e) sub1 (kindSubst sig Zero (ERet a2 : appendCtx gExtra (appendCtx g w0)) (appendCtx gExtra (appendCtx g w0)) (RANom (CoRefl unitBody)) e b2 (SZ (Is (ERet a2)) (HitRet (Is e) (toIrrel de2))) (fHasKindToHasKind fb2)) of
                                                                        Refl -> case tyShapeInstTmTyped b1 (ECastR e (RCoSym (RCoFunDom r0))) (toIrrel de1) Refl of
                                                                            Refl -> case tyShapeInstTmTyped b2 e (toIrrel de2) Refl of
                                                                                Refl -> case tyShapeActTyThinLoc sig g w0 w th sl1 (ERet a1 : gExtra) b1 sub1 (fHasKindToHasKind fb1) of
                                                                                    Refl -> case tyShapeActTyThinLoc sig g w0 w th sl1 (ERet a2 : gExtra) b2 sub1 (fHasKindToHasKind fb2) of
                                                                                        Refl -> case eq of Refl -> Refl
                        OrdinaryFun -> case t1 of
                            TPi tm1 vis1 mp1 a1 b1 -> case t2 of
                                TArr tm2 mf2 mp2 h21 h22 a2 b2 ->
                                    case actTyThinPi th (lenCtx gExtra) sl1 tm1 vis1 mp1 a1 b1 of
                                        Refl -> case actTyThinArr th (lenCtx gExtra) sl1 tm2 mf2 mp2 h21 h22 a2 b2 of
                                            Refl -> case eq of {}
fRCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 (RCoCoInst r0 c0) _ _ ccE (DRCCoInst dr _) (FRCCoInst fr hk1 hk2 fc) ok cp =
    case rcoEnds sig (appendCtx gExtra (appendCtx g w0)) r0 (fRCoHasToRCoHas fr) of
        Is2 (TCoArr k1 k1' t1 t2 b1) (TCoArr k2 k2' u1 u2 b2) ->
            case hk1 of
                FKCoArr _ _ _ _ fb1 nv1 -> case hk2 of
                    FKCoArr _ _ _ _ fb2 nv2 ->
                        let sub1 = toIrrelCloseSub (closingPairLeft cp)
                            eq = fRCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 r0 (TCoArr k1 k1' t1 t2 b1) (TCoArr k2 k2' u1 u2 b2) ccE dr fr ok cp
                            c1 = CoTrans (CoCoArrL r0) (CoTrans c0 (CoSym (CoCoArrR r0)))
                            dc2 = fCoHasToCoHas fc
                            dc1 = CTrans (CCoArrL (fRCoHasToRCoHas fr)) (CTrans dc2 (CSym (CCoArrR (fRCoHasToRCoHas fr))))
                         in case actTyThinCoArr th (lenCtx gExtra) sl1 k1 k1' t1 t2 b1 of
                                Refl -> case actTyThinCoArr th (lenCtx gExtra) sl1 k2 k2' u1 u2 b2 of
                                    Refl -> case tyShapeActTyThinLoc sig g w0 w th sl1 gExtra (instCo b1 c1) sub1 (kindSubst sig Zero (ECoer t1 t2 : appendCtx gExtra (appendCtx g w0)) (appendCtx gExtra (appendCtx g w0)) (RANom c1) (ETy unitBody) b1 (SZ (Is (ECoer t1 t2)) (HitCoer (Is c1) dc1)) (fHasKindToHasKind fb1)) of
                                        Refl -> case tyShapeActTyThinLoc sig g w0 w th sl1 gExtra (instCo b2 c0) sub1 (kindSubst sig Zero (ECoer u1 u2 : appendCtx gExtra (appendCtx g w0)) (appendCtx gExtra (appendCtx g w0)) (RANom c0) (ETy unitBody) b2 (SZ (Is (ECoer u1 u2)) (HitCoer (Is c0) dc2)) (fHasKindToHasKind fb2)) of
                                            Refl -> case tyShapeInstCo b1 c1 nv1 of
                                                Refl -> case tyShapeInstCo b2 c0 nv2 of
                                                    Refl -> case tyShapeActTyThinLoc sig g w0 w th sl1 (ECoer t1 t2 : gExtra) b1 sub1 (fHasKindToHasKind fb1) of
                                                        Refl -> case tyShapeActTyThinLoc sig g w0 w th sl1 (ECoer u1 u2 : gExtra) b2 sub1 (fHasKindToHasKind fb2) of
                                                            Refl -> case eq of Refl -> Refl
fRCoHasDevoidShape _ gExtra _ _ _ _ th sl1 _ (RCoField (Succ Zero) Zero _ _ _ _) (TCon d) (TCon _) _ _ (FRCFieldNat _ _ _) _ _ =
    case actTyThinCon th (lenCtx gExtra) sl1 d of Refl -> Refl
fRCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 (RCoField Zero _ _ _ _ r0) _ _ ccE (DRCField _ dr) (FRCFieldEq _ fr _ l1 l2) ok cp =
    case rcoEnds sig (appendCtx gExtra (appendCtx g w0)) r0 (fRCoHasToRCoHas fr) of
        Is2 (TApp (TApp (TApp (TCon d) k1) a1) b1) (TApp (TApp (TApp (TCon _) k2) a2) b2) ->
            let eq = fRCoHasDevoidShape sig gExtra g mctx w0 w th sl1 sl2 r0 (tConApp d [k1, a1, b1]) (tConApp d [k2, a2, b2]) ccE dr fr ok cp
             in case actTyThinEq3 th (lenCtx gExtra) sl1 d k1 a1 b1 of
                    Refl -> case actTyThinEq3 th (lenCtx gExtra) sl1 d k2 a2 b2 of
                        Refl -> tyShapeConAppProj d d [actTyThin th (lenCtx gExtra) sl1 k1, actTyThin th (lenCtx gExtra) sl1 a1, actTyThin th (lenCtx gExtra) sl1 b1] [actTyThin th (lenCtx gExtra) sl1 k2, actTyThin th (lenCtx gExtra) sl1 a2, actTyThin th (lenCtx gExtra) sl1 b2] eq (lookupActTys th (lenCtx gExtra) sl1 [k1, a1, b1] l1) (lookupActTys th (lenCtx gExtra) sl1 [k2, a2, b2] l2)

-- | Helper: any two closed fragment-F index types related by 'TyEq' are identical.
idxKindFTyEqEq ::
    foreach (a :: Ty) (b :: Ty) ->
    IdxKindF sig (KVal a) ->
    IdxKindF sig (KVal b) ->
    TyEq sig w a b ->
    a :~: b
idxKindFTyEqEq _ _ (IKFData _) (IKFData _) (MkTyEq _ Refl Refl _) = Refl
idxKindFTyEqEq _ _ (IKFFun _ _) (IKFFun _ _) (MkTyEq _ Refl Refl _) = Refl
idxKindFTyEqEq _ _ IKFMatch IKFMatch (MkTyEq _ Refl Refl _) = Refl
idxKindFTyEqEq _ _ IKFMult IKFMult (MkTyEq _ Refl Refl _) = Refl
idxKindFTyEqEq _ _ (IKFData _) (IKFFun _ _) (MkTyEq _ Refl eq _) = case eq of {}
idxKindFTyEqEq _ _ (IKFData _) IKFMatch (MkTyEq _ Refl eq _) = case eq of {}
idxKindFTyEqEq _ _ (IKFData _) IKFMult (MkTyEq _ Refl eq _) = case eq of {}
idxKindFTyEqEq _ _ (IKFFun _ _) (IKFData _) (MkTyEq _ Refl eq _) = case eq of {}
idxKindFTyEqEq _ _ (IKFFun _ _) IKFMatch (MkTyEq _ Refl eq _) = case eq of {}
idxKindFTyEqEq _ _ (IKFFun _ _) IKFMult (MkTyEq _ Refl eq _) = case eq of {}
idxKindFTyEqEq _ _ IKFMatch (IKFData _) (MkTyEq _ Refl eq _) = case eq of {}
idxKindFTyEqEq _ _ IKFMatch (IKFFun _ _) (MkTyEq _ Refl eq _) = case eq of {}
idxKindFTyEqEq _ _ IKFMatch IKFMult (MkTyEq _ Refl eq _) = case eq of {}
idxKindFTyEqEq _ _ IKFMult (IKFData _) (MkTyEq _ Refl eq _) = case eq of {}
idxKindFTyEqEq _ _ IKFMult (IKFFun _ _) (MkTyEq _ Refl eq _) = case eq of {}
idxKindFTyEqEq _ _ IKFMult IKFMatch (MkTyEq _ Refl eq _) = case eq of {}

-- | Helper: @actEThin@ distributes over @ECastR e (RCoSym (RCoFunDom rco))@.
actEThinCastRFunDom ::
    foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (e :: Expr) (rco :: RCo) ->
    actEThin th c sl (ECastR e (RCoSym (RCoFunDom rco))) :~: ECastR (actEThin th c sl e) (RCoSym (RCoFunDom (actRCoThin th c sl rco)))
actEThinCastRFunDom th c [] e rco = go (liftThinN c th) e rco
  where
    go ::
        foreach (th0 :: Thin) (e0 :: Expr) (r0 :: RCo) ->
        shiftEThin th0 (ECastR e0 (RCoSym (RCoFunDom r0))) :~: ECastR (shiftEThin th0 e0) (RCoSym (RCoFunDom (shiftRCoThin th0 r0)))
    go [] _ _ = Refl
    go (k : ks) e0 r0 = go ks (shiftE k e0) (shiftRCo k r0)
actEThinCastRFunDom th c (_ : rest) e rco = case actEThinCastRFunDom th (Succ c) rest e rco of Refl -> Refl

-- | Helper: @actEThin@ distributes over @EApp (shiftE Zero f) (EVar Zero)@ at cutoff @Succ c@.
actEThinAppShiftVarAt ::
    foreach (c :: Nat) (th :: Thin) (sl :: List CloseItem) (f :: Expr) ->
    actEThin th (Succ c) sl (EApp (shiftE Zero f) (EVar Zero)) :~: EApp (shiftE Zero (actEThin th c sl f)) (EVar Zero)
actEThinAppShiftVarAt c th [] f =
    case liftThinNSucc c th of
        Refl -> go (liftThinN c th) f
  where
    go :: foreach (th0 :: Thin) (f0 :: Expr) -> shiftEThin (liftThin th0) (EApp (shiftE Zero f0) (EVar Zero)) :~: EApp (shiftE Zero (shiftEThin th0 f0)) (EVar Zero)
    go [] _ = Refl
    go (k : ks) f0 = case shiftShiftE @Zero @k LEZero f0 of Refl -> go ks (shiftE k f0)
actEThinAppShiftVarAt c th (ci : rest) f =
    case actEThinAppShiftVarAt (Succ c) th rest f of
        Refl -> case shiftSubstE Zero c LEZero (shiftReplN c (closeItemRepl ci)) (actEThin th (Succ c) rest f) of Refl -> Refl

-- | Helper: @actEThin@ distributes over @EApp (shiftE Zero f) (EVar Zero)@.
actEThinAppShiftVarZero ::
    foreach (th :: Thin) (sl :: List CloseItem) (f :: Expr) ->
    actEThin th (Succ Zero) sl (EApp (shiftE Zero f) (EVar Zero)) :~: EApp (shiftE Zero (actEThin th Zero sl f)) (EVar Zero)
actEThinAppShiftVarZero = actEThinAppShiftVarAt Zero

-- | Helper: @shiftTyThin th (TCon d) :~: TCon d@.
shiftTyThinCon :: foreach (th :: Thin) (d :: Nat) -> shiftTyThin th (TCon d) :~: TCon d
shiftTyThinCon [] _ = Refl
shiftTyThinCon (_ : cs) d = shiftTyThinCon cs d

-- | Helper: apply a 'SemRelCoArr' to a shifted-body coercion arrow by extending @w@ with one coercion entry and strengthening back.
applyCoArrShift ::
    foreach (sig :: Sig) (w :: List Entry) (l :: Ty) (r :: Ty) (res :: Ty) (u1 :: U) (u2 :: U) ->
    FunExtWorld sig w ->
    WfEntry sig w (ECoer l r) ->
    TyEq sig w l r ->
    SemRel sig w (TCoArr k1 k2 l r (shiftTy Zero res)) u1 u2 ->
    SemRel sig w res (UApp u1 UBulletU) (UApp u2 UBulletU)
applyCoArrShift sig w l r res u1 u2 fw we eqLR (MkSemRel _ Refl srCA) =
    case srCA of
        SRCoArr _ _ _ fBody ->
            let wwTop = worldWkTop l r w we eqLR
                eqLR' = tyEqWk sig w (ECoer l r : w) [Zero] l r (worldCoerCtx fw) (worldWkToCoerWk wwTop) eqLR
                srExt = fBody wwTop eqLR' (CoVar Zero) (CVar EHere) UBulletU uBulletClosed
             in case shiftShiftTy @Zero @Zero LEZero res of
                    Refl -> case substShiftTy Zero (coerRepl (CoVar Zero)) (shiftTy Zero res) of
                        Refl -> case tyShapeShift Zero res of
                            Refl -> semRelStrengthenTop sig w l r res (UApp u1 UBulletU) (UApp u2 UBulletU) fw we eqLR (MkSemRel (tyShape res) Refl srExt)

-- | Helper: @SemRel@ on a ground datatype from a 'GroundDecl' and equality of @actTyThin@ on @TCon d@.
groundTermRes ::
    foreach (sig :: Sig) (w :: List Entry) (d :: Nat) (arg :: Expr) (th :: Thin) (sl1 :: List CloseItem) (sl2 :: List CloseItem) ->
    GroundDecl sig dom d ->
    GroundValue dom d arg ->
    HasKind sig w (TCon d) KType ->
    FundTermRes
        sig
        w
        (actTyThin th Zero sl1 (TCon d))
        (actTyThin th Zero sl2 (TCon d))
        (actUThin th Zero (eraseCloseSub sl1) (eraseE arg))
        (actUThin th Zero (eraseCloseSub sl2) (eraseE arg))
groundTermRes sig w d arg th sl1 sl2 decl val hkD =
    let cu = groundValueClosed d arg val
     in case actTyThinCon th Zero sl1 d of
            Refl -> case actTyThinCon th Zero sl2 d of
                Refl -> case actUThinClosed th Zero (eraseCloseSub sl1) (eraseE arg) cu of
                    Refl -> case actUThinClosed th Zero (eraseCloseSub sl2) (eraseE arg) cu of
                        Refl -> MkFundTermRes hkD hkD (tyEqRefl sig w (TCon d)) (MkSemRel (ShCon d) Refl (SRGround (GroundSettlement arg decl val StarRefl StarRefl)))
  where
    groundValueClosed :: foreach (d0 :: Nat) (e0 :: Expr) -> GroundValue dom0 d0 e0 -> ClosedU (eraseE e0)
    groundValueClosed d0 _ (NatValue n) = natValueClosed d0 n
    groundValueClosed _ _ BoolFalse = SUCon SUsNil
    groundValueClosed _ _ BoolTrue = SUCon SUsNil

-- | Fundamental Lemma (@T-sem@) for fragment-F terms ('FHasType').
fundTerm ::
    foreach
        (sig :: Sig)
        (g :: List Entry)
        (mctx :: ModeCtx)
        (w0 :: List Entry)
        (w :: List Entry)
        (th :: Thin)
        (sl1 :: List CloseItem)
        (sl2 :: List CloseItem)
        (e :: Expr)
        (a :: Ty) ->
    FHasType sig (appendCtx g w0) (appendModeCtx mctx (coerModeCtx w0)) e a ->
    CPModeOk sig g mctx w0 w th sl1 sl2 ->
    ClosingPair sig g w0 w th sl1 sl2 ->
    FundTermRes
        sig
        w
        (actTyThin th Zero sl1 a)
        (actTyThin th Zero sl2 a)
        (actUThin th Zero (eraseCloseSub sl1) (eraseE e))
        (actUThin th Zero (eraseCloseSub sl2) (eraseE e))
fundTerm sig g _ w0 w th sl1 sl2 (EVar x) a (FTyVar lk) _ cp =
    case closingPairLookup sig g w0 w th sl1 sl2 x (ETerm a) cp lk of
        CHitTerm _ _ hk1 hk2 _ _ eq12 sr ->
            case eraseActEThin th Zero sl1 (EVar x) of
                Refl -> case eraseActEThin th Zero sl2 (EVar x) of
                    Refl -> MkFundTermRes hk1 hk2 eq12 sr
fundTerm sig g _ w0 w th sl1 sl2 (EVar x) a (FTyVarR lk) _ cp =
    case closingPairLookup sig g w0 w th sl1 sl2 x (ERet a) cp lk of
        CHitRet _ _ hk1 hk2 _ _ eq12 sr ->
            case eraseActEThin th Zero sl1 (EVar x) of
                Refl -> case eraseActEThin th Zero sl2 (EVar x) of
                    Refl -> MkFundTermRes hk1 hk2 eq12 sr
fundTerm sig g mctx w0 w th sl1 sl2 (ELam tm mp a body) _ (FTyLam tbk fmp fa nsA frK nsR db fr) ok cp =
    case typeOfD sig (ETerm a : appendCtx g w0) body (fHasTypeToHasType db) of
        Is r ->
            let fw = closingPairWorld sig w0 cp
                cc = worldCoerCtx fw
                sub1 = toIrrelCloseSub (closingPairLeft cp)
                sub2 = toIrrelCloseSub (closingPairRight cp)
                fkArr = FKArr (tbkToModeLRestriction tbk) (FKMatch Unmatchable) fmp fa frK nsA nsR
                hkFull1 = closeSubKindType sig g w0 w th sl1 (TArr tm (TTm (EMatch Unmatchable)) mp (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) a (lowerTy r)) sub1 (fHasKindToHasKind fkArr)
                hkFull2 = closeSubKindType sig g w0 w th sl2 (TArr tm (TTm (EMatch Unmatchable)) mp (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) a (lowerTy r)) sub2 (fHasKindToHasKind fkArr)
                eqFull = lemmaKMasked sig g mctx w0 w th sl1 sl2 (TArr tm (TTm (EMatch Unmatchable)) mp (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) a (lowerTy r)) cc sub1 sub2 (cpModeToJoinMask sig g mctx w0 w th sl1 sl2 ok cp) fkArr
                a1 = actTyThin th Zero sl1 a
                a2 = actTyThin th Zero sl2 a
                hkA1 = closeSubKindType sig g w0 w th sl1 a sub1 (fHasKindToHasKind fa)
                hkA2 = closeSubKindType sig g w0 w th sl2 a sub2 (fHasKindToHasKind fa)
                eqA = lemmaKMasked sig g mctx w0 w th sl1 sl2 a cc sub1 sub2 (cpModeToJoinMask sig g mctx w0 w th sl1 sl2 ok cp) fa
                nsA1 = isSizeTyActThin sig g w0 w th Zero sl1 a sub1 nsA
                nsA2 = isSizeTyActThin sig g w0 w th Zero sl2 a sub2 nsA
                shA = tyShape a1
                r1 = actTyThin th Zero sl1 (lowerTy r)
                shR = tyShape r1
             in case actTyThinArrLifted th Zero sl1 tm (TTm (EMatch Unmatchable)) mp a (lowerTy r) of
                    Refl -> case actTyThinMatchFlag th Zero sl1 Unmatchable of
                        Refl -> case actUThinLam th Zero (eraseCloseSub sl1) (eraseE body) of
                            Refl -> case actUThinLam th Zero (eraseCloseSub sl2) (eraseE body) of
                                Refl ->
                                    let uLam1 = ULam (actUThin th (Succ Zero) (eraseCloseSub sl1) (eraseE body))
                                        uLam2 = ULam (actUThin th (Succ Zero) (eraseCloseSub sl2) (eraseE body))
                                     in MkFundTermRes
                                            hkFull1
                                            hkFull2
                                            eqFull
                                            ( MkSemRel
                                                (ShArr tm ShLeaf (tyShape (actTyThin th Zero sl1 mp)) shA shR)
                                                Refl
                                                ( SRArr
                                                    (MkReachesLam (actUThin th (Succ Zero) (eraseCloseSub sl1) (eraseE body)) StarRefl)
                                                    (MkReachesLam (actUThin th (Succ Zero) (eraseCloseSub sl2) (eraseE body)) StarRefl)
                                                    ( \w1 w2 ent ->
                                                        case castTrick2 sig shA w a1 a2 w1 w2 fw Refl nsA1 nsA2 hkA1 hkA2 eqA ent of
                                                            MkCastTrickRes wExt thExt e1Cast e2Cast wwExt era1 era2 erTerm ->
                                                                let th' = appendThin th thExt
                                                                    sl1' = shiftCloseSubThin thExt sl1
                                                                    sl2' = shiftCloseSubThin thExt sl2
                                                                    cp' = closingPairWk sig g w0 w wExt th thExt sl1 sl2 wwExt cp
                                                                    ok' = cpModeWk sig g mctx w0 w wExt th thExt sl1 sl2 wwExt ok
                                                                 in case liftThinNZero thExt of
                                                                        Refl -> case actTyThinWk th thExt Zero sl1 a of
                                                                            Refl -> case actTyThinWk th thExt Zero sl2 a of
                                                                                Refl -> case actEntryThinTerm th' Zero sl1' a of
                                                                                    Refl -> case actEntryThinTerm th' Zero sl2' a of
                                                                                        Refl ->
                                                                                            let cpExt = CPCons (ETerm a) cp' erTerm
                                                                                             in case tbkStatus tbk of
                                                                                                    Is stB ->
                                                                                                        let okExt = mkCPModeFromTBK sig tm a stB g mctx w0 wExt th' sl1' sl2' e1Cast e2Cast tbk erTerm ok'
                                                                                                         in case fundTerm sig (ETerm a : g) (stB : mctx) w0 wExt th' (MkCloseItem (RANom (CoRefl unitBody)) e1Cast : sl1') (MkCloseItem (RANom (CoRefl unitBody)) e2Cast : sl2') body r db okExt cpExt of
                                                                                                                MkFundTermRes _ _ _ srBody ->
                                                                                                                    case actTyThinLower th' (MkCloseItem (RANom (CoRefl unitBody)) e1Cast) sl1' r fr of
                                                                                                                        Refl -> case actTyThinWk th thExt Zero sl1 (lowerTy r) of
                                                                                                                            Refl ->
                                                                                                                                case actUThinWkErase th thExt Zero sl1 (ELam tm mp a body) of
                                                                                                                                    Refl -> case actUThinLam th' Zero (eraseCloseSub sl1') (eraseE body) of
                                                                                                                                        Refl -> case era1 of
                                                                                                                                            Refl -> case eraseActEThin th Zero sl1 (ELam tm mp a body) of
                                                                                                                                                Refl ->
                                                                                                                                                    let cuLam1 = coerCtxClosedTy sig w (actEThin th Zero sl1 (ELam tm mp a body)) cc (closeSubTy sig g w0 w th sl1 (ELam tm mp a body) (closingPairLeft cp) (fHasTypeToHasType (FTyLam tbk fmp fa nsA frK nsR db fr)))
                                                                                                                                                     in case shiftUThinClosed thExt uLam1 cuLam1 of
                                                                                                                                                            Refl -> case actUThinWkErase th thExt Zero sl2 (ELam tm mp a body) of
                                                                                                                                                                Refl -> case actUThinLam th' Zero (eraseCloseSub sl2') (eraseE body) of
                                                                                                                                                                    Refl -> case era2 of
                                                                                                                                                                        Refl -> case eraseActEThin th Zero sl2 (ELam tm mp a body) of
                                                                                                                                                                            Refl ->
                                                                                                                                                                                let cuLam2 = coerCtxClosedTy sig w (actEThin th Zero sl2 (ELam tm mp a body)) cc (closeSubTy sig g w0 w th sl2 (ELam tm mp a body) (closingPairRight cp) (fHasTypeToHasType (FTyLam tbk fmp fa nsA frK nsR db fr)))
                                                                                                                                                                                 in case shiftUThinClosed thExt uLam2 cuLam2 of
                                                                                                                                                                                        Refl ->
                                                                                                                                                                                            let red1 = parNomStarBeta (actUThin th' (Succ Zero) (eraseCloseSub sl1') (eraseE body)) w1
                                                                                                                                                                                                red2 = parNomStarBeta (actUThin th' (Succ Zero) (eraseCloseSub sl2') (eraseE body)) w2
                                                                                                                                                                                                srExp =
                                                                                                                                                                                                    semRelExpandBoth
                                                                                                                                                                                                        sig
                                                                                                                                                                                                        wExt
                                                                                                                                                                                                        (shiftTyThin thExt r1)
                                                                                                                                                                                                        (UApp uLam1 w1)
                                                                                                                                                                                                        (actUThin th' Zero (eraseCloseSub (MkCloseItem (RANom (CoRefl unitBody)) e1Cast : sl1')) (eraseE body))
                                                                                                                                                                                                        (UApp uLam2 w2)
                                                                                                                                                                                                        (actUThin th' Zero (eraseCloseSub (MkCloseItem (RANom (CoRefl unitBody)) e2Cast : sl2')) (eraseE body))
                                                                                                                                                                                                        red1
                                                                                                                                                                                                        red2
                                                                                                                                                                                                        srBody
                                                                                                                                                                                             in case semRelStrengthenWk sig w wExt thExt r1 (UApp uLam1 w1) (UApp uLam2 w2) fw wwExt srExp of
                                                                                                                                                                                                    MkSemRel _ Refl srRes -> srRes
                                                    )
                                                )
                                            )
fundTerm sig g mctx w0 w th sl1 sl2 (ELamR tm vis mp (TCon d) body) (TPi _ _ _ _ b) (FTyLamR eqPi decl fmp kd fb db) ok cp =
    let fw = closingPairWorld sig w0 cp
        cc = worldCoerCtx fw
        sub1 = toIrrelCloseSub (closingPairLeft cp)
        sub2 = toIrrelCloseSub (closingPairRight cp)
        fkPi = FKPi eqPi decl kd fmp fb
        hkFull1 = closeSubKindType sig g w0 w th sl1 (TPi tm vis mp (TCon d) b) sub1 (fHasKindToHasKind fkPi)
        hkFull2 = closeSubKindType sig g w0 w th sl2 (TPi tm vis mp (TCon d) b) sub2 (fHasKindToHasKind fkPi)
        eqFull = lemmaKMasked sig g mctx w0 w th sl1 sl2 (TPi tm vis mp (TCon d) b) cc sub1 sub2 (cpModeToJoinMask sig g mctx w0 w th sl1 sl2 ok cp) fkPi
        b1 = actTyThin th (Succ Zero) sl1 b
        shB = tyShape b1
     in case actTyThinPi th Zero sl1 tm vis mp (TCon d) b of
            Refl -> case actTyThinCon th Zero sl1 d of
                Refl -> case actUThinLam th Zero (eraseCloseSub sl1) (eraseE body) of
                    Refl -> case actUThinLam th Zero (eraseCloseSub sl2) (eraseE body) of
                        Refl ->
                            let uLam1 = ULam (actUThin th (Succ Zero) (eraseCloseSub sl1) (eraseE body))
                                uLam2 = ULam (actUThin th (Succ Zero) (eraseCloseSub sl2) (eraseE body))
                                hkD = groundDeclKindLocal decl :: HasKind sig w (TCon d) KType
                             in MkFundTermRes
                                    hkFull1
                                    hkFull2
                                    eqFull
                                    ( MkSemRel
                                        (ShPi tm (retClass vis) (tyShape (actTyThin th Zero sl1 mp)) (ShCon d) shB)
                                        Refl
                                        ( SRPi
                                            decl
                                            (MkReachesLam (actUThin th (Succ Zero) (eraseCloseSub sl1) (eraseE body)) StarRefl)
                                            (MkReachesLam (actUThin th (Succ Zero) (eraseCloseSub sl2) (eraseE body)) StarRefl)
                                            ( \w1 w2 _ arg val r1 r2 ->
                                                let dArg = groundValueInWorld sig w d arg fw decl val
                                                    erArg = ERelRet (TCon d) (TCon d) arg arg Refl Refl hkD hkD dArg dArg (tyEqRefl sig w (TCon d)) (MkSemRel (ShCon d) Refl (SRGround (GroundSettlement arg decl val StarRefl StarRefl)))
                                                 in case actEntryThinRet th Zero sl1 (TCon d) of
                                                        Refl -> case actEntryThinRet th Zero sl2 (TCon d) of
                                                            Refl -> case actTyThinCon th Zero sl1 d of
                                                                Refl -> case actTyThinCon th Zero sl2 d of
                                                                    Refl ->
                                                                        let cpExt = CPCons (ERet (TCon d)) cp erArg
                                                                         in case fundTerm sig (ERet (TCon d) : g) (modeOfGround tm : mctx) w0 w th (MkCloseItem (RANom (CoRefl unitBody)) arg : sl1) (MkCloseItem (RANom (CoRefl unitBody)) arg : sl2) body b db (CPModeGroundRet decl Refl ok) cpExt of
                                                                                MkFundTermRes _ _ _ srBody ->
                                                                                    let red1 = starTrans (parNomStarAppRight uLam1 r1) (parNomStarBeta @sig (actUThin th (Succ Zero) (eraseCloseSub sl1) (eraseE body)) (eraseE arg))
                                                                                        red2 = starTrans (parNomStarAppRight uLam2 r2) (parNomStarBeta @sig (actUThin th (Succ Zero) (eraseCloseSub sl2) (eraseE body)) (eraseE arg))
                                                                                     in case actTyThinConsInstTm th arg sl1 b of
                                                                                            Refl -> case tyShapeInstTmGround b1 arg val of
                                                                                                Refl ->
                                                                                                    case semRelExpandBoth sig w (instTm b1 arg) (UApp uLam1 w1) (actUThin th Zero (eraseCloseSub (MkCloseItem (RANom (CoRefl unitBody)) arg : sl1)) (eraseE body)) (UApp uLam2 w2) (actUThin th Zero (eraseCloseSub (MkCloseItem (RANom (CoRefl unitBody)) arg : sl2)) (eraseE body)) red1 red2 srBody of
                                                                                                        MkSemRel _ Refl srRes -> srRes
                                            )
                                        )
                                    )
fundTerm sig g mctx w0 w th sl1 sl2 (EApp f arg) b (FTyApp df de _) ok cp =
    case typeOfD sig (appendCtx g w0) f (fHasTypeToHasType df) of
        Is (TArr tm mf mp _ _ a _) ->
            case fundTerm sig g mctx w0 w th sl1 sl2 f (TArr tm mf mp (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) a b) df ok cp of
                MkFundTermRes hkF1 hkF2 eqF srF ->
                    case fundTerm sig g mctx w0 w th sl1 sl2 arg a de ok cp of
                        MkFundTermRes hkA1 hkA2 eqA srE ->
                            let fw = closingPairWorld sig w0 cp
                                cc = worldCoerCtx fw
                                e1 = actEThin th Zero sl1 arg
                                e2 = actEThin th Zero sl2 arg
                                de1 = closeSubTy sig g w0 w th sl1 arg (closingPairLeft cp) (fHasTypeToHasType de)
                                de2 = closeSubTy sig g w0 w th sl2 arg (closingPairRight cp) (fHasTypeToHasType de)
                                a1 = actTyThin th Zero sl1 a
                                a2 = actTyThin th Zero sl2 a
                                b1 = actTyThin th Zero sl1 b
                             in case actTyThinArrLifted th Zero sl1 tm mf mp a b of
                                    Refl -> case actTyThinArrLifted th Zero sl2 tm mf mp a b of
                                        Refl -> case eqF of
                                            MkTyEq _ Refl Refl (TEqArr _ _ _ eqB) -> case srF of
                                                MkSemRel _ Refl (SRArr _ _ fBody) -> case srE of
                                                    MkSemRel _ Refl srEAt ->
                                                        case eraseActEThin th Zero sl1 arg of
                                                            Refl -> case eraseActEThin th Zero sl2 arg of
                                                                Refl ->
                                                                    let srRes =
                                                                            fBody
                                                                                (eraseE e1)
                                                                                (eraseE e2)
                                                                                ( MkEnt
                                                                                    (MkEntWitness @sig w [] e1 a1 WWId hkA1 de1 (semRelNotSize a1 srE) (tyEqRefl sig w a1) Refl)
                                                                                    (MkEntWitness @sig w [] e2 a2 WWId hkA2 de2 (tyEqNotSize a1 a2 eqA srE) (tyEqSym sig w a1 a2 cc eqA) Refl)
                                                                                    srEAt
                                                                                )
                                                                     in case hkF1 of
                                                                            KArr _ _ _ _ _ hkB1 -> case hkF2 of
                                                                                KArr _ _ _ _ _ hkB2 ->
                                                                                    case actUThinApp th Zero (eraseCloseSub sl1) (eraseE f) (eraseE arg) of
                                                                                        Refl -> case actUThinApp th Zero (eraseCloseSub sl2) (eraseE f) (eraseE arg) of
                                                                                            Refl -> MkFundTermRes hkB1 hkB2 (MkTyEq (tyShape b1) Refl Refl eqB) (MkSemRel (tyShape b1) Refl srRes)
fundTerm sig g mctx w0 w th sl1 sl2 (EApp (ELam _ _ a body) arg) _ (FTyAppBeta _ lbk _ _ nsA de _ db fr _) ok cp =
    case fundTerm sig g mctx w0 w th sl1 sl2 arg a de ok cp of
        MkFundTermRes hkA1 hkA2 eqA srE ->
            let e1 = actEThin th Zero sl1 arg
                e2 = actEThin th Zero sl2 arg
                de1 = closeSubTy sig g w0 w th sl1 arg (closingPairLeft cp) (fHasTypeToHasType de)
                de2 = closeSubTy sig g w0 w th sl2 arg (closingPairRight cp) (fHasTypeToHasType de)
             in case eraseActEThin th Zero sl1 arg of
                    Refl -> case eraseActEThin th Zero sl2 arg of
                        Refl -> case actEntryThinTerm th Zero sl1 a of
                            Refl -> case actEntryThinTerm th Zero sl2 a of
                                Refl ->
                                    let erArg = ERelTerm (actTyThin th Zero sl1 a) (actTyThin th Zero sl2 a) e1 e2 (isSizeTyActThin sig g w0 w th Zero sl1 a (toIrrelCloseSub (closingPairLeft cp)) nsA) (isSizeTyActThin sig g w0 w th Zero sl2 a (toIrrelCloseSub (closingPairRight cp)) nsA) hkA1 hkA2 de1 de2 eqA srE
                                        cpExt = CPCons (ETerm a) cp erArg
                                     in case lbkStatus (appendModeCtx mctx (coerModeCtx w0)) arg lbk of
                                            Is stB ->
                                                let okExt = mkCPModeFromLBK sig (appendModeCtx mctx (coerModeCtx w0)) arg a stB g mctx w0 w th sl1 sl2 e1 e2 lbk erArg ok
                                                 in case typeOfD sig (ETerm a : appendCtx g w0) body (fHasTypeToHasType db) of
                                                        Is r ->
                                                            case fundTerm sig (ETerm a : g) (stB : mctx) w0 w th (MkCloseItem (RANom (CoRefl unitBody)) e1 : sl1) (MkCloseItem (RANom (CoRefl unitBody)) e2 : sl2) body r db okExt cpExt of
                                                                MkFundTermRes hkR1 hkR2 eqR srB ->
                                                                    case actTyThinLower th (MkCloseItem (RANom (CoRefl unitBody)) e1) sl1 r fr of
                                                                        Refl -> case actTyThinLower th (MkCloseItem (RANom (CoRefl unitBody)) e2) sl2 r fr of
                                                                            Refl -> case actUThinApp th Zero (eraseCloseSub sl1) (ULam (eraseE body)) (eraseE arg) of
                                                                                Refl -> case actUThinApp th Zero (eraseCloseSub sl2) (ULam (eraseE body)) (eraseE arg) of
                                                                                    Refl -> case actUThinLam th Zero (eraseCloseSub sl1) (eraseE body) of
                                                                                        Refl -> case actUThinLam th Zero (eraseCloseSub sl2) (eraseE body) of
                                                                                            Refl ->
                                                                                                let red1 = parNomStarBeta @sig (actUThin th (Succ Zero) (eraseCloseSub sl1) (eraseE body)) (eraseE e1)
                                                                                                    red2 = parNomStarBeta @sig (actUThin th (Succ Zero) (eraseCloseSub sl2) (eraseE body)) (eraseE e2)
                                                                                                 in MkFundTermRes
                                                                                                        hkR1
                                                                                                        hkR2
                                                                                                        eqR
                                                                                                        (semRelExpandBoth sig w (actTyThin th Zero sl1 (lowerTy r)) (UApp (ULam (actUThin th (Succ Zero) (eraseCloseSub sl1) (eraseE body))) (eraseE e1)) (actUThin th Zero (eraseCloseSub (MkCloseItem (RANom (CoRefl unitBody)) e1 : sl1)) (eraseE body)) (UApp (ULam (actUThin th (Succ Zero) (eraseCloseSub sl2) (eraseE body))) (eraseE e2)) (actUThin th Zero (eraseCloseSub (MkCloseItem (RANom (CoRefl unitBody)) e2 : sl2)) (eraseE body)) red1 red2 srB)
fundTerm sig g mctx w0 w th sl1 sl2 (EApp f arg) _ (FTyAppR decl df de _ fb) ok cp =
    case typeOfD sig (appendCtx g w0) f (fHasTypeToHasType df) of
        Is (TPi tm vis mp (TCon d) b) ->
            case fundTerm sig g mctx w0 w th sl1 sl2 f (TPi tm vis mp (TCon d) b) df ok cp of
                MkFundTermRes _ _ _ srF ->
                    case fundTerm sig g mctx w0 w th sl1 sl2 arg (TCon d) de ok cp of
                        MkFundTermRes hkD1 hkD2 _ srE ->
                            let fw = closingPairWorld sig w0 cp
                                cc = worldCoerCtx fw
                                sub1 = toIrrelCloseSub (closingPairLeft cp)
                                sub2 = toIrrelCloseSub (closingPairRight cp)
                                e1 = actEThin th Zero sl1 arg
                                e2 = actEThin th Zero sl2 arg
                                de1 = closeSubTy sig g w0 w th sl1 arg (closingPairLeft cp) (fHasTypeToHasType de)
                                de2 = closeSubTy sig g w0 w th sl2 arg (closingPairRight cp) (fHasTypeToHasType de)
                             in case actTyThinPi th Zero sl1 tm vis mp (TCon d) b of
                                    Refl -> case actTyThinCon th Zero sl1 d of
                                        Refl -> case actTyThinCon th Zero sl2 d of
                                            Refl -> case actEntryThinRet th Zero sl1 (TCon d) of
                                                Refl -> case actEntryThinRet th Zero sl2 (TCon d) of
                                                    Refl -> case rdepModeOfGround tm of
                                                        Refl -> case srF of
                                                            MkSemRel _ Refl (SRPi declF _ _ fBody) ->
                                                                case groundDeclUnique decl declF of
                                                                    Refl -> case srE of
                                                                        MkSemRel _ Refl srEAt@(SRGround (GroundSettlement valE declE val r1 r2)) ->
                                                                            case groundDeclUnique decl declE of
                                                                                Refl -> case eraseActEThin th Zero sl1 arg of
                                                                                    Refl -> case eraseActEThin th Zero sl2 arg of
                                                                                        Refl ->
                                                                                            let srAtVal =
                                                                                                    fBody
                                                                                                        (eraseE e1)
                                                                                                        (eraseE e2)
                                                                                                        ( MkEnt
                                                                                                            (MkEntWitness w [] e1 (TCon d) WWId hkD1 de1 Refl (tyEqRefl sig w (TCon d)) Refl)
                                                                                                            (MkEntWitness w [] e2 (TCon d) WWId hkD2 de2 Refl (tyEqRefl sig w (TCon d)) Refl)
                                                                                                            srEAt
                                                                                                        )
                                                                                                        valE
                                                                                                        val
                                                                                                        r1
                                                                                                        r2
                                                                                                b1 = actTyThin th (Succ Zero) sl1 b
                                                                                                dVal = groundValueInWorld sig w d valE fw decl val
                                                                                                subVal = CSCons (Is (ERet (TCon d))) sub1 (CHRet (Is valE) Refl (toIrrel dVal))
                                                                                                subE1 = CSCons (Is (ERet (TCon d))) sub1 (CHRet (Is e1) Refl (toIrrel de1))
                                                                                                subE2 = CSCons (Is (ERet (TCon d))) sub2 (CHRet (Is e2) Refl (toIrrel de2))
                                                                                                hkVal = closeSubKindType sig (ERet (TCon d) : g) w0 w th (MkCloseItem (RANom (CoRefl unitBody)) valE : sl1) b subVal (fHasKindToHasKind fb)
                                                                                                hkRes1 = closeSubKindType sig (ERet (TCon d) : g) w0 w th (MkCloseItem (RANom (CoRefl unitBody)) e1 : sl1) b subE1 (fHasKindToHasKind fb)
                                                                                                hkRes2 = closeSubKindType sig (ERet (TCon d) : g) w0 w th (MkCloseItem (RANom (CoRefl unitBody)) e2 : sl2) b subE2 (fHasKindToHasKind fb)
                                                                                                jVE = JAMTrue (MkJoin StarRefl r1) (cpModeLeftJoinMask sig g mctx w0 w th sl1 sl2 ok cp)
                                                                                                eqValToE1 = lemmaKMasked sig (ERet (TCon d) : g) (modeOfGround tm : mctx) w0 w th (MkCloseItem (RANom (CoRefl unitBody)) valE : sl1) (MkCloseItem (RANom (CoRefl unitBody)) e1 : sl1) b cc subVal subE1 jVE fb
                                                                                                jEE = JAMTrue (MkJoin r1 r2) (cpModeToJoinMask sig g mctx w0 w th sl1 sl2 ok cp)
                                                                                                eqE1ToE2 = lemmaKMasked sig (ERet (TCon d) : g) (modeOfGround tm : mctx) w0 w th (MkCloseItem (RANom (CoRefl unitBody)) e1 : sl1) (MkCloseItem (RANom (CoRefl unitBody)) e2 : sl2) b cc subE1 subE2 jEE fb
                                                                                             in case actTyThinInstTm th sl1 b arg of
                                                                                                    Refl -> case actTyThinInstTm th sl2 b arg of
                                                                                                        Refl -> case actTyThinConsInstTm th valE sl1 b of
                                                                                                            Refl -> case actTyThinConsInstTm th e1 sl1 b of
                                                                                                                Refl -> case actTyThinConsInstTm th e2 sl2 b of
                                                                                                                    Refl -> case tyShapeInstTmGround b1 valE val of
                                                                                                                        Refl -> case actUThinApp th Zero (eraseCloseSub sl1) (eraseE f) (eraseE arg) of
                                                                                                                            Refl -> case actUThinApp th Zero (eraseCloseSub sl2) (eraseE f) (eraseE arg) of
                                                                                                                                Refl ->
                                                                                                                                    MkFundTermRes
                                                                                                                                        hkRes1
                                                                                                                                        hkRes2
                                                                                                                                        eqE1ToE2
                                                                                                                                        (semRelIndexInv sig w (instTm b1 valE) (instTm b1 e1) (UApp (actUThin th Zero (eraseCloseSub sl1) (eraseE f)) (eraseE e1)) (UApp (actUThin th Zero (eraseCloseSub sl2) (eraseE f)) (eraseE e2)) fw eqValToE1 hkVal hkRes1 (MkSemRel (tyShape b1) Refl srAtVal))
fundTerm sig g mctx w0 w th sl1 sl2 (ECoLam l r body) (TCoArr k1 k2 _ _ b) (FTyCoLam fk1 fk2 fl fr fb nv db) ok cp =
    let fw = closingPairWorld sig w0 cp
        cc = worldCoerCtx fw
        sub1 = toIrrelCloseSub (closingPairLeft cp)
        sub2 = toIrrelCloseSub (closingPairRight cp)
        fkCA = FKCoArr fk1 fk2 fl fr fb nv
        hkFull1 = closeSubKindType sig g w0 w th sl1 (TCoArr k1 k2 l r b) sub1 (fHasKindToHasKind fkCA)
        hkFull2 = closeSubKindType sig g w0 w th sl2 (TCoArr k1 k2 l r b) sub2 (fHasKindToHasKind fkCA)
        eqFull = lemmaKMasked sig g mctx w0 w th sl1 sl2 (TCoArr k1 k2 l r b) cc sub1 sub2 (cpModeToJoinMask sig g mctx w0 w th sl1 sl2 ok cp) fkCA
        eqL = lemmaKMasked sig g mctx w0 w th sl1 sl2 l cc sub1 sub2 (cpModeToJoinMask sig g mctx w0 w th sl1 sl2 ok cp) fl
        eqR = lemmaKMasked sig g mctx w0 w th sl1 sl2 r cc sub1 sub2 (cpModeToJoinMask sig g mctx w0 w th sl1 sl2 ok cp) fr
        hkL2 = closeSubKind sig g w0 w th sl2 l sub2 (fHasKindToHasKind fl)
        hkR2 = closeSubKind sig g w0 w th sl2 r sub2 (fHasKindToHasKind fr)
     in case actTyThinCoArr th Zero sl1 k1 k2 l r b of
            Refl -> case actTyThinCoArr th Zero sl2 k1 k2 l r b of
                Refl -> case actUThinLam th Zero (eraseCloseSub sl1) (eraseE body) of
                    Refl -> case actUThinLam th Zero (eraseCloseSub sl2) (eraseE body) of
                        Refl -> case hkFull1 of
                            KCoArr _ _ hl1 hr1 hb1 ->
                                let nvB1 = coerNoVarKindTop sig hb1
                                    uLam1 = ULam (actUThin th (Succ Zero) (eraseCloseSub sl1) (eraseE body))
                                    uLam2 = ULam (actUThin th (Succ Zero) (eraseCloseSub sl2) (eraseE body))
                                    nvBody = coerNoVarTyTop sig (fHasTypeToHasType db)
                                 in MkFundTermRes
                                        hkFull1
                                        hkFull2
                                        eqFull
                                        ( MkSemRel
                                            (ShCoArr (tyShape (actTyThin th Zero sl1 l)) (tyShape (actTyThin th Zero sl1 r)) (tyShape (actTyThin th (Succ Zero) sl1 b)))
                                            Refl
                                            ( SRCoArr
                                                nvB1
                                                (MkReachesLam (actUThin th (Succ Zero) (eraseCloseSub sl1) (eraseE body)) StarRefl)
                                                (MkReachesLam (actUThin th (Succ Zero) (eraseCloseSub sl2) (eraseE body)) StarRefl)
                                                ( \ww eqLR' c1 dc1 z _ ->
                                                    case worldWkThin ww of
                                                        Is th' ->
                                                            case worldWkTargetCtx w ww of
                                                                Is w' ->
                                                                    let fw' = worldWkTarget sig w fw ww
                                                                        cc' = worldCoerCtx fw'
                                                                        wk' = worldWkToCoerWk ww
                                                                        eqL' = tyEqWk sig w w' th' (actTyThin th Zero sl1 l) (actTyThin th Zero sl2 l) cc wk' eqL
                                                                        eqR' = tyEqWk sig w w' th' (actTyThin th Zero sl1 r) (actTyThin th Zero sl2 r) cc wk' eqR
                                                                        eqL2R2' = tyEqTrans sig w' (shiftTyThin th' (actTyThin th Zero sl2 l)) (shiftTyThin th' (actTyThin th Zero sl1 l)) (shiftTyThin th' (actTyThin th Zero sl2 r)) cc' (tyEqSym sig w' (shiftTyThin th' (actTyThin th Zero sl1 l)) (shiftTyThin th' (actTyThin th Zero sl2 l)) cc' eqL') (tyEqTrans sig w' (shiftTyThin th' (actTyThin th Zero sl1 l)) (shiftTyThin th' (actTyThin th Zero sl1 r)) (shiftTyThin th' (actTyThin th Zero sl2 r)) cc' eqLR' eqR')
                                                                        hl1' = coerWkKind sig w (actTyThin th Zero sl1 l) wk' hl1
                                                                        hr1' = coerWkKind sig w (actTyThin th Zero sl1 r) wk' hr1
                                                                        hl2' = coerWkKind sig w (actTyThin th Zero sl2 l) wk' hkL2
                                                                        hr2' = coerWkKind sig w (actTyThin th Zero sl2 r) wk' hkR2
                                                                        we2 = NomEntry hl2' hr2'
                                                                        wwTop = worldWkTop (shiftTyThin th' (actTyThin th Zero sl2 l)) (shiftTyThin th' (actTyThin th Zero sl2 r)) w' we2 eqL2R2'
                                                                        wkTop = worldWkToCoerWk wwTop
                                                                        wwAll = worldWkComp ww wwTop
                                                                        cpFull = closingPairWk sig g w0 w (ECoer (shiftTyThin th' (actTyThin th Zero sl2 l)) (shiftTyThin th' (actTyThin th Zero sl2 r)) : w') th (appendThin th' [Zero]) sl1 sl2 wwAll cp
                                                                        okFull = cpModeWk sig g mctx w0 w (ECoer (shiftTyThin th' (actTyThin th Zero sl2 l)) (shiftTyThin th' (actTyThin th Zero sl2 r)) : w') th (appendThin th' [Zero]) sl1 sl2 wwAll ok
                                                                        dc1'' = coerWkCo sig w' c1 wkTop dc1
                                                                        hl1'' = coerWkKind sig w' (shiftTyThin th' (actTyThin th Zero sl1 l)) wkTop hl1'
                                                                        hr1'' = coerWkKind sig w' (shiftTyThin th' (actTyThin th Zero sl1 r)) wkTop hr1'
                                                                        hl2'' = coerWkKind sig w' (shiftTyThin th' (actTyThin th Zero sl2 l)) wkTop hl2'
                                                                        hr2'' = coerWkKind sig w' (shiftTyThin th' (actTyThin th Zero sl2 r)) wkTop hr2'
                                                                        eqL'' = tyEqWk sig w' (ECoer (shiftTyThin th' (actTyThin th Zero sl2 l)) (shiftTyThin th' (actTyThin th Zero sl2 r)) : w') [Zero] (shiftTyThin th' (actTyThin th Zero sl1 l)) (shiftTyThin th' (actTyThin th Zero sl2 l)) cc' wkTop eqL'
                                                                        eqR'' = tyEqWk sig w' (ECoer (shiftTyThin th' (actTyThin th Zero sl2 l)) (shiftTyThin th' (actTyThin th Zero sl2 r)) : w') [Zero] (shiftTyThin th' (actTyThin th Zero sl1 r)) (shiftTyThin th' (actTyThin th Zero sl2 r)) cc' wkTop eqR'
                                                                        eqLR'' = tyEqWk sig w' (ECoer (shiftTyThin th' (actTyThin th Zero sl2 l)) (shiftTyThin th' (actTyThin th Zero sl2 r)) : w') [Zero] (shiftTyThin th' (actTyThin th Zero sl1 l)) (shiftTyThin th' (actTyThin th Zero sl1 r)) cc' wkTop eqLR'
                                                                     in case liftThinNZero (appendThin th' [Zero]) of
                                                                            Refl -> case shiftTyThinAppendOne th' Zero (actTyThin th Zero sl1 l) of
                                                                                Refl -> case shiftTyThinAppendOne th' Zero (actTyThin th Zero sl1 r) of
                                                                                    Refl -> case shiftTyThinAppendOne th' Zero (actTyThin th Zero sl2 l) of
                                                                                        Refl -> case shiftTyThinAppendOne th' Zero (actTyThin th Zero sl2 r) of
                                                                                            Refl -> case actTyThinWk th (appendThin th' [Zero]) Zero sl1 l of
                                                                                                Refl -> case actTyThinWk th (appendThin th' [Zero]) Zero sl1 r of
                                                                                                    Refl -> case actTyThinWk th (appendThin th' [Zero]) Zero sl2 l of
                                                                                                        Refl -> case actTyThinWk th (appendThin th' [Zero]) Zero sl2 r of
                                                                                                            Refl -> case actEntryThinCoer (appendThin th (appendThin th' [Zero])) Zero (shiftCloseSubThin (appendThin th' [Zero]) sl1) l r of
                                                                                                                Refl -> case actEntryThinCoer (appendThin th (appendThin th' [Zero])) Zero (shiftCloseSubThin (appendThin th' [Zero]) sl2) l r of
                                                                                                                    Refl ->
                                                                                                                        let erCo = ERelCoer (shiftTy Zero (shiftTyThin th' (actTyThin th Zero sl1 l))) (shiftTy Zero (shiftTyThin th' (actTyThin th Zero sl1 r))) (shiftTy Zero (shiftTyThin th' (actTyThin th Zero sl2 l))) (shiftTy Zero (shiftTyThin th' (actTyThin th Zero sl2 r))) (shiftCo Zero c1) (CoVar Zero) hl1'' hr1'' hl2'' hr2'' dc1'' (CVar EHere) eqL'' eqR'' eqLR''
                                                                                                                            cpExt = CPCons (ECoer l r) cpFull erCo
                                                                                                                            okExt = CPModeCoer okFull
                                                                                                                         in case fundTerm sig (ECoer l r : g) (VSCoer : mctx) w0 (ECoer (shiftTyThin th' (actTyThin th Zero sl2 l)) (shiftTyThin th' (actTyThin th Zero sl2 r)) : w') (appendThin th (appendThin th' [Zero])) (MkCloseItem (RANom (shiftCo Zero c1)) (ETy unitBody) : shiftCloseSubThin (appendThin th' [Zero]) sl1) (MkCloseItem (RANom (CoVar Zero)) (ETy unitBody) : shiftCloseSubThin (appendThin th' [Zero]) sl2) body b db okExt cpExt of
                                                                                                                                MkFundTermRes _ _ _ srBody ->
                                                                                                                                    let nvAct1 = noVarActUThinAbove Zero (Succ Zero) (appendThin th (appendThin th' [Zero])) (eraseCloseSub (shiftCloseSubThin (appendThin th' [Zero]) sl1)) (eraseE body) (LESucc LEZero) nvBody
                                                                                                                                        nvAct2 = noVarActUThinAbove Zero (Succ Zero) (appendThin th (appendThin th' [Zero])) (eraseCloseSub (shiftCloseSubThin (appendThin th' [Zero]) sl2)) (eraseE body) (LESucc LEZero) nvBody
                                                                                                                                     in case eraseActEThin th Zero sl1 (ECoLam l r body) of
                                                                                                                                            Refl -> case eraseActEThin th Zero sl2 (ECoLam l r body) of
                                                                                                                                                Refl ->
                                                                                                                                                    let cuLam1 = coerCtxClosedTy sig w (actEThin th Zero sl1 (ECoLam l r body)) cc (closeSubTy sig g w0 w th sl1 (ECoLam l r body) (closingPairLeft cp) (fHasTypeToHasType (FTyCoLam fk1 fk2 fl fr fb nv db)))
                                                                                                                                                        cuLam2 = coerCtxClosedTy sig w (actEThin th Zero sl2 (ECoLam l r body)) cc (closeSubTy sig g w0 w th sl2 (ECoLam l r body) (closingPairRight cp) (fHasTypeToHasType (FTyCoLam fk1 fk2 fl fr fb nv db)))
                                                                                                                                                     in case actUThinWkErase th (appendThin th' [Zero]) Zero sl1 (ECoLam l r body) of
                                                                                                                                                            Refl -> case actUThinLam (appendThin th (appendThin th' [Zero])) Zero (eraseCloseSub (shiftCloseSubThin (appendThin th' [Zero]) sl1)) (eraseE body) of
                                                                                                                                                                Refl -> case shiftUThinClosed (appendThin th' [Zero]) uLam1 cuLam1 of
                                                                                                                                                                    Refl -> case substUNoVarAny Zero z UBulletU (actUThin (appendThin th (appendThin th' [Zero])) (Succ Zero) (eraseCloseSub (shiftCloseSubThin (appendThin th' [Zero]) sl1)) (eraseE body)) nvAct1 of
                                                                                                                                                                        Refl -> case actUThinWkErase th (appendThin th' [Zero]) Zero sl2 (ECoLam l r body) of
                                                                                                                                                                            Refl -> case actUThinLam (appendThin th (appendThin th' [Zero])) Zero (eraseCloseSub (shiftCloseSubThin (appendThin th' [Zero]) sl2)) (eraseE body) of
                                                                                                                                                                                Refl -> case shiftUThinClosed (appendThin th' [Zero]) uLam2 cuLam2 of
                                                                                                                                                                                    Refl -> case substUNoVarAny Zero z UBulletU (actUThin (appendThin th (appendThin th' [Zero])) (Succ Zero) (eraseCloseSub (shiftCloseSubThin (appendThin th' [Zero]) sl2)) (eraseE body)) nvAct2 of
                                                                                                                                                                                        Refl ->
                                                                                                                                                                                            let red1 = parNomStarBeta @sig (actUThin (appendThin th (appendThin th' [Zero])) (Succ Zero) (eraseCloseSub (shiftCloseSubThin (appendThin th' [Zero]) sl1)) (eraseE body)) z
                                                                                                                                                                                                red2 = parNomStarBeta @sig (actUThin (appendThin th (appendThin th' [Zero])) (Succ Zero) (eraseCloseSub (shiftCloseSubThin (appendThin th' [Zero]) sl2)) (eraseE body)) z
                                                                                                                                                                                             in case actTyThinConsInstCo (appendThin th (appendThin th' [Zero])) (shiftCo Zero c1) (shiftCloseSubThin (appendThin th' [Zero]) sl1) b of
                                                                                                                                                                                                    Refl -> case actTyThinWk th (appendThin th' [Zero]) (Succ Zero) sl1 b of
                                                                                                                                                                                                        Refl -> case liftThinNSucc Zero (appendThin th' [Zero]) of
                                                                                                                                                                                                            Refl -> case liftThinAppendLocal th' [Zero] of
                                                                                                                                                                                                                Refl -> case shiftTyThinAppendOne (liftThin th') (Succ Zero) (actTyThin th (Succ Zero) sl1 b) of
                                                                                                                                                                                                                    Refl -> case shiftTyInstCoZero (shiftTyThin (liftThin th') (actTyThin th (Succ Zero) sl1 b)) c1 of
                                                                                                                                                                                                                        Refl ->
                                                                                                                                                                                                                            let srExp =
                                                                                                                                                                                                                                    semRelExpandBoth
                                                                                                                                                                                                                                        sig
                                                                                                                                                                                                                                        (ECoer (shiftTyThin th' (actTyThin th Zero sl2 l)) (shiftTyThin th' (actTyThin th Zero sl2 r)) : w')
                                                                                                                                                                                                                                        (shiftTy Zero (instCo (shiftTyThin (liftThin th') (actTyThin th (Succ Zero) sl1 b)) c1))
                                                                                                                                                                                                                                        (UApp uLam1 z)
                                                                                                                                                                                                                                        (actUThin (appendThin th (appendThin th' [Zero])) Zero (eraseCloseSub (MkCloseItem (RANom (shiftCo Zero c1)) (ETy unitBody) : shiftCloseSubThin (appendThin th' [Zero]) sl1)) (eraseE body))
                                                                                                                                                                                                                                        (UApp uLam2 z)
                                                                                                                                                                                                                                        (actUThin (appendThin th (appendThin th' [Zero])) Zero (eraseCloseSub (MkCloseItem (RANom (CoVar Zero)) (ETy unitBody) : shiftCloseSubThin (appendThin th' [Zero]) sl2)) (eraseE body))
                                                                                                                                                                                                                                        red1
                                                                                                                                                                                                                                        red2
                                                                                                                                                                                                                                        srBody
                                                                                                                                                                                                                             in case semRelStrengthenTop sig w' (shiftTyThin th' (actTyThin th Zero sl2 l)) (shiftTyThin th' (actTyThin th Zero sl2 r)) (instCo (shiftTyThin (liftThin th') (actTyThin th (Succ Zero) sl1 b)) c1) (UApp uLam1 z) (UApp uLam2 z) fw' we2 eqL2R2' srExp of
                                                                                                                                                                                                                                    MkSemRel _ eqShRes srRes ->
                                                                                                                                                                                                                                        case eqShRes of
                                                                                                                                                                                                                                            Refl -> case tyShapeInstCo (shiftTyThin (liftThin th') (actTyThin th (Succ Zero) sl1 b)) c1 (noVarZeroLiftThin th' (actTyThin th (Succ Zero) sl1 b) nvB1) of
                                                                                                                                                                                                                                                Refl -> case tyShapeShiftThin (liftThin th') (actTyThin th (Succ Zero) sl1 b) of
                                                                                                                                                                                                                                                    Refl -> srRes
                                                )
                                            )
                                        )
  where
    liftThinAppendLocal :: foreach (a0 :: Thin) (b0 :: Thin) -> liftThin (appendThin a0 b0) :~: appendThin (liftThin a0) (liftThin b0)
    liftThinAppendLocal [] _ = Refl
    liftThinAppendLocal (_ : xs) b0 = case liftThinAppendLocal xs b0 of Refl -> Refl
fundTerm sig g mctx w0 w th sl1 sl2 (ECoApp f co) _ (FTyCoApp df fc fb _) ok cp =
    case typeOfD sig (appendCtx g w0) f (fHasTypeToHasType df) of
        Is (TCoArr k1 k2 l r b) ->
            case fundTerm sig g mctx w0 w th sl1 sl2 f (TCoArr k1 k2 l r b) df ok cp of
                MkFundTermRes hkF1 hkF2 _ srF ->
                    let fw = closingPairWorld sig w0 cp
                        cc = worldCoerCtx fw
                        sub1 = toIrrelCloseSub (closingPairLeft cp)
                        sub2 = toIrrelCloseSub (closingPairRight cp)
                        co1 = actCoThin th Zero sl1 co
                        co2 = actCoThin th Zero sl2 co
                        dc1 = closeSubCo sig g w0 w th sl1 co (closingPairLeft cp) (fCoHasToCoHas fc)
                        dc2 = closeSubCo sig g w0 w th sl2 co (closingPairRight cp) (fCoHasToCoHas fc)
                        eqLR1 = fundCo sig g mctx w0 w th sl1 sl1 co l r fc (cpModeDiagLeft ok) (closingPairDiagLeft sig w0 w cp)
                     in case actTyThinCoArr th Zero sl1 k1 k2 l r b of
                            Refl -> case actTyThinCoArr th Zero sl2 k1 k2 l r b of
                                Refl -> case actEntryThinCoer th Zero sl1 l r of
                                    Refl -> case actEntryThinCoer th Zero sl2 l r of
                                        Refl -> case hkF1 of
                                            KCoArr _ _ _ _ _ -> case hkF2 of
                                                KCoArr _ _ _ _ _ -> case srF of
                                                    MkSemRel _ Refl (SRCoArr nvB1 _ _ fBody) ->
                                                        let srAt = fBody WWId eqLR1 co1 dc1 UBulletU uBulletClosed
                                                            subC1 = CSCons (Is (ECoer l r)) sub1 (CHCoer (Is co1) dc1)
                                                            subC2 = CSCons (Is (ECoer l r)) sub2 (CHCoer (Is co2) dc2)
                                                            hkRes1 = closeSubKindType sig (ECoer l r : g) w0 w th (MkCloseItem (RANom co1) (ETy unitBody) : sl1) b subC1 (fHasKindToHasKind fb)
                                                            hkRes2 = closeSubKindType sig (ECoer l r : g) w0 w th (MkCloseItem (RANom co2) (ETy unitBody) : sl2) b subC2 (fHasKindToHasKind fb)
                                                            eqRes = lemmaKMasked sig (ECoer l r : g) (VSCoer : mctx) w0 w th (MkCloseItem (RANom co1) (ETy unitBody) : sl1) (MkCloseItem (RANom co2) (ETy unitBody) : sl2) b cc subC1 subC2 (JAMTrue joinNomRefl (cpModeToJoinMask sig g mctx w0 w th sl1 sl2 ok cp)) fb
                                                         in case actTyThinInstCo th sl1 b co of
                                                                Refl -> case actTyThinInstCo th sl2 b co of
                                                                    Refl -> case actTyThinConsInstCo th co1 sl1 b of
                                                                        Refl -> case actTyThinConsInstCo th co2 sl2 b of
                                                                            Refl -> case actUThinApp th Zero (eraseCloseSub sl1) (eraseE f) UBulletU of
                                                                                Refl -> case actUThinApp th Zero (eraseCloseSub sl2) (eraseE f) UBulletU of
                                                                                    Refl -> case actUThinClosed th Zero (eraseCloseSub sl1) UBulletU uBulletClosed of
                                                                                        Refl -> case actUThinClosed th Zero (eraseCloseSub sl2) UBulletU uBulletClosed of
                                                                                            Refl -> case tyShapeInstCo (actTyThin th (Succ Zero) sl1 b) co1 nvB1 of
                                                                                                Refl ->
                                                                                                    MkFundTermRes
                                                                                                        hkRes1
                                                                                                        hkRes2
                                                                                                        eqRes
                                                                                                        (MkSemRel (tyShape (actTyThin th (Succ Zero) sl1 b)) Refl srAt)
fundTerm sig g mctx w0 w th sl1 sl2 (ECon d _ ts _ _ rcos args) _ dCon ok cp =
    case dCon of
        FTyConBoolFalse lk ->
            groundTermRes sig w d (ECon d Zero [] [] [] [] []) th sl1 sl2 (GroundBoolDecl lk) BoolFalse (KCon lk)
        FTyConBoolTrue lk ->
            groundTermRes sig w d (ECon d (Succ Zero) [] [] [] [] []) th sl1 sl2 (GroundBoolDecl lk) BoolTrue (KCon lk)
        FTyConNatZero lk ->
            groundTermRes sig w d (natValue d Zero) th sl1 sl2 (GroundNatDecl lk) (NatValue Zero) (KCon lk)
        FTyConNatSucc lk dn ->
            case args of
                n : argsRest -> case argsRest of
                    [] ->
                        case fundTerm sig g mctx w0 w th sl1 sl2 n (TCon d) dn ok cp of
                            MkFundTermRes _ _ _ srN ->
                                let decl = GroundNatDecl lk
                                    hkD = KCon lk :: HasKind sig w (TCon d) KType
                                 in case actTyThinCon th Zero sl1 d of
                                        Refl -> case actTyThinCon th Zero sl2 d of
                                            Refl -> case srN of
                                                MkSemRel _ Refl (SRGround (GroundSettlement _ decl' val r1 r2)) ->
                                                    case groundDeclUnique decl decl' of
                                                        Refl -> case val of
                                                            NatValue k ->
                                                                case actUThinCon th Zero (eraseCloseSub sl1) (Succ d) (Succ Zero) [eraseE n] of
                                                                    Refl -> case actUThinCon th Zero (eraseCloseSub sl2) (Succ d) (Succ Zero) [eraseE n] of
                                                                        Refl ->
                                                                            MkFundTermRes
                                                                                hkD
                                                                                hkD
                                                                                (tyEqRefl sig w (TCon d))
                                                                                (MkSemRel (ShCon d) Refl (SRGround (GroundSettlement (natValue d (Succ k)) decl (NatValue (Succ k)) (parNomStarCon1 (Succ d) (Succ Zero) r1) (parNomStarCon1 (Succ d) (Succ Zero) r2))))
        FTyConRefl orient lk ik hk0 hl hr fc ->
            case ts of
                k0 : ts1 -> case ts1 of
                    l : ts2 -> case ts2 of
                        r : ts3 -> case ts3 of
                            [] -> case rcos of
                                rc0 : rcosRest -> case rcosRest of
                                    [] -> case rc0 of
                                        RANom co ->
                                            case idxKindReflectUnreflect ik of
                                                Refl -> case substShiftTy Zero (typeRepl l) k0 of
                                                    Refl ->
                                                        let fw = closingPairWorld sig w0 cp
                                                            cc = worldCoerCtx fw
                                                            sub1 = toIrrelCloseSub (closingPairLeft cp)
                                                            sub2 = toIrrelCloseSub (closingPairRight cp)
                                                            eqDecl = MkNominalEqDecl orient lk
                                                            hkSpine = KApp (KApp (KApp (KCon lk) (fHasKindToHasKind hk0) TRKFun) (fHasKindToHasKind hl) TRKFun) (fHasKindToHasKind hr) TRKType
                                                            hk1 = closeSubKindType sig g w0 w th sl1 (tConApp d [k0, l, r]) sub1 hkSpine
                                                            hk2 = closeSubKindType sig g w0 w th sl2 (tConApp d [k0, l, r]) sub2 hkSpine
                                                            eq12 = lemmaKMasked sig g mctx w0 w th sl1 sl2 (tConApp d [k0, l, r]) cc sub1 sub2 (cpModeToJoinMask sig g mctx w0 w th sl1 sl2 ok cp) (FKEq eqDecl ik hk0 hl hr hkSpine)
                                                            eqCo = fundCo sig g mctx w0 w th sl1 sl1 co (eqLeft orient l r) (eqRight orient l r) fc (cpModeDiagLeft ok) (closingPairDiagLeft sig w0 w cp)
                                                            l1 = actTyThin th Zero sl1 l
                                                            r1 = actTyThin th Zero sl1 r
                                                            eqLR = orientToLR orient l r eqCo
                                                         in case actTyThinEq3 th Zero sl1 d k0 l r of
                                                                Refl -> case idxKindFActThinTy th Zero sl1 k0 ik of
                                                                    Refl ->
                                                                        let hl1 = closeSubKindIdx sig g w0 w th sl1 l (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) k0) ik sub1 (fHasKindToHasKind hl)
                                                                            hr1 = closeSubKindIdx sig g w0 w th sl1 r (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) k0) ik sub1 (fHasKindToHasKind hr)
                                                                         in case fHasKindIdxIsLeaf hl of
                                                                                Refl -> case fHasKindIdxIsLeaf hr of
                                                                                    Refl -> case tyShapeActTyThin sig g w0 w th sl1 l sub1 (fHasKindToHasKind hl) of
                                                                                        Refl -> case tyShapeActTyThin sig g w0 w th sl1 r sub1 (fHasKindToHasKind hr) of
                                                                                            Refl -> case eqLR of
                                                                                                MkTyEq _ Refl Refl (TEqLeaf _ _ lr) ->
                                                                                                    let idxEq = leafToIdxEq sig l1 r1 ik hl1 lr
                                                                                                        cRefl = SUCon (SUsCons uBulletClosed SUsNil)
                                                                                                     in case actUThinClosed th Zero (eraseCloseSub sl1) (UCon (Succ d) Zero [UBulletU]) cRefl of
                                                                                                            Refl -> case actUThinClosed th Zero (eraseCloseSub sl2) (UCon (Succ d) Zero [UBulletU]) cRefl of
                                                                                                                Refl ->
                                                                                                                    MkFundTermRes
                                                                                                                        hk1
                                                                                                                        hk2
                                                                                                                        eq12
                                                                                                                        (MkSemRel (ShApp (ShApp (ShApp (ShCon d) (tyShape k0)) ShLeaf) ShLeaf) Refl (SREq k0 eqDecl ik (tyEqRefl sig w k0) hl1 hr1 StarRefl StarRefl idxEq))
  where
    orientToLR ::
        foreach (o :: EqOrientation) (l0 :: Ty) (r0 :: Ty) ->
        TyEq sig w (actTyThin th Zero sl1 (eqLeft o l0 r0)) (actTyThin th Zero sl1 (eqRight o l0 r0)) ->
        TyEq sig w (actTyThin th Zero sl1 l0) (actTyThin th Zero sl1 r0)
    orientToLR EqOrientAB _ _ eq0 = eq0
    orientToLR EqOrientBA l0 r0 eq0 = tyEqSym sig w (actTyThin th Zero sl1 r0) (actTyThin th Zero sl1 l0) (worldCoerCtx (closingPairWorld sig w0 cp)) eq0
fundTerm sig g mctx w0 w th sl1 sl2 (ECase _ s r alts) _ dCase ok cp =
    case dCase of
        FTyCaseBool lk _ ds _ _ dF dT ->
            case alts of
                altF : alts1 -> case alts1 of
                    altT : alts2 -> case alts2 of
                        [] ->
                            case typeOfD sig (appendCtx g w0) s (fHasTypeToHasType ds) of
                                Is (TCon d) ->
                                    case fundTerm sig g mctx w0 w th sl1 sl2 s (TCon d) ds ok cp of
                                        MkFundTermRes _ _ _ srS ->
                                            let decl = GroundBoolDecl lk
                                             in case actTyThinCon th Zero sl1 d of
                                                    Refl -> case srS of
                                                        MkSemRel _ Refl (SRGround (GroundSettlement _ decl' val r1 r2)) ->
                                                            case groundDeclUnique decl decl' of
                                                                Refl -> case actUThinCase th Zero (eraseCloseSub sl1) (eraseE s) [eraseE altF, eraseE altT] of
                                                                    Refl -> case actUThinCase th Zero (eraseCloseSub sl2) (eraseE s) [eraseE altF, eraseE altT] of
                                                                        Refl -> case val of
                                                                            BoolFalse ->
                                                                                case fundTerm sig g mctx w0 w th sl1 sl2 altF r dF ok cp of
                                                                                    MkFundTermRes hk1 hk2 eqR srB ->
                                                                                        let uAlts1 = [actUThin th Zero (eraseCloseSub sl1) (eraseE altF), actUThin th Zero (eraseCloseSub sl1) (eraseE altT)]
                                                                                            uAlts2 = [actUThin th Zero (eraseCloseSub sl2) (eraseE altF), actUThin th Zero (eraseCloseSub sl2) (eraseE altT)]
                                                                                            red1 = parNomStarCaseNullary (Succ d) Zero uAlts1 r1
                                                                                            red2 = parNomStarCaseNullary (Succ d) Zero uAlts2 r2
                                                                                         in MkFundTermRes hk1 hk2 eqR (semRelExpandBoth sig w (actTyThin th Zero sl1 r) (UCase (actUThin th Zero (eraseCloseSub sl1) (eraseE s)) uAlts1) (actUThin th Zero (eraseCloseSub sl1) (eraseE altF)) (UCase (actUThin th Zero (eraseCloseSub sl2) (eraseE s)) uAlts2) (actUThin th Zero (eraseCloseSub sl2) (eraseE altF)) red1 red2 srB)
                                                                            BoolTrue ->
                                                                                case fundTerm sig g mctx w0 w th sl1 sl2 altT r dT ok cp of
                                                                                    MkFundTermRes hk1 hk2 eqR srB ->
                                                                                        let uAlts1 = [actUThin th Zero (eraseCloseSub sl1) (eraseE altF), actUThin th Zero (eraseCloseSub sl1) (eraseE altT)]
                                                                                            uAlts2 = [actUThin th Zero (eraseCloseSub sl2) (eraseE altF), actUThin th Zero (eraseCloseSub sl2) (eraseE altT)]
                                                                                            red1 = parNomStarCaseNullary (Succ d) (Succ Zero) uAlts1 r1
                                                                                            red2 = parNomStarCaseNullary (Succ d) (Succ Zero) uAlts2 r2
                                                                                         in MkFundTermRes hk1 hk2 eqR (semRelExpandBoth sig w (actTyThin th Zero sl1 r) (UCase (actUThin th Zero (eraseCloseSub sl1) (eraseE s)) uAlts1) (actUThin th Zero (eraseCloseSub sl1) (eraseE altT)) (UCase (actUThin th Zero (eraseCloseSub sl2) (eraseE s)) uAlts2) (actUThin th Zero (eraseCloseSub sl2) (eraseE altT)) red1 red2 srB)
        FTyCaseNat _ lk _ ds _ _ _ dZ dS ->
            case alts of
                altZ : alts1 -> case alts1 of
                    altS : alts2 -> case alts2 of
                        [] ->
                            case typeOfD sig (appendCtx g w0) s (fHasTypeToHasType ds) of
                                Is (TCon d) ->
                                    case fundTerm sig g mctx w0 w th sl1 sl2 s (TCon d) ds ok cp of
                                        MkFundTermRes _ _ _ srS ->
                                            let fw = closingPairWorld sig w0 cp
                                                decl = GroundNatDecl lk
                                                hkD = KCon lk :: HasKind sig w (TCon d) KType
                                             in case actTyThinCon th Zero sl1 d of
                                                    Refl -> case srS of
                                                        MkSemRel _ Refl (SRGround (GroundSettlement _ decl' val r1 r2)) ->
                                                            case groundDeclUnique decl decl' of
                                                                Refl -> case val of
                                                                    NatValue n -> case (actUThinCase th Zero (eraseCloseSub sl1) (eraseE s) [eraseE altZ, eraseE altS], actUThinCase th Zero (eraseCloseSub sl2) (eraseE s) [eraseE altZ, eraseE altS]) of
                                                                        (Refl, Refl) ->
                                                                            let uAlts1 = [actUThin th Zero (eraseCloseSub sl1) (eraseE altZ), actUThin th Zero (eraseCloseSub sl1) (eraseE altS)]
                                                                                uAlts2 = [actUThin th Zero (eraseCloseSub sl2) (eraseE altZ), actUThin th Zero (eraseCloseSub sl2) (eraseE altS)]
                                                                                uCase1 = UCase (actUThin th Zero (eraseCloseSub sl1) (eraseE s)) uAlts1
                                                                                uCase2 = UCase (actUThin th Zero (eraseCloseSub sl2) (eraseE s)) uAlts2
                                                                             in case n of
                                                                                    Zero ->
                                                                                        case fundTerm sig g mctx w0 w th sl1 sl2 altZ r dZ ok cp of
                                                                                            MkFundTermRes hk1 hk2 eqR srZ ->
                                                                                                let red1 = parNomStarCaseNullary (Succ d) Zero uAlts1 r1
                                                                                                    red2 = parNomStarCaseNullary (Succ d) Zero uAlts2 r2
                                                                                                 in MkFundTermRes hk1 hk2 eqR (semRelExpandBoth sig w (actTyThin th Zero sl1 r) uCase1 (actUThin th Zero (eraseCloseSub sl1) (eraseE altZ)) uCase2 (actUThin th Zero (eraseCloseSub sl2) (eraseE altZ)) red1 red2 srZ)
                                                                                    Succ predN ->
                                                                                        let predE = natValue d predN
                                                                                            predU = eraseE predE
                                                                                            red1 = parNomStarCaseUnary (Succ d) (Succ Zero) predU uAlts1 r1
                                                                                            red2 = parNomStarCaseUnary (Succ d) (Succ Zero) predU uAlts2 r2
                                                                                         in case dS of
                                                                                                FNatSuccAltGen dSGen ->
                                                                                                    case typeOfD sig (appendCtx g w0) altS (fHasTypeToHasType dSGen) of
                                                                                                        Is (TArr ModeP mf altPi _ _ _ _) ->
                                                                                                            case fundTerm sig g mctx w0 w th sl1 sl2 altS (TArr ModeP mf altPi (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TCon d) r) dSGen ok cp of
                                                                                                                MkFundTermRes hkF1 hkF2 eqF srF ->
                                                                                                                    case actTyThinArrLifted th Zero sl1 ModeP mf altPi (TCon d) r of
                                                                                                                        Refl -> case actTyThinArrLifted th Zero sl2 ModeP mf altPi (TCon d) r of
                                                                                                                            Refl -> case actTyThinCon th Zero sl1 d of
                                                                                                                                Refl -> case eqF of
                                                                                                                                    MkTyEq _ Refl Refl (TEqArr _ _ _ eqR) -> case srF of
                                                                                                                                        MkSemRel _ Refl (SRArr _ _ fBody) ->
                                                                                                                                            let srAt = fBody predU predU (groundEnt sig w d predE fw decl (NatValue predN))
                                                                                                                                                srRes = MkSemRel (tyShape (actTyThin th Zero sl1 r)) Refl srAt
                                                                                                                                             in case hkF1 of
                                                                                                                                                    KArr _ _ _ _ _ hkR1 -> case hkF2 of
                                                                                                                                                        KArr _ _ _ _ _ hkR2 ->
                                                                                                                                                            MkFundTermRes hkR1 hkR2 (MkTyEq (tyShape (actTyThin th Zero sl1 r)) Refl Refl eqR) (semRelExpandBoth sig w (actTyThin th Zero sl1 r) uCase1 (UApp (actUThin th Zero (eraseCloseSub sl1) (eraseE altS)) predU) uCase2 (UApp (actUThin th Zero (eraseCloseSub sl2) (eraseE altS)) predU) red1 red2 srRes)
                                                                                                FNatSuccAltLam _ dBody fr eqLow ->
                                                                                                    case altS of
                                                                                                        ELam ModeP _ _ body ->
                                                                                                            let dPred = groundValueInWorld sig w d predE fw decl (NatValue predN)
                                                                                                                erPred = ERelTerm (TCon d) (TCon d) predE predE Refl Refl hkD hkD dPred dPred (tyEqRefl sig w (TCon d)) (MkSemRel (ShCon d) Refl (SRGround (GroundSettlement predE decl (NatValue predN) StarRefl StarRefl)))
                                                                                                             in case actEntryThinTerm th Zero sl1 (TCon d) of
                                                                                                                    Refl -> case actEntryThinTerm th Zero sl2 (TCon d) of
                                                                                                                        Refl -> case actTyThinCon th Zero sl2 d of
                                                                                                                            Refl ->
                                                                                                                                let cpExt = CPCons (ETerm (TCon d)) cp erPred
                                                                                                                                 in case typeOfD sig (ETerm (TCon d) : appendCtx g w0) body (fHasTypeToHasType dBody) of
                                                                                                                                        Is r' ->
                                                                                                                                            case fundTerm sig (ETerm (TCon d) : g) (fieldBinderStatus (appendModeCtx mctx (coerModeCtx w0)) s : mctx) w0 w th (MkCloseItem (RANom (CoRefl unitBody)) predE : sl1) (MkCloseItem (RANom (CoRefl unitBody)) predE : sl2) body r' dBody (CPModeGroundTerm decl Refl ok) cpExt of
                                                                                                                                                MkFundTermRes hkR1 hkR2 eqR srB ->
                                                                                                                                                    case actTyThinLower th (MkCloseItem (RANom (CoRefl unitBody)) predE) sl1 r' fr of
                                                                                                                                                        Refl -> case actTyThinLower th (MkCloseItem (RANom (CoRefl unitBody)) predE) sl2 r' fr of
                                                                                                                                                            Refl -> case eqLow of
                                                                                                                                                                Refl -> case actUThinLam th Zero (eraseCloseSub sl1) (eraseE body) of
                                                                                                                                                                    Refl -> case actUThinLam th Zero (eraseCloseSub sl2) (eraseE body) of
                                                                                                                                                                        Refl ->
                                                                                                                                                                            let redB1 = starTrans red1 (parNomStarBeta @sig (actUThin th (Succ Zero) (eraseCloseSub sl1) (eraseE body)) predU)
                                                                                                                                                                                redB2 = starTrans red2 (parNomStarBeta @sig (actUThin th (Succ Zero) (eraseCloseSub sl2) (eraseE body)) predU)
                                                                                                                                                                             in MkFundTermRes hkR1 hkR2 eqR (semRelExpandBoth sig w (actTyThin th Zero sl1 r) uCase1 (actUThin th Zero (eraseCloseSub (MkCloseItem (RANom (CoRefl unitBody)) predE : sl1)) (eraseE body)) uCase2 (actUThin th Zero (eraseCloseSub (MkCloseItem (RANom (CoRefl unitBody)) predE : sl2)) (eraseE body)) redB1 redB2 srB)
        FTyCaseEmpty lk _ ds _ _ ->
            case typeOfD sig (appendCtx g w0) s (fHasTypeToHasType ds) of
                Is (TCon d) ->
                    case fundTerm sig g mctx w0 w th sl1 sl2 s (TCon d) ds ok cp of
                        MkFundTermRes _ _ _ srS ->
                            case actTyThinCon th Zero sl1 d of
                                Refl -> absurd (semRelEmptyVoid (GroundEmptyDecl lk) srS)
        FTyCaseEq isOrient lk ik _ hk0 hl hrEq ds hr _ dAlt ->
            case alts of
                alt : altsRest -> case altsRest of
                    [] ->
                        case typeOfD sig (appendCtx g w0) s (fHasTypeToHasType ds) of
                            Is (TApp (TApp (TApp (TCon d) k0) l) rEq) ->
                                case isOrient of
                                    Is orient ->
                                        case fundTerm sig g mctx w0 w th sl1 sl2 s (tConApp d [k0, l, rEq]) ds ok cp of
                                            MkFundTermRes _ _ _ srS ->
                                                case fundTerm sig g mctx w0 w th sl1 sl2 alt (eqAltTy k0 orient l rEq r) dAlt ok cp of
                                                    MkFundTermRes _ _ _ srAlt ->
                                                        let fw = closingPairWorld sig w0 cp
                                                            cc = worldCoerCtx fw
                                                            sub1 = toIrrelCloseSub (closingPairLeft cp)
                                                            sub2 = toIrrelCloseSub (closingPairRight cp)
                                                            hkR1 = closeSubKindType sig g w0 w th sl1 r sub1 (fHasKindToHasKind hr)
                                                            hkR2 = closeSubKindType sig g w0 w th sl2 r sub2 (fHasKindToHasKind hr)
                                                            eqR = lemmaKMasked sig g mctx w0 w th sl1 sl2 r cc sub1 sub2 (cpModeToJoinMask sig g mctx w0 w th sl1 sl2 ok cp) hr
                                                         in case actTyThinEq3 th Zero sl1 d k0 l rEq of
                                                                Refl -> case idxKindFActThinTy th Zero sl1 k0 ik of
                                                                    Refl -> case fHasKindIdxIsLeaf hl of
                                                                        Refl -> case fHasKindIdxIsLeaf hrEq of
                                                                            Refl -> case tyShapeActTyThin sig g w0 w th sl1 l sub1 (fHasKindToHasKind hl) of
                                                                                Refl -> case tyShapeActTyThin sig g w0 w th sl1 rEq sub1 (fHasKindToHasKind hrEq) of
                                                                                    Refl -> case srS of
                                                                                        MkSemRel _ eqShS srSAt ->
                                                                                            case eqShS of
                                                                                                Refl -> case asSemRelEq srSAt of
                                                                                                    SREq k0' _ ik' eqK' hl' hr' r1 r2 idxEq ->
                                                                                                        case idxKindFTyEqEq k0' k0 ik' ik eqK' of
                                                                                                            Refl ->
                                                                                                                let kValK0 = KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) k0
                                                                                                                    eqLR = MkTyEq ShLeaf Refl Refl (TEqLeaf Refl Refl (LeafIdx kValK0 ik hl' hr' (kindAgreeSame hl' hr') idxEq))
                                                                                                                    uAlt1 = actUThin th Zero (eraseCloseSub sl1) (eraseE alt)
                                                                                                                    uAlt2 = actUThin th Zero (eraseCloseSub sl2) (eraseE alt)
                                                                                                                    uCase1 = UCase (actUThin th Zero (eraseCloseSub sl1) (eraseE s)) [uAlt1]
                                                                                                                    uCase2 = UCase (actUThin th Zero (eraseCloseSub sl2) (eraseE s)) [uAlt2]
                                                                                                                    red1 = parNomStarCaseUnary (Succ d) Zero UBulletU [uAlt1] r1
                                                                                                                    red2 = parNomStarCaseUnary (Succ d) Zero UBulletU [uAlt2] r2
                                                                                                                 in case actTyThinShiftCommLocal Zero Zero th sl1 r LEZero of
                                                                                                                        Refl -> case actUThinCase th Zero (eraseCloseSub sl1) (eraseE s) [eraseE alt] of
                                                                                                                            Refl -> case actUThinCase th Zero (eraseCloseSub sl2) (eraseE s) [eraseE alt] of
                                                                                                                                Refl ->
                                                                                                                                    let applyOrient ::
                                                                                                                                            foreach (o :: EqOrientation) ->
                                                                                                                                            SemRel sig w (actTyThin th Zero sl1 (eqAltTy k0 o l rEq r)) uAlt1 uAlt2 ->
                                                                                                                                            SemRel sig w (actTyThin th Zero sl1 r) (UApp uAlt1 UBulletU) (UApp uAlt2 UBulletU)
                                                                                                                                        applyOrient EqOrientAB srA =
                                                                                                                                            case actTyThinCoArr th Zero sl1 (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) k0) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) k0) l rEq (shiftTy Zero r) of
                                                                                                                                                Refl -> applyCoArrShift sig w (actTyThin th Zero sl1 l) (actTyThin th Zero sl1 rEq) (actTyThin th Zero sl1 r) uAlt1 uAlt2 fw (NomEntry hl' hr') eqLR srA
                                                                                                                                        applyOrient EqOrientBA srA =
                                                                                                                                            case actTyThinCoArr th Zero sl1 (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) k0) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) k0) rEq l (shiftTy Zero r) of
                                                                                                                                                Refl -> applyCoArrShift sig w (actTyThin th Zero sl1 rEq) (actTyThin th Zero sl1 l) (actTyThin th Zero sl1 r) uAlt1 uAlt2 fw (NomEntry hr' hl') (tyEqSym sig w (actTyThin th Zero sl1 l) (actTyThin th Zero sl1 rEq) cc eqLR) srA
                                                                                                                                     in MkFundTermRes hkR1 hkR2 eqR (semRelExpandBoth sig w (actTyThin th Zero sl1 r) uCase1 (UApp uAlt1 UBulletU) uCase2 (UApp uAlt2 UBulletU) red1 red2 (applyOrient orient srAlt))
fundTerm sig g mctx w0 w th sl1 sl2 (ECaseR _ idx s co r alts) _ dCaseR ok cp =
    case dCaseR of
        FTyCaseRBool lk _ ds hi fc hr _ dF dT ->
            case alts of
                altF : alts1 -> case alts1 of
                    altT : alts2 -> case alts2 of
                        [] ->
                            case typeOfD sig (appendCtx g w0) s (fHasTypeToHasType ds) of
                                Is (TCon d) ->
                                    case fundTerm sig g mctx w0 w th sl1 sl2 s (TCon d) ds ok cp of
                                        MkFundTermRes _ _ _ srS ->
                                            let fw = closingPairWorld sig w0 cp
                                                cc = worldCoerCtx fw
                                                sub1 = toIrrelCloseSub (closingPairLeft cp)
                                                sub2 = toIrrelCloseSub (closingPairRight cp)
                                                decl = GroundBoolDecl lk
                                                hkR1 = closeSubKindType sig g w0 w th sl1 r sub1 (fHasKindToHasKind hr)
                                                hkR2 = closeSubKindType sig g w0 w th sl2 r sub2 (fHasKindToHasKind hr)
                                                eqR = lemmaKMasked sig g mctx w0 w th sl1 sl2 r cc sub1 sub2 (cpModeToJoinMask sig g mctx w0 w th sl1 sl2 ok cp) hr
                                                eqIdx = fundCo sig g mctx w0 w th sl1 sl1 co idx (reflect s) fc (cpModeDiagLeft ok) (closingPairDiagLeft sig w0 w cp)
                                                s1 = actEThin th Zero sl1 s
                                                ds1 = closeSubTy sig g w0 w th sl1 s (closingPairLeft cp) (fHasTypeToHasType ds)
                                             in case closedKindActThin th Zero sl1 (CKTy CTCon) of
                                                    Refl ->
                                                        let hkIdx = closeSubKind sig g w0 w th sl1 idx sub1 (fHasKindToHasKind hi)
                                                         in case actTyThinCon th Zero sl1 d of
                                                                Refl -> case actTyThinReflect th Zero sl1 s of
                                                                    Refl -> case srS of
                                                                        MkSemRel _ Refl (SRGround (GroundSettlement valE decl' val r1 r2)) ->
                                                                            case groundDeclUnique decl decl' of
                                                                                Refl -> case eraseActEThin th Zero sl1 s of
                                                                                    Refl -> case eraseReflect s1 of
                                                                                        Refl -> case eraseReflect valE of
                                                                                            Refl ->
                                                                                                let hkS1 = reflectKind sig w s1 ds1 (liftedResult (KCon lk))
                                                                                                    hkVal = reflectKind sig w valE (groundValueInCoer sig w d valE cc decl val) (liftedResult (KCon lk))
                                                                                                    eqSVal = tyEqFromJoinKinded sig w (reflect s1) (reflect valE) cc (kindAgreeSame hkS1 hkVal) (joinNomStar r1) (tyShapeReflectTyped s1 ds1 Refl) (tyShapeReflectTyped valE (groundValueInWorld sig w d valE fw decl val) Refl)
                                                                                                    eqIdxVal = tyEqTrans sig w (actTyThin th Zero sl1 idx) (reflect s1) (reflect valE) cc eqIdx eqSVal
                                                                                                    we = NomEntry hkIdx hkVal
                                                                                                    uAltF1 = actUThin th Zero (eraseCloseSub sl1) (eraseE altF)
                                                                                                    uAltT1 = actUThin th Zero (eraseCloseSub sl1) (eraseE altT)
                                                                                                    uAltF2 = actUThin th Zero (eraseCloseSub sl2) (eraseE altF)
                                                                                                    uAltT2 = actUThin th Zero (eraseCloseSub sl2) (eraseE altT)
                                                                                                    uCase1 = UCaseR (actUThin th Zero (eraseCloseSub sl1) (eraseE s)) [uAltF1, uAltT1]
                                                                                                    uCase2 = UCaseR (actUThin th Zero (eraseCloseSub sl2) (eraseE s)) [uAltF2, uAltT2]
                                                                                                 in case actUThinCaseR th Zero (eraseCloseSub sl1) (eraseE s) [eraseE altF, eraseE altT] of
                                                                                                        Refl -> case actUThinCaseR th Zero (eraseCloseSub sl2) (eraseE s) [eraseE altF, eraseE altT] of
                                                                                                            Refl -> case actTyThinShiftCommLocal Zero Zero th sl1 r LEZero of
                                                                                                                Refl -> case val of
                                                                                                                    BoolFalse ->
                                                                                                                        case fundTerm sig g mctx w0 w th sl1 sl2 altF (TCoArr (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon d)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon d)) idx (TPro d Zero [] []) (shiftTy Zero r)) dF ok cp of
                                                                                                                            MkFundTermRes _ _ _ srAlt ->
                                                                                                                                case actTyThinCoArr th Zero sl1 (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon d)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon d)) idx (TPro d Zero [] []) (shiftTy Zero r) of
                                                                                                                                    Refl -> case actTyThinProNil th Zero sl1 d Zero of
                                                                                                                                        Refl ->
                                                                                                                                            let srApp = applyCoArrShift sig w (actTyThin th Zero sl1 idx) (TPro d Zero [] []) (actTyThin th Zero sl1 r) uAltF1 uAltF2 fw we eqIdxVal srAlt
                                                                                                                                                red1 = parNomStarCaseRNullary (Succ d) Zero [uAltF1, uAltT1] r1
                                                                                                                                                red2 = parNomStarCaseRNullary (Succ d) Zero [uAltF2, uAltT2] r2
                                                                                                                                             in MkFundTermRes hkR1 hkR2 eqR (semRelExpandBoth sig w (actTyThin th Zero sl1 r) uCase1 (UApp uAltF1 UBulletU) uCase2 (UApp uAltF2 UBulletU) red1 red2 srApp)
                                                                                                                    BoolTrue ->
                                                                                                                        case fundTerm sig g mctx w0 w th sl1 sl2 altT (TCoArr (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon d)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon d)) idx (TPro d (Succ Zero) [] []) (shiftTy Zero r)) dT ok cp of
                                                                                                                            MkFundTermRes _ _ _ srAlt ->
                                                                                                                                case actTyThinCoArr th Zero sl1 (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon d)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon d)) idx (TPro d (Succ Zero) [] []) (shiftTy Zero r) of
                                                                                                                                    Refl -> case actTyThinProNil th Zero sl1 d (Succ Zero) of
                                                                                                                                        Refl ->
                                                                                                                                            let srApp = applyCoArrShift sig w (actTyThin th Zero sl1 idx) (TPro d (Succ Zero) [] []) (actTyThin th Zero sl1 r) uAltT1 uAltT2 fw we eqIdxVal srAlt
                                                                                                                                                red1 = parNomStarCaseRNullary (Succ d) (Succ Zero) [uAltF1, uAltT1] r1
                                                                                                                                                red2 = parNomStarCaseRNullary (Succ d) (Succ Zero) [uAltF2, uAltT2] r2
                                                                                                                                             in MkFundTermRes hkR1 hkR2 eqR (semRelExpandBoth sig w (actTyThin th Zero sl1 r) uCase1 (UApp uAltT1 UBulletU) uCase2 (UApp uAltT2 UBulletU) red1 red2 srApp)
        FTyCaseRNat _ lk _ ds hi fc hr _ _ dZ dS ->
            case alts of
                altZ : alts1 -> case alts1 of
                    altS : alts2 -> case alts2 of
                        [] ->
                            case typeOfD sig (appendCtx g w0) s (fHasTypeToHasType ds) of
                                Is (TCon d) ->
                                    case fundTerm sig g mctx w0 w th sl1 sl2 s (TCon d) ds ok cp of
                                        MkFundTermRes _ _ _ srS ->
                                            let fw = closingPairWorld sig w0 cp
                                                cc = worldCoerCtx fw
                                                sub1 = toIrrelCloseSub (closingPairLeft cp)
                                                sub2 = toIrrelCloseSub (closingPairRight cp)
                                                decl = GroundNatDecl lk
                                                hkR1 = closeSubKindType sig g w0 w th sl1 r sub1 (fHasKindToHasKind hr)
                                                hkR2 = closeSubKindType sig g w0 w th sl2 r sub2 (fHasKindToHasKind hr)
                                                eqR = lemmaKMasked sig g mctx w0 w th sl1 sl2 r cc sub1 sub2 (cpModeToJoinMask sig g mctx w0 w th sl1 sl2 ok cp) hr
                                                eqIdx = fundCo sig g mctx w0 w th sl1 sl1 co idx (reflect s) fc (cpModeDiagLeft ok) (closingPairDiagLeft sig w0 w cp)
                                                s1 = actEThin th Zero sl1 s
                                                ds1 = closeSubTy sig g w0 w th sl1 s (closingPairLeft cp) (fHasTypeToHasType ds)
                                             in case closedKindActThin th Zero sl1 (CKTy CTCon) of
                                                    Refl -> case closedKindActThin th Zero sl2 (CKTy CTCon) of
                                                        Refl ->
                                                            let hkIdx1 = closeSubKind sig g w0 w th sl1 idx sub1 (fHasKindToHasKind hi)
                                                                hkIdx2 = closeSubKind sig g w0 w th sl2 idx sub2 (fHasKindToHasKind hi)
                                                             in case actTyThinCon th Zero sl1 d of
                                                                    Refl -> case actTyThinCon th Zero sl2 d of
                                                                        Refl -> case actTyThinReflect th Zero sl1 s of
                                                                            Refl -> case srS of
                                                                                MkSemRel _ Refl (SRGround (GroundSettlement valE decl' val r1 r2)) ->
                                                                                    case groundDeclUnique decl decl' of
                                                                                        Refl -> case val of
                                                                                            NatValue n -> case (eraseActEThin th Zero sl1 s, eraseReflect s1, eraseReflect valE) of
                                                                                                (Refl, Refl, Refl) ->
                                                                                                    let hkS1 = reflectKind sig w s1 ds1 (liftedResult (KCon lk))
                                                                                                        hkVal = reflectKind sig w valE (groundValueInCoer sig w d valE cc decl (NatValue n)) (liftedResult (KCon lk))
                                                                                                        eqSVal = tyEqFromJoinKinded sig w (reflect s1) (reflect valE) cc (kindAgreeSame hkS1 hkVal) (joinNomStar r1) (tyShapeReflectTyped s1 ds1 Refl) (tyShapeReflectTyped valE (groundValueInWorld sig w d valE fw decl (NatValue n)) Refl)
                                                                                                        eqIdxVal = tyEqTrans sig w (actTyThin th Zero sl1 idx) (reflect s1) (reflect valE) cc eqIdx eqSVal
                                                                                                        we1 = NomEntry hkIdx1 hkVal
                                                                                                        uAltZ1 = actUThin th Zero (eraseCloseSub sl1) (eraseE altZ)
                                                                                                        uAltS1 = actUThin th Zero (eraseCloseSub sl1) (eraseE altS)
                                                                                                        uAltZ2 = actUThin th Zero (eraseCloseSub sl2) (eraseE altZ)
                                                                                                        uAltS2 = actUThin th Zero (eraseCloseSub sl2) (eraseE altS)
                                                                                                        uCase1 = UCaseR (actUThin th Zero (eraseCloseSub sl1) (eraseE s)) [uAltZ1, uAltS1]
                                                                                                        uCase2 = UCaseR (actUThin th Zero (eraseCloseSub sl2) (eraseE s)) [uAltZ2, uAltS2]
                                                                                                     in case actUThinCaseR th Zero (eraseCloseSub sl1) (eraseE s) [eraseE altZ, eraseE altS] of
                                                                                                            Refl -> case actUThinCaseR th Zero (eraseCloseSub sl2) (eraseE s) [eraseE altZ, eraseE altS] of
                                                                                                                Refl -> case actTyThinShiftCommLocal Zero Zero th sl1 r LEZero of
                                                                                                                    Refl -> case n of
                                                                                                                        Zero ->
                                                                                                                            case fundTerm sig g mctx w0 w th sl1 sl2 altZ (TCoArr (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon d)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon d)) idx (TPro d Zero [] []) (shiftTy Zero r)) dZ ok cp of
                                                                                                                                MkFundTermRes _ _ _ srAlt ->
                                                                                                                                    case actTyThinCoArr th Zero sl1 (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon d)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon d)) idx (TPro d Zero [] []) (shiftTy Zero r) of
                                                                                                                                        Refl -> case actTyThinProNil th Zero sl1 d Zero of
                                                                                                                                            Refl ->
                                                                                                                                                let srApp = applyCoArrShift sig w (actTyThin th Zero sl1 idx) (TPro d Zero [] []) (actTyThin th Zero sl1 r) uAltZ1 uAltZ2 fw we1 eqIdxVal srAlt
                                                                                                                                                    red1 = parNomStarCaseRNullary (Succ d) Zero [uAltZ1, uAltS1] r1
                                                                                                                                                    red2 = parNomStarCaseRNullary (Succ d) Zero [uAltZ2, uAltS2] r2
                                                                                                                                                 in MkFundTermRes hkR1 hkR2 eqR (semRelExpandBoth sig w (actTyThin th Zero sl1 r) uCase1 (UApp uAltZ1 UBulletU) uCase2 (UApp uAltZ2 UBulletU) red1 red2 srApp)
                                                                                                                        Succ predN ->
                                                                                                                            let predE = natValue d predN
                                                                                                                                predU = eraseE predE
                                                                                                                                red1 = parNomStarCaseRUnary (Succ d) (Succ Zero) predU [uAltZ1, uAltS1] r1
                                                                                                                                red2 = parNomStarCaseRUnary (Succ d) (Succ Zero) predU [uAltZ2, uAltS2] r2
                                                                                                                             in case dS of
                                                                                                                                    FNatRSuccAltGen dSGen ->
                                                                                                                                        case typeOfD sig (appendCtx g w0) altS (fHasTypeToHasType dSGen) of
                                                                                                                                            Is (TPi ModeP Required altPi _ bPi) ->
                                                                                                                                                case fundTerm sig g mctx w0 w th sl1 sl2 altS (TPi ModeP Required altPi (TCon d) bPi) dSGen ok cp of
                                                                                                                                                    MkFundTermRes _ _ _ srF ->
                                                                                                                                                        case actTyThinPi th Zero sl1 ModeP Required altPi (TCon d) bPi of
                                                                                                                                                            Refl -> case srF of
                                                                                                                                                                MkSemRel _ Refl (SRPi declF _ _ fBody) ->
                                                                                                                                                                    case groundDeclUnique decl declF of
                                                                                                                                                                        Refl ->
                                                                                                                                                                            let srCA = fBody predU predU (groundEnt sig w d predE fw decl (NatValue predN)) predE (NatValue predN) StarRefl StarRefl
                                                                                                                                                                             in case actTyThinCoArr th (Succ Zero) sl1 (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon d)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon d)) (shiftTy Zero idx) (TPro d (Succ Zero) [] [TVar Zero]) (shiftTy Zero (shiftTy Zero r)) of
                                                                                                                                                                                    Refl -> case actTyThinShiftCommLocal Zero Zero th sl1 idx LEZero of
                                                                                                                                                                                        Refl -> case actTyThinProOne th (Succ Zero) sl1 d (Succ Zero) (TVar Zero) of
                                                                                                                                                                                            Refl -> case actTyThinShiftCommLocal Zero (Succ Zero) th sl1 (shiftTy Zero r) LEZero of
                                                                                                                                                                                                Refl -> case actTyThinShiftCommLocal Zero Zero th sl1 r LEZero of
                                                                                                                                                                                                    Refl -> case actTyThinVarZeroLocal2 th sl1 of
                                                                                                                                                                                                        Refl -> case substShiftTy Zero (termRepl predE) (actTyThin th Zero sl1 idx) of
                                                                                                                                                                                                            Refl -> case shiftShiftTy @Zero @Zero LEZero (actTyThin th Zero sl1 r) of
                                                                                                                                                                                                                Refl -> case substShiftTy (Succ Zero) (shiftRepl Zero (termRepl predE)) (shiftTy Zero (actTyThin th Zero sl1 r)) of
                                                                                                                                                                                                                    Refl -> case tyShapeShift Zero (shiftTy Zero (actTyThin th Zero sl1 r)) of
                                                                                                                                                                                                                        Refl -> case closedKindActThin th (Succ Zero) sl1 (CKTy (CTCon @d)) of
                                                                                                                                                                                                                            Refl ->
                                                                                                                                                                                                                                let srApp = applyCoArrShift sig w (actTyThin th Zero sl1 idx) (TPro d (Succ Zero) [] [reflect predE]) (actTyThin th Zero sl1 r) (UApp uAltS1 predU) (UApp uAltS2 predU) fw we1 eqIdxVal (MkSemRel (tyShape (TCoArr (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon d)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon d)) (actTyThin th Zero sl1 idx) (TPro d (Succ Zero) [] [reflect predE]) (shiftTy Zero (actTyThin th Zero sl1 r)))) Refl srCA)
                                                                                                                                                                                                                                 in MkFundTermRes hkR1 hkR2 eqR (semRelExpandBoth sig w (actTyThin th Zero sl1 r) uCase1 (UApp (UApp uAltS1 predU) UBulletU) uCase2 (UApp (UApp uAltS2 predU) UBulletU) red1 red2 srApp)
                                                                                                                                    FNatRSuccAltLam fpi fIdx kPro kr dBody ->
                                                                                                                                        case altS of
                                                                                                                                            ELamR ModeP Required _ _ (ECoLam _ _ body) ->
                                                                                                                                                let idx1 = actTyThin th Zero sl1 idx
                                                                                                                                                    idx2 = actTyThin th Zero sl2 idx
                                                                                                                                                    proVal = TPro d (Succ Zero) [] [reflect predE]
                                                                                                                                                    eqIdx12 = lemmaKMasked sig g mctx w0 w th sl1 sl2 idx cc sub1 sub2 (cpModeToJoinMask sig g mctx w0 w th sl1 sl2 ok cp) hi
                                                                                                                                                    eqIdx2Val = tyEqTrans sig w idx2 idx1 proVal cc (tyEqSym sig w idx1 idx2 cc eqIdx12) eqIdxVal
                                                                                                                                                    w1 = ECoer idx1 proVal : w
                                                                                                                                                    ww01 = worldWkTop idx1 proVal w we1 eqIdxVal
                                                                                                                                                    wk01 = worldWkToCoerWk ww01
                                                                                                                                                    fw1 = WCons fw we1 eqIdxVal
                                                                                                                                                    hkIdx2_1 = coerWkKind sig w idx2 wk01 hkIdx2
                                                                                                                                                    hkVal_1 = coerWkKind sig w proVal wk01 hkVal
                                                                                                                                                    we2 = NomEntry hkIdx2_1 hkVal_1
                                                                                                                                                    eqIdx2Val_1 = tyEqWk sig w w1 [Zero] idx2 proVal cc wk01 eqIdx2Val
                                                                                                                                                    w2 = ECoer (shiftTy Zero idx2) (shiftTy Zero proVal) : w1
                                                                                                                                                    ww12 = worldWkTop (shiftTy Zero idx2) (shiftTy Zero proVal) w1 we2 eqIdx2Val_1
                                                                                                                                                    ww02 = worldWkComp ww01 ww12
                                                                                                                                                    wk02 = worldWkToCoerWk ww02
                                                                                                                                                    fw2 = WCons fw1 we2 eqIdx2Val_1
                                                                                                                                                    cp' = closingPairWk sig g w0 w w2 th [Zero, Zero] sl1 sl2 ww02 cp
                                                                                                                                                    ok' = cpModeWk sig g mctx w0 w w2 th [Zero, Zero] sl1 sl2 ww02 ok
                                                                                                                                                    hkD2 = KCon lk :: HasKind sig w2 (TCon d) KType
                                                                                                                                                    dPred2 = groundValueInWorld sig w2 d predE fw2 decl (NatValue predN)
                                                                                                                                                    erPred = ERelRet (TCon d) (TCon d) predE predE Refl Refl hkD2 hkD2 dPred2 dPred2 (tyEqRefl sig w2 (TCon d)) (MkSemRel (ShCon d) Refl (SRGround (GroundSettlement predE decl (NatValue predN) StarRefl StarRefl)))
                                                                                                                                                    hl1_2 = coerWkKind sig w idx1 wk02 hkIdx1
                                                                                                                                                    hr1_2 = coerWkKind sig w proVal wk02 hkVal
                                                                                                                                                    hl2_2 = coerWkKind sig w idx2 wk02 hkIdx2
                                                                                                                                                    eqIdx12_2 = tyEqWk sig w w2 [Zero, Zero] idx1 idx2 cc wk02 eqIdx12
                                                                                                                                                    eqIdxVal_2 = tyEqWk sig w w2 [Zero, Zero] idx1 proVal cc wk02 eqIdxVal
                                                                                                                                                 in case shiftTyReflectNatValue Zero d (Succ predN) of
                                                                                                                                                        Refl -> case shiftTyThinReflectNatValue [Zero, Zero] d (Succ predN) of
                                                                                                                                                            Refl -> case actEntryThinRet (appendThin th [Zero, Zero]) Zero (shiftCloseSubThin [Zero, Zero] sl1) (TCon d) of
                                                                                                                                                                Refl -> case actEntryThinRet (appendThin th [Zero, Zero]) Zero (shiftCloseSubThin [Zero, Zero] sl2) (TCon d) of
                                                                                                                                                                    Refl -> case actTyThinCon (appendThin th [Zero, Zero]) Zero (shiftCloseSubThin [Zero, Zero] sl1) d of
                                                                                                                                                                        Refl -> case actTyThinCon (appendThin th [Zero, Zero]) Zero (shiftCloseSubThin [Zero, Zero] sl2) d of
                                                                                                                                                                            Refl ->
                                                                                                                                                                                let cpPred = CPCons (ERet (TCon d)) cp' erPred
                                                                                                                                                                                    erCo = ERelCoer (shiftTy Zero (shiftTy Zero idx1)) proVal (shiftTy Zero (shiftTy Zero idx2)) proVal (CoVar (Succ Zero)) (CoVar Zero) hl1_2 hr1_2 hl2_2 hr1_2 (CVar (EThere EHere)) (CVar EHere) eqIdx12_2 (tyEqRefl sig w2 proVal) eqIdxVal_2
                                                                                                                                                                                 in case actEntryThinCoer (appendThin th [Zero, Zero]) Zero (MkCloseItem (RANom (CoRefl unitBody)) predE : shiftCloseSubThin [Zero, Zero] sl1) (shiftTy Zero idx) (TPro d (Succ Zero) [] [TVar Zero]) of
                                                                                                                                                                                        Refl -> case actEntryThinCoer (appendThin th [Zero, Zero]) Zero (MkCloseItem (RANom (CoRefl unitBody)) predE : shiftCloseSubThin [Zero, Zero] sl2) (shiftTy Zero idx) (TPro d (Succ Zero) [] [TVar Zero]) of
                                                                                                                                                                                            Refl -> case actTyThinConsShiftLocal (appendThin th [Zero, Zero]) (MkCloseItem (RANom (CoRefl unitBody)) predE) (shiftCloseSubThin [Zero, Zero] sl1) idx of
                                                                                                                                                                                                Refl -> case actTyThinConsShiftLocal (appendThin th [Zero, Zero]) (MkCloseItem (RANom (CoRefl unitBody)) predE) (shiftCloseSubThin [Zero, Zero] sl2) idx of
                                                                                                                                                                                                    Refl -> case actTyThinWk th [Zero, Zero] Zero sl1 idx of
                                                                                                                                                                                                        Refl -> case actTyThinWk th [Zero, Zero] Zero sl2 idx of
                                                                                                                                                                                                            Refl -> case actTyThinProOne (appendThin th [Zero, Zero]) Zero (MkCloseItem (RANom (CoRefl unitBody)) predE : shiftCloseSubThin [Zero, Zero] sl1) d (Succ Zero) (TVar Zero) of
                                                                                                                                                                                                                Refl -> case actTyThinProOne (appendThin th [Zero, Zero]) Zero (MkCloseItem (RANom (CoRefl unitBody)) predE : shiftCloseSubThin [Zero, Zero] sl2) d (Succ Zero) (TVar Zero) of
                                                                                                                                                                                                                    Refl -> case actTyThinLookupNat (appendThin th [Zero, Zero]) Zero [] d predN (shiftCloseSubThin [Zero, Zero] sl1) SLCZero of
                                                                                                                                                                                                                        Refl -> case actTyThinLookupNat (appendThin th [Zero, Zero]) Zero [] d predN (shiftCloseSubThin [Zero, Zero] sl2) SLCZero of
                                                                                                                                                                                                                            Refl ->
                                                                                                                                                                                                                                let cpCo = CPCons (ECoer (shiftTy Zero idx) (TPro d (Succ Zero) [] [TVar Zero])) cpPred erCo
                                                                                                                                                                                                                                 in case fundTerm sig (ECoer (shiftTy Zero idx) (TPro d (Succ Zero) [] [TVar Zero]) : ERet (TCon d) : g) (VSCoer : fieldBinderStatus (appendModeCtx mctx (coerModeCtx w0)) s : mctx) w0 w2 (appendThin th [Zero, Zero]) (MkCloseItem (RANom (CoVar (Succ Zero))) (ETy unitBody) : MkCloseItem (RANom (CoRefl unitBody)) predE : shiftCloseSubThin [Zero, Zero] sl1) (MkCloseItem (RANom (CoVar Zero)) (ETy unitBody) : MkCloseItem (RANom (CoRefl unitBody)) predE : shiftCloseSubThin [Zero, Zero] sl2) body (shiftTy Zero (shiftTy Zero r)) dBody (CPModeCoer (CPModeGroundRet decl Refl ok')) cpCo of
                                                                                                                                                                                                                                        MkFundTermRes _ _ _ srBody ->
                                                                                                                                                                                                                                            case mkRetFunNatRSucc @_ @d @r idx of
                                                                                                                                                                                                                                                Refl ->
                                                                                                                                                                                                                                                    let dAltS = TyLamR (fHasKindToHasKind fpi) (KCon lk :: HasKind sig (appendCtx g w0) (TCon d) KType) (KCoArr (WRKBind (wfKTyLifted (KCon lk))) (WRKBind (wfKTyLifted (KCon lk))) (fHasKindToHasKind fIdx) kPro kr) (TyCoLam (WRKBind (wfKTyLifted (KCon lk))) (WRKBind (wfKTyLifted (KCon lk))) (fHasKindToHasKind fIdx) kPro kr (fHasTypeToHasType dBody))
                                                                                                                                                                                                                                                     in case eraseActEThin th Zero sl1 altS of
                                                                                                                                                                                                                                                            Refl -> case eraseActEThin th Zero sl2 altS of
                                                                                                                                                                                                                                                                Refl ->
                                                                                                                                                                                                                                                                    let cuS1 = coerCtxClosedTy sig w (actEThin th Zero sl1 altS) cc (closeSubTy sig g w0 w th sl1 altS (closingPairLeft cp) dAltS)
                                                                                                                                                                                                                                                                        cuS2 = coerCtxClosedTy sig w (actEThin th Zero sl2 altS) cc (closeSubTy sig g w0 w th sl2 altS (closingPairRight cp) dAltS)
                                                                                                                                                                                                                                                                     in case actUThinWkErase th [Zero, Zero] Zero sl1 altS of
                                                                                                                                                                                                                                                                            Refl -> case actUThinLam (appendThin th [Zero, Zero]) Zero (eraseCloseSub (shiftCloseSubThin [Zero, Zero] sl1)) (ULam (eraseE body)) of
                                                                                                                                                                                                                                                                                Refl -> case actUThinLam (appendThin th [Zero, Zero]) (Succ Zero) (eraseCloseSub (shiftCloseSubThin [Zero, Zero] sl1)) (eraseE body) of
                                                                                                                                                                                                                                                                                    Refl -> case actUThinLam (appendThin th [Zero, Zero]) Zero (predU : eraseCloseSub (shiftCloseSubThin [Zero, Zero] sl1)) (eraseE body) of
                                                                                                                                                                                                                                                                                        Refl -> case shiftUThinClosed [Zero, Zero] (actUThin th Zero (eraseCloseSub sl1) (eraseE altS)) cuS1 of
                                                                                                                                                                                                                                                                                            Refl -> case actUThinWkErase th [Zero, Zero] Zero sl2 altS of
                                                                                                                                                                                                                                                                                                Refl -> case actUThinLam (appendThin th [Zero, Zero]) Zero (eraseCloseSub (shiftCloseSubThin [Zero, Zero] sl2)) (ULam (eraseE body)) of
                                                                                                                                                                                                                                                                                                    Refl -> case actUThinLam (appendThin th [Zero, Zero]) (Succ Zero) (eraseCloseSub (shiftCloseSubThin [Zero, Zero] sl2)) (eraseE body) of
                                                                                                                                                                                                                                                                                                        Refl -> case actUThinLam (appendThin th [Zero, Zero]) Zero (predU : eraseCloseSub (shiftCloseSubThin [Zero, Zero] sl2)) (eraseE body) of
                                                                                                                                                                                                                                                                                                            Refl -> case shiftUThinClosed [Zero, Zero] (actUThin th Zero (eraseCloseSub sl2) (eraseE altS)) cuS2 of
                                                                                                                                                                                                                                                                                                                Refl ->
                                                                                                                                                                                                                                                                                                                    let redB1 =
                                                                                                                                                                                                                                                                                                                            starTrans
                                                                                                                                                                                                                                                                                                                                red1
                                                                                                                                                                                                                                                                                                                                ( starTrans
                                                                                                                                                                                                                                                                                                                                    (parNomStarAppLeft UBulletU (parNomStarBeta @sig (ULam (actUThin (appendThin th [Zero, Zero]) (Succ (Succ Zero)) (eraseCloseSub (shiftCloseSubThin [Zero, Zero] sl1)) (eraseE body))) predU))
                                                                                                                                                                                                                                                                                                                                    (parNomStarBeta @sig (actUThin (appendThin th [Zero, Zero]) (Succ Zero) (predU : eraseCloseSub (shiftCloseSubThin [Zero, Zero] sl1)) (eraseE body)) UBulletU)
                                                                                                                                                                                                                                                                                                                                )
                                                                                                                                                                                                                                                                                                                        redB2 =
                                                                                                                                                                                                                                                                                                                            starTrans
                                                                                                                                                                                                                                                                                                                                red2
                                                                                                                                                                                                                                                                                                                                ( starTrans
                                                                                                                                                                                                                                                                                                                                    (parNomStarAppLeft UBulletU (parNomStarBeta @sig (ULam (actUThin (appendThin th [Zero, Zero]) (Succ (Succ Zero)) (eraseCloseSub (shiftCloseSubThin [Zero, Zero] sl2)) (eraseE body))) predU))
                                                                                                                                                                                                                                                                                                                                    (parNomStarBeta @sig (actUThin (appendThin th [Zero, Zero]) (Succ Zero) (predU : eraseCloseSub (shiftCloseSubThin [Zero, Zero] sl2)) (eraseE body)) UBulletU)
                                                                                                                                                                                                                                                                                                                                )
                                                                                                                                                                                                                                                                                                                     in case actTyThinShift2 (appendThin th [Zero, Zero]) (MkCloseItem (RANom (CoVar (Succ Zero))) (ETy unitBody)) (MkCloseItem (RANom (CoRefl unitBody)) predE) (shiftCloseSubThin [Zero, Zero] sl1) r of
                                                                                                                                                                                                                                                                                                                            Refl -> case actTyThinWk th [Zero, Zero] Zero sl1 r of
                                                                                                                                                                                                                                                                                                                                Refl ->
                                                                                                                                                                                                                                                                                                                                    let srExp = semRelExpandBoth sig w2 (shiftTy Zero (shiftTy Zero (actTyThin th Zero sl1 r))) uCase1 (actUThin (appendThin th [Zero, Zero]) Zero (eraseCloseSub (MkCloseItem (RANom (CoVar (Succ Zero))) (ETy unitBody) : MkCloseItem (RANom (CoRefl unitBody)) predE : shiftCloseSubThin [Zero, Zero] sl1)) (eraseE body)) uCase2 (actUThin (appendThin th [Zero, Zero]) Zero (eraseCloseSub (MkCloseItem (RANom (CoVar Zero)) (ETy unitBody) : MkCloseItem (RANom (CoRefl unitBody)) predE : shiftCloseSubThin [Zero, Zero] sl2)) (eraseE body)) redB1 redB2 srBody
                                                                                                                                                                                                                                                                                                                                        srRes = semRelStrengthenWk sig w w2 [Zero, Zero] (actTyThin th Zero sl1 r) uCase1 uCase2 fw ww02 srExp
                                                                                                                                                                                                                                                                                                                                     in MkFundTermRes hkR1 hkR2 eqR srRes
  where
    actTyThinVarZeroLocal2 :: foreach (th0 :: Thin) (sl0 :: List CloseItem) -> actTyThin th0 (Succ Zero) sl0 (TVar Zero) :~: TVar Zero
    actTyThinVarZeroLocal2 th0 [] =
        case liftThinNSucc Zero th0 of
            Refl -> case liftThinNZero th0 of
                Refl -> go th0
      where
        go :: foreach (th1 :: Thin) -> shiftTyThin (liftThin th1) (TVar Zero) :~: TVar Zero
        go [] = Refl
        go (_ : ks) = go ks
    actTyThinVarZeroLocal2 th0 (_ : rest) = case actTyThinVarZeroAt (Succ Zero) th0 rest of Refl -> Refl
    actTyThinVarZeroAt :: foreach (c0 :: Nat) (th0 :: Thin) (sl0 :: List CloseItem) -> actTyThin th0 (Succ c0) sl0 (TVar Zero) :~: TVar Zero
    actTyThinVarZeroAt c0 th0 [] = go2 c0 th0
      where
        go2 :: foreach (c1 :: Nat) (th1 :: Thin) -> shiftTyThin (liftThinN (Succ c1) th1) (TVar Zero) :~: TVar Zero
        go2 _ [] = Refl
        go2 c1 (k : ks) = case liftThinNConsTop (Succ c1) k ks of Refl -> go2 c1 ks
    actTyThinVarZeroAt c0 th0 (_ : rest) = case actTyThinVarZeroAt (Succ c0) th0 rest of Refl -> Refl
fundTerm sig g mctx w0 w th sl1 _ (EAbsurd _ co) _ (FTyAbsurd fc ap _ _) ok cp =
    case coEnds sig (appendCtx g w0) co (fCoHasToCoHas fc) of
        Is2 t1 t2 ->
            let eq = fundCo sig g mctx w0 w th sl1 sl1 co t1 t2 fc (cpModeDiagLeft ok) (closingPairDiagLeft sig w0 w cp)
                ap' = apartActTyThin th Zero sl1 ap
             in absurd (tyEqRefutesApart sig w (actTyThin th Zero sl1 t1) (actTyThin th Zero sl1 t2) eq ap')
fundTerm sig g mctx w0 w th sl1 sl2 (ECast e co) t2 (FTyCast de fc ht2 _) ok cp =
    case typeOfD sig (appendCtx g w0) e (fHasTypeToHasType de) of
        Is t1 ->
            case fundTerm sig g mctx w0 w th sl1 sl2 e t1 de ok cp of
                MkFundTermRes hk1 _ _ sr ->
                    let fw = closingPairWorld sig w0 cp
                        cc = worldCoerCtx fw
                        sub1 = toIrrelCloseSub (closingPairLeft cp)
                        sub2 = toIrrelCloseSub (closingPairRight cp)
                        eq12 = fundCo sig g mctx w0 w th sl1 sl1 co t1 t2 fc (cpModeDiagLeft ok) (closingPairDiagLeft sig w0 w cp)
                        hk2_1 = closeSubKindType sig g w0 w th sl1 t2 sub1 (fHasKindToHasKind ht2)
                        hk2_2 = closeSubKindType sig g w0 w th sl2 t2 sub2 (fHasKindToHasKind ht2)
                        eq2 = lemmaKMasked sig g mctx w0 w th sl1 sl2 t2 cc sub1 sub2 (cpModeToJoinMask sig g mctx w0 w th sl1 sl2 ok cp) ht2
                     in MkFundTermRes hk2_1 hk2_2 eq2 (semRelIndexInv sig w (actTyThin th Zero sl1 t1) (actTyThin th Zero sl1 t2) (actUThin th Zero (eraseCloseSub sl1) (eraseE e)) (actUThin th Zero (eraseCloseSub sl2) (eraseE e)) fw eq12 hk1 hk2_1 sr)
fundTerm sig g mctx w0 w th sl1 sl2 (ECastR e rco) t2 (FTyCastR de fr ht2 _) ok cp =
    case typeOfD sig (appendCtx g w0) e (fHasTypeToHasType de) of
        Is t1 ->
            case fundTerm sig g mctx w0 w th sl1 sl2 e t1 de ok cp of
                MkFundTermRes hk1 _ _ sr ->
                    let fw = closingPairWorld sig w0 cp
                        cc = worldCoerCtx fw
                        sub1 = toIrrelCloseSub (closingPairLeft cp)
                        sub2 = toIrrelCloseSub (closingPairRight cp)
                        eq12 = fundRCo sig g mctx w0 w th sl1 sl1 rco t1 t2 fr (cpModeDiagLeft ok) (closingPairDiagLeft sig w0 w cp)
                        hk2_1 = closeSubKindType sig g w0 w th sl1 t2 sub1 (fHasKindToHasKind ht2)
                        hk2_2 = closeSubKindType sig g w0 w th sl2 t2 sub2 (fHasKindToHasKind ht2)
                        eq2 = lemmaKMasked sig g mctx w0 w th sl1 sl2 t2 cc sub1 sub2 (cpModeToJoinMask sig g mctx w0 w th sl1 sl2 ok cp) ht2
                     in MkFundTermRes hk2_1 hk2_2 eq2 (semRelIndexInv sig w (actTyThin th Zero sl1 t1) (actTyThin th Zero sl1 t2) (actUThin th Zero (eraseCloseSub sl1) (eraseE e)) (actUThin th Zero (eraseCloseSub sl2) (eraseE e)) fw eq12 hk1 hk2_1 sr)
fundTerm sig g mctx w0 w th sl1 sl2 (ELet _ a arg body) _ (FTyLet lbk _ _ nsA de db fr _) ok cp =
    case fundTerm sig g mctx w0 w th sl1 sl2 arg a de ok cp of
        MkFundTermRes hkA1 hkA2 eqA srE ->
            let e1 = actEThin th Zero sl1 arg
                e2 = actEThin th Zero sl2 arg
                de1 = closeSubTy sig g w0 w th sl1 arg (closingPairLeft cp) (fHasTypeToHasType de)
                de2 = closeSubTy sig g w0 w th sl2 arg (closingPairRight cp) (fHasTypeToHasType de)
             in case eraseActEThin th Zero sl1 arg of
                    Refl -> case eraseActEThin th Zero sl2 arg of
                        Refl -> case actEntryThinTerm th Zero sl1 a of
                            Refl -> case actEntryThinTerm th Zero sl2 a of
                                Refl ->
                                    let erArg = ERelTerm (actTyThin th Zero sl1 a) (actTyThin th Zero sl2 a) e1 e2 (isSizeTyActThin sig g w0 w th Zero sl1 a (toIrrelCloseSub (closingPairLeft cp)) nsA) (isSizeTyActThin sig g w0 w th Zero sl2 a (toIrrelCloseSub (closingPairRight cp)) nsA) hkA1 hkA2 de1 de2 eqA srE
                                        cpExt = CPCons (ETerm a) cp erArg
                                     in case lbkStatus (appendModeCtx mctx (coerModeCtx w0)) arg lbk of
                                            Is stB ->
                                                let okExt = mkCPModeFromLBK sig (appendModeCtx mctx (coerModeCtx w0)) arg a stB g mctx w0 w th sl1 sl2 e1 e2 lbk erArg ok
                                                 in case typeOfD sig (ETerm a : appendCtx g w0) body (fHasTypeToHasType db) of
                                                        Is r ->
                                                            case fundTerm sig (ETerm a : g) (stB : mctx) w0 w th (MkCloseItem (RANom (CoRefl unitBody)) e1 : sl1) (MkCloseItem (RANom (CoRefl unitBody)) e2 : sl2) body r db okExt cpExt of
                                                                MkFundTermRes hkR1 hkR2 eqR srB ->
                                                                    case actTyThinLower th (MkCloseItem (RANom (CoRefl unitBody)) e1) sl1 r fr of
                                                                        Refl -> case actTyThinLower th (MkCloseItem (RANom (CoRefl unitBody)) e2) sl2 r fr of
                                                                            Refl -> case actUThinApp th Zero (eraseCloseSub sl1) (ULam (eraseE body)) (eraseE arg) of
                                                                                Refl -> case actUThinApp th Zero (eraseCloseSub sl2) (ULam (eraseE body)) (eraseE arg) of
                                                                                    Refl -> case actUThinLam th Zero (eraseCloseSub sl1) (eraseE body) of
                                                                                        Refl -> case actUThinLam th Zero (eraseCloseSub sl2) (eraseE body) of
                                                                                            Refl ->
                                                                                                let red1 = parNomStarBeta @sig (actUThin th (Succ Zero) (eraseCloseSub sl1) (eraseE body)) (eraseE e1)
                                                                                                    red2 = parNomStarBeta @sig (actUThin th (Succ Zero) (eraseCloseSub sl2) (eraseE body)) (eraseE e2)
                                                                                                 in MkFundTermRes
                                                                                                        hkR1
                                                                                                        hkR2
                                                                                                        eqR
                                                                                                        ( semRelExpandBoth
                                                                                                            sig
                                                                                                            w
                                                                                                            (actTyThin th Zero sl1 (lowerTy r))
                                                                                                            (UApp (ULam (actUThin th (Succ Zero) (eraseCloseSub sl1) (eraseE body))) (eraseE e1))
                                                                                                            (actUThin th Zero (eraseCloseSub (MkCloseItem (RANom (CoRefl unitBody)) e1 : sl1)) (eraseE body))
                                                                                                            (UApp (ULam (actUThin th (Succ Zero) (eraseCloseSub sl2) (eraseE body))) (eraseE e2))
                                                                                                            (actUThin th Zero (eraseCloseSub (MkCloseItem (RANom (CoRefl unitBody)) e2 : sl2)) (eraseE body))
                                                                                                            red1
                                                                                                            red2
                                                                                                            srB
                                                                                                        )
fundTerm sig g mctx w0 w th sl1 sl2 (EFix _ _) _ dFix ok cp =
    case dFix of
        FTyFixNat (Is d) (Is _) (Is a) (Is tm) (Is mp) (Is cbs) (Is rB) (Is q) (Is r) (Is z) (Is tm2) (Is mp2) (Is a2) (Is s) (Is mfA) (Is mpA) lk dF ftel tbkIh _ nsRB hkFull dz ds ->
            let fw = closingPairWorld sig w0 cp
                cc = worldCoerCtx fw
                sub1 = toIrrelCloseSub (closingPairLeft cp)
                sub2 = toIrrelCloseSub (closingPairRight cp)
                decl = GroundNatDecl lk
                fixE = natFixN d a tm mp (telLift (Succ Zero) cbs) q r z tm2 mp2 a2 s
                hk1 = closeSubKindType sig g w0 w th sl1 (TArr tm mfA mpA (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TCon d) (arrsTy cbs rB)) sub1 (fHasKindToHasKind hkFull)
                hk2 = closeSubKindType sig g w0 w th sl2 (TArr tm mfA mpA (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TCon d) (arrsTy cbs rB)) sub2 (fHasKindToHasKind hkFull)
                eqFull = lemmaKMasked sig g mctx w0 w th sl1 sl2 (TArr tm mfA mpA (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TCon d) (arrsTy cbs rB)) cc sub1 sub2 (cpModeToJoinMask sig g mctx w0 w th sl1 sl2 ok cp) hkFull
                uF1 = actUThin th Zero (eraseCloseSub sl1) (eraseE fixE)
                uF2 = actUThin th Zero (eraseCloseSub sl2) (eraseE fixE)
                bsL = telLift (Succ Zero) cbs
                lenN = lamsLen Zero cbs
                unfoldedCase =
                    ECase
                        (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) q)
                        (EVar lenN)
                        (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) r)
                        [ z
                        , ELam
                            tm2
                            (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) mp2)
                            (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) a2)
                            (substE Zero (termRepl (EApp (shiftEN (Succ (Succ lenN)) fixE) (EVar Zero))) s)
                        ]
                mkRL :: foreach (us :: List U) -> ReachesLam sig (actUThin th Zero us (eraseE fixE))
                mkRL us =
                    let lamBody = eraseE (ELam tm mp (TCon d) (lamsE (shiftLamBs (Succ Zero) bsL) (natCaseN (lamsLen Zero bsL) q r z tm2 mp2 a2 s)))
                        eqUnfold ::
                            actUThin th Zero us (substU Zero (eraseE fixE) lamBody)
                                :~: ULam (actUThin th (Succ Zero) us (eraseE (lamsE bsL unfoldedCase)))
                        eqUnfold =
                            case lamsLenTelLift Zero (Succ Zero) cbs of
                                Refl -> case eraseUnfoldNatFixN d fixE tm mp bsL q r z tm2 mp2 a2 s of
                                    Refl -> actUThinLam th Zero us (eraseE (lamsE bsL unfoldedCase))
                     in case actUThinFix th Zero us lamBody of
                            Refl -> case actUThinSubstZero th Zero us (eraseE fixE) lamBody of
                                Refl -> case eqUnfold of
                                    Refl -> MkReachesLam (actUThin th (Succ Zero) us (eraseE (lamsE bsL unfoldedCase))) (parNomStarUnroll (actUThin th (Succ Zero) us lamBody))
             in case actTyThinArrLifted th Zero sl1 tm mfA mpA (TCon d) (arrsTy cbs rB) of
                    Refl -> case actTyThinArrLifted th Zero sl2 tm mfA mpA (TCon d) (arrsTy cbs rB) of
                        Refl -> case actTyThinCon th Zero sl1 d of
                            Refl -> case actTyThinCon th Zero sl2 d of
                                Refl -> case hkFull of
                                    FKArr _ _ _ _ fkArrB _ _ ->
                                        let hkArr1 = closeSubKindType sig g w0 w th sl1 (arrsTy cbs rB) sub1 (fHasKindToHasKind fkArrB)
                                            hkArr2 = closeSubKindType sig g w0 w th sl2 (arrsTy cbs rB) sub2 (fHasKindToHasKind fkArrB)
                                         in case eqFull of
                                                MkTyEq _ Refl Refl teq -> case teq of
                                                    TEqArr _ _ _ eqArr ->
                                                        let shArr = tyShape (actTyThin th Zero sl1 (arrsTy cbs rB))
                                                            eqArr' = MkTyEq shArr Refl Refl eqArr :: TyEq sig w (actTyThin th Zero sl1 (arrsTy cbs rB)) (actTyThin th Zero sl2 (arrsTy cbs rB))
                                                         in MkFundTermRes
                                                                hk1
                                                                hk2
                                                                eqFull
                                                                ( MkSemRel
                                                                    (ShArr tm (tyShape (actTyThin th Zero sl1 mfA)) (tyShape (actTyThin th Zero sl1 mpA)) (ShCon d) shArr)
                                                                    Refl
                                                                    ( SRArr
                                                                        (mkRL (eraseCloseSub sl1))
                                                                        (mkRL (eraseCloseSub sl2))
                                                                        ( \w1 w2 ent ->
                                                                            case ent of
                                                                                MkEnt _ _ (SRGround (GroundSettlement _ decl' val r1 r2)) ->
                                                                                    case groundDeclUnique decl decl' of
                                                                                        Refl -> case val of
                                                                                            NatValue n ->
                                                                                                let srN =
                                                                                                        fixNatLoop
                                                                                                            sig
                                                                                                            w0
                                                                                                            g
                                                                                                            mctx
                                                                                                            d
                                                                                                            a
                                                                                                            tm
                                                                                                            mp
                                                                                                            cbs
                                                                                                            rB
                                                                                                            q
                                                                                                            r
                                                                                                            z
                                                                                                            tm2
                                                                                                            mp2
                                                                                                            a2
                                                                                                            s
                                                                                                            mfA
                                                                                                            mpA
                                                                                                            w
                                                                                                            th
                                                                                                            sl1
                                                                                                            sl2
                                                                                                            n
                                                                                                            lk
                                                                                                            dF
                                                                                                            ftel
                                                                                                            tbkIh
                                                                                                            nsRB
                                                                                                            hkArr1
                                                                                                            hkArr2
                                                                                                            eqArr'
                                                                                                            ok
                                                                                                            cp
                                                                                                            ( \wZ thZ slZ1 slZ2 mctxOutLoc eqOut okZ cpZ ->
                                                                                                                case telCtxAppend bsL (ETerm (TCon d) : g) w0 of
                                                                                                                    Refl -> case eqOut of
                                                                                                                        Refl -> fundTerm sig (telCtx bsL (ETerm (TCon d) : g)) mctxOutLoc w0 wZ thZ slZ1 slZ2 z (shiftTyN (Succ lenN) rB) dz okZ cpZ
                                                                                                            )
                                                                                                            ( \wS thS slS1 slS2 mctxOutLoc eqOut okS cpS ->
                                                                                                                case tbkStatus tbkIh of
                                                                                                                    Is stIhVal -> case telCtxAppend bsL (ETerm (TCon d) : g) w0 of
                                                                                                                        Refl -> case eqOut of
                                                                                                                            Refl -> fundTerm sig (ETerm (shiftTyN (Succ (Succ lenN)) (arrsTy cbs rB)) : ETerm (TCon d) : telCtx bsL (ETerm (TCon d) : g)) (stIhVal : modeOfGround tm : mctxOutLoc) w0 wS thS slS1 slS2 s (shiftTyN (Succ (Succ (Succ lenN))) rB) ds okS cpS
                                                                                                            )
                                                                                                    srExp = semRelExpandBoth sig w (actTyThin th Zero sl1 (arrsTy cbs rB)) (UApp uF1 w1) (UApp uF1 (eraseE (natValue d n))) (UApp uF2 w2) (UApp uF2 (eraseE (natValue d n))) (parNomStarAppRight uF1 r1) (parNomStarAppRight uF2 r2) srN
                                                                                                 in case srExp of MkSemRel _ Refl srRes -> srRes
                                                                        )
                                                                    )
                                                                )
        FTyFixNatR (Is d) (Is _) (Is a) (Is tm) (Is vis) (Is mp) (Is cbs) (Is rB) (Is q) (Is i) (Is co) (Is r) (Is z) (Is tm2) (Is vis2) (Is mp2) (Is a2) (Is s) (Is mpA) lk dF ftel tbkIh _ nsRB hkPi fi fco dz ds ->
            let fw = closingPairWorld sig w0 cp
                cc = worldCoerCtx fw
                sub1 = toIrrelCloseSub (closingPairLeft cp)
                sub2 = toIrrelCloseSub (closingPairRight cp)
                decl = GroundNatDecl lk
                fixE = natFixR d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s
                piFull = TPi tm vis mpA (TCon d) (arrsTy cbs rB)
                hk1 = closeSubKindType sig g w0 w th sl1 piFull sub1 (fHasKindToHasKind hkPi)
                hk2 = closeSubKindType sig g w0 w th sl2 piFull sub2 (fHasKindToHasKind hkPi)
                eqFull = lemmaKMasked sig g mctx w0 w th sl1 sl2 piFull cc sub1 sub2 (cpModeToJoinMask sig g mctx w0 w th sl1 sl2 ok cp) hkPi
                uF1 = actUThin th Zero (eraseCloseSub sl1) (eraseE fixE)
                uF2 = actUThin th Zero (eraseCloseSub sl2) (eraseE fixE)
                bsL = telLift Zero cbs
                lenN = lamsLen Zero cbs
                unfoldedCase =
                    ECaseR
                        (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) q)
                        i
                        (EVar lenN)
                        (substCo (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) co)
                        (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) r)
                        [ ECoLam i (TPro d Zero [] []) z
                        , ELamR
                            tm2
                            vis2
                            (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) mp2)
                            (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) a2)
                            ( ECoLam
                                (shiftTy Zero i)
                                (TPro d (Succ Zero) [] [TVar Zero])
                                (substE Zero (termRepl (EApp (shiftEN (Succ (Succ (Succ lenN))) fixE) (EVar (Succ Zero)))) s)
                            )
                        ]
                mkRL :: foreach (us :: List U) -> ReachesLam sig (actUThin th Zero us (eraseE fixE))
                mkRL us =
                    let lamBody = eraseE (ELamR tm vis mp (TCon d) (lamsE (shiftLamBs (Succ Zero) bsL) (natCaseR d (lamsLen Zero bsL) q i co r z tm2 vis2 mp2 a2 s)))
                        eqUnfold ::
                            actUThin th Zero us (substU Zero (eraseE fixE) lamBody)
                                :~: ULam (actUThin th (Succ Zero) us (eraseE (lamsE bsL unfoldedCase)))
                        eqUnfold =
                            case lamsLenTelLift Zero Zero cbs of
                                Refl -> case eraseUnfoldNatFixR d fixE tm vis mp bsL q i co r z tm2 vis2 mp2 a2 s of
                                    Refl -> actUThinLam th Zero us (eraseE (lamsE bsL unfoldedCase))
                     in case actUThinFix th Zero us lamBody of
                            Refl -> case actUThinSubstZero th Zero us (eraseE fixE) lamBody of
                                Refl -> case eqUnfold of
                                    Refl -> MkReachesLam (actUThin th (Succ Zero) us (eraseE (lamsE bsL unfoldedCase))) (parNomStarUnroll (actUThin th (Succ Zero) us lamBody))
             in case actTyThinPi th Zero sl1 tm vis mpA (TCon d) (arrsTy cbs rB) of
                    Refl -> case actTyThinCon th Zero sl1 d of
                        Refl ->
                            MkFundTermRes
                                hk1
                                hk2
                                eqFull
                                ( MkSemRel
                                    (ShPi tm (retClass vis) (tyShape (actTyThin th Zero sl1 mpA)) (ShCon d) (tyShape (actTyThin th (Succ Zero) sl1 (arrsTy cbs rB))))
                                    Refl
                                    ( SRPi
                                        decl
                                        (mkRL (eraseCloseSub sl1))
                                        (mkRL (eraseCloseSub sl2))
                                        ( \w1 w2 _ _ val r1 r2 ->
                                            case val of
                                                NatValue n ->
                                                    let srN =
                                                            fixNatRLoop
                                                                sig
                                                                w0
                                                                g
                                                                mctx
                                                                d
                                                                a
                                                                tm
                                                                vis
                                                                mp
                                                                cbs
                                                                rB
                                                                q
                                                                i
                                                                co
                                                                r
                                                                z
                                                                tm2
                                                                vis2
                                                                mp2
                                                                a2
                                                                s
                                                                mpA
                                                                w
                                                                th
                                                                sl1
                                                                sl2
                                                                n
                                                                lk
                                                                dF
                                                                ftel
                                                                tbkIh
                                                                nsRB
                                                                hkPi
                                                                fi
                                                                fco
                                                                ok
                                                                cp
                                                                ( \wC thC slC1 slC2 mctxOutLoc eqOut okC cpC ->
                                                                    case telCtxAppend bsL (ERet (TCon d) : g) w0 of
                                                                        Refl -> case eqOut of
                                                                            Refl -> fundCo sig (telCtx bsL (ERet (TCon d) : g)) mctxOutLoc w0 wC thC slC1 slC2 co i (TVar lenN) fco okC cpC
                                                                )
                                                                ( \wZ thZ slZ1 slZ2 mctxOutLoc eqOut okZ cpZ ->
                                                                    case telCtxAppend bsL (ERet (TCon d) : g) w0 of
                                                                        Refl -> case eqOut of
                                                                            Refl -> fundTerm sig (ECoer i (TPro d Zero [] []) : telCtx bsL (ERet (TCon d) : g)) (VSCoer : mctxOutLoc) w0 wZ thZ slZ1 slZ2 z (shiftTyN (Succ lenN) rB) dz okZ cpZ
                                                                )
                                                                ( \wS thS slS1 slS2 mctxOutLoc eqOut okS cpS ->
                                                                    case tbkStatus tbkIh of
                                                                        Is stIhVal -> case telCtxAppend bsL (ERet (TCon d) : g) w0 of
                                                                            Refl -> case eqOut of
                                                                                Refl -> fundTerm sig (ETerm (shiftTy Zero (instTm (shiftIhTy (Succ (Succ lenN)) (arrsTy cbs rB)) (EVar Zero))) : ECoer (shiftTy Zero i) (TPro d (Succ Zero) [] [TVar Zero]) : ERet (TCon d) : telCtx bsL (ERet (TCon d) : g)) (stIhVal : VSCoer : modeOfGround tm : mctxOutLoc) w0 wS thS slS1 slS2 s (shiftTyN (Succ (Succ (Succ lenN))) rB) ds okS cpS
                                                                )
                                                        srExp = semRelExpandBoth sig w (instTm (actTyThin th (Succ Zero) sl1 (arrsTy cbs rB)) (natValue d n)) (UApp uF1 w1) (UApp uF1 (eraseE (natValue d n))) (UApp uF2 w2) (UApp uF2 (eraseE (natValue d n))) (parNomStarAppRight uF1 r1) (parNomStarAppRight uF2 r2) srN
                                                     in case srExp of
                                                            MkSemRel _ eqShRes srRes ->
                                                                case eqShRes of
                                                                    Refl -> case tyShapeInstTmGround (actTyThin th (Succ Zero) sl1 (arrsTy cbs rB)) (natValue d n) val of
                                                                        Refl -> srRes
                                        )
                                    )
                                )

-- | Helper for 'FCCall': step a semantically related function across a list of 'FCallArgs' to produce 'IdxEq' on the result.
fundCallArgs ::
    foreach
        (sig :: Sig)
        (g :: List Entry)
        (mctx :: ModeCtx)
        (w0 :: List Entry)
        (w :: List Entry)
        (th :: Thin)
        (sl1 :: List CloseItem)
        (sl2 :: List CloseItem)
        (fTy :: Ty)
        (kos :: List Co)
        (ts1 :: List Ty)
        (ts2 :: List Ty)
        (resTy :: Ty)
        (uAcc1 :: U)
        (uAcc2 :: U) ->
    FCallArgs sig (appendCtx g w0) (appendModeCtx mctx (coerModeCtx w0)) fTy kos ts1 ts2 resTy ->
    CPModeOk sig g mctx w0 w th sl1 sl2 ->
    ClosingPair sig g w0 w th sl1 sl2 ->
    SemRel sig w (actTyThin th Zero sl1 fTy) uAcc1 uAcc2 ->
    IdxEq
        sig
        (KVal resTy)
        (applyU uAcc1 (eraseEs (actEsThin th Zero sl1 (unreflects ts1))))
        (applyU uAcc2 (eraseEs (actEsThin th Zero sl1 (unreflects ts2))))
fundCallArgs sig _ _ w0 w th sl1 _ resTy [] [] [] _ uAcc1 uAcc2 (FCANil ik) _ cp sr =
    let fw = closingPairWorld sig w0 cp
     in case ik of
            IKFData decl -> case groundDeclIdxIs decl of
                Is d -> case actTyThinCon th Zero sl1 d of
                    Refl -> semRelToIdxEqData sig d uAcc1 uAcc2 decl sr
            IKFFun decl1 decl2 -> case (groundDeclIdxIs decl1, groundDeclIdxIs decl2) of
                (Is d1, Is d2) -> case actTyThinArrLifted th Zero sl1 ModeL (TTm (EMatch Unmatchable)) TMultMany (TCon d1) (TCon d2) of
                    Refl -> case actTyThinMatchFlag th Zero sl1 Unmatchable of
                        Refl -> case actTyThinMultMany th Zero sl1 of
                            Refl -> case actTyThinCon th Zero sl1 d1 of
                                Refl -> case actTyThinCon th Zero sl1 d2 of
                                    Refl -> semRelToIdxEqFun sig w d1 d2 uAcc1 uAcc2 fw decl1 decl2 sr
            IKFMatch -> case actTyThinMatchTy th Zero sl1 of Refl -> case sr of MkSemRel _ Refl s -> case s of {}
            IKFMult -> case actTyThinMultTy th Zero sl1 of Refl -> case sr of MkSemRel _ Refl s -> case s of {}
fundCallArgs sig g mctx w0 w th sl1 sl2 (TArr tm mf mp _ _ (TCon d) b) (co : kos) (t1 : ts1) (t2 : ts2) resTy uAcc1 uAcc2 (FCAConsArr decl fco dt1 dt2 eqRef1 eqRef2 rest) ok cp sr =
    let eqArg = fundCo sig g mctx w0 w th sl1 sl2 co t1 t2 fco ok cp
     in case fundTerm sig g mctx w0 w th sl1 sl1 (unreflect t1) (TCon d) dt1 (cpModeDiagLeft ok) (closingPairDiagLeft sig w0 w cp) of
            MkFundTermRes hk1 _ _ sr1 ->
                case fundTerm sig g mctx w0 w th sl1 sl1 (unreflect t2) (TCon d) dt2 (cpModeDiagLeft ok) (closingPairDiagLeft sig w0 w cp) of
                    MkFundTermRes hk2 _ _ _ ->
                        let e1 = actEThin th Zero sl1 (unreflect t1)
                            e2 = actEThin th Zero sl1 (unreflect t2)
                            de1 = closeSubTy sig g w0 w th sl1 (unreflect t1) (closingPairLeft cp) (fHasTypeToHasType dt1)
                            de2 = closeSubTy sig g w0 w th sl1 (unreflect t2) (closingPairLeft cp) (fHasTypeToHasType dt2)
                         in case actTyThinArrLifted th Zero sl1 tm mf mp (TCon d) b of
                                Refl -> case actTyThinCon th Zero sl1 d of
                                    Refl -> case sr of
                                        MkSemRel _ Refl (SRArr _ _ fBody) -> case sr1 of
                                            MkSemRel _ Refl (SRGround gs1@(GroundSettlement _ decl1 _ _ _)) ->
                                                case groundDeclUnique decl decl1 of
                                                    Refl -> case symEqLocal eqRef1 of
                                                        Refl -> case symEqLocal eqRef2 of
                                                            Refl -> case actTyThinReflect th Zero sl1 (unreflect t1) of
                                                                Refl -> case actTyThinReflect th Zero sl1 (unreflect t2) of
                                                                    Refl -> case tyShapeReflectTyped e1 de1 Refl of
                                                                        Refl -> case tyShapeReflectTyped e2 de2 Refl of
                                                                            Refl -> case eqArg of
                                                                                MkTyEq _ Refl Refl (TEqLeaf _ _ lrArg) ->
                                                                                    let hkT1 = reflectKind sig w e1 de1 (liftedResult (idxKindFHasKindLocal (IKFData decl)))
                                                                                        idxArg = leafToIdxEq sig (reflect e1) (reflect e2) (IKFData decl) hkT1 lrArg
                                                                                     in case eraseReflect e1 of
                                                                                            Refl -> case eraseReflect e2 of
                                                                                                Refl -> case eraseActEThin th Zero sl1 (unreflect t1) of
                                                                                                    Refl ->
                                                                                                        let srArg = idxEqToSemRelData sig w d (eraseE e1) (eraseE e2) decl gs1 idxArg
                                                                                                            ew1 = MkEntWitness w [] e1 (TCon d) WWId hk1 de1 Refl (tyEqRefl sig w (TCon d)) Refl
                                                                                                            ew2 = MkEntWitness w [] e2 (TCon d) WWId hk2 de2 Refl (tyEqRefl sig w (TCon d)) Refl
                                                                                                            srNext = case srArg of
                                                                                                                MkSemRel _ Refl srArgAt ->
                                                                                                                    MkSemRel (tyShape (actTyThin th Zero sl1 b)) Refl (fBody (eraseE e1) (eraseE e2) (MkEnt ew1 ew2 srArgAt))
                                                                                                         in fundCallArgs sig g mctx w0 w th sl1 sl2 b kos ts1 ts2 resTy (UApp uAcc1 (eraseE e1)) (UApp uAcc2 (eraseE e2)) rest ok cp srNext

-- | Helper: recover the result 'IdxKindF' from 'FCallArgs'.
fCallArgsResIdx :: FCallArgs sig g mctx fTy kos ts1 ts2 resTy -> IdxKindF sig (KVal resTy)
fCallArgsResIdx (FCANil ik) = ik
fCallArgsResIdx (FCAConsArr _ _ _ _ _ _ rest) = fCallArgsResIdx rest

-- | Helper: recover the runtime result type @resTy@ from an 'IdxKindF'.
idxKindFResTy :: IdxKindF sig (KVal resTy) -> Is resTy
idxKindFResTy (IKFData decl) = case groundDeclIdxIs decl of Is d -> Is (TCon d)
idxKindFResTy (IKFFun decl1 decl2) = case (groundDeclIdxIs decl1, groundDeclIdxIs decl2) of
    (Is d1, Is d2) -> Is (TArr ModeL (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TCon d1) (TCon d2))
idxKindFResTy IKFMatch = Is TMatchability
idxKindFResTy IKFMult = Is TMultiplicity

-- | Fundamental Lemma (@T-sem@) for fragment-F nominal coercions ('FCoHas', single-sided at @sl1@).
fundCo ::
    foreach
        (sig :: Sig)
        (g :: List Entry)
        (mctx :: ModeCtx)
        (w0 :: List Entry)
        (w :: List Entry)
        (th :: Thin)
        (sl1 :: List CloseItem)
        (sl2 :: List CloseItem)
        (co :: Co)
        (t1 :: Ty)
        (t2 :: Ty) ->
    FCoHas sig (appendCtx g w0) (appendModeCtx mctx (coerModeCtx w0)) co t1 t2 ->
    CPModeOk sig g mctx w0 w th sl1 sl2 ->
    ClosingPair sig g w0 w th sl1 sl2 ->
    TyEq sig w (actTyThin th Zero sl1 t1) (actTyThin th Zero sl1 t2)
fundCo sig _ _ _ w th sl1 _ (CoRefl t) _ _ (FCRefl _) _ _ =
    tyEqRefl sig w (actTyThin th Zero sl1 t)
fundCo sig g mctx w0 w th sl1 sl2 (CoSym c) t2 t1 (FCSym fc) ok cp =
    let cc = worldCoerCtx (closingPairWorld sig w0 cp)
     in tyEqSym sig w (actTyThin th Zero sl1 t1) (actTyThin th Zero sl1 t2) cc (fundCo sig g mctx w0 w th sl1 sl2 c t1 t2 fc ok cp)
fundCo sig g mctx w0 w th sl1 sl2 (CoTrans c1 c2) t1 t3 (FCTrans fc1 fc2) ok cp =
    case coEnds sig (appendCtx g w0) c1 (fCoHasToCoHas fc1) of
        Is2 _ t2 ->
            let cc = worldCoerCtx (closingPairWorld sig w0 cp)
                eq1 = fundCo sig g mctx w0 w th sl1 sl2 c1 t1 t2 fc1 ok cp
                eq2 = fundCo sig g mctx w0 w th sl1 sl2 c2 t2 t3 fc2 ok cp
             in tyEqTrans sig w (actTyThin th Zero sl1 t1) (actTyThin th Zero sl1 t2) (actTyThin th Zero sl1 t3) cc eq1 eq2
fundCo sig g _ w0 w th sl1 sl2 (CoVar x) t1 t2 (FCVar lk) _ cp =
    case closingPairLookup sig g w0 w th sl1 sl2 x (ECoer t1 t2) cp lk of
        CHitCoer _ _ eqLR -> eqLR
fundCo sig g mctx w0 w th sl1 sl2 (CoCon d [cK, cL, cR]) _ _ (FCConEq _ fcK fcL fcR _ _) ok cp =
    case coEnds sig (appendCtx g w0) cK (fCoHasToCoHas fcK) of
        Is2 k1 k2 -> case coEnds sig (appendCtx g w0) cL (fCoHasToCoHas fcL) of
            Is2 l1 l2 -> case coEnds sig (appendCtx g w0) cR (fCoHasToCoHas fcR) of
                Is2 r1 r2 ->
                    let eqK = fundCo sig g mctx w0 w th sl1 sl2 cK k1 k2 fcK ok cp
                        eqL = fundCo sig g mctx w0 w th sl1 sl2 cL l1 l2 fcL ok cp
                        eqR = fundCo sig g mctx w0 w th sl1 sl2 cR r1 r2 fcR ok cp
                     in case actTyThinEq3 th Zero sl1 d k1 l1 r1 of
                            Refl -> case actTyThinEq3 th Zero sl1 d k2 l2 r2 of
                                Refl -> tyEqConApp sig w d [actTyThin th Zero sl1 k1, actTyThin th Zero sl1 l1, actTyThin th Zero sl1 r1] [actTyThin th Zero sl1 k2, actTyThin th Zero sl1 l2, actTyThin th Zero sl1 r2] (TECons eqK (TECons eqL (TECons eqR TENil)))
fundCo sig g mctx w0 w th sl1 sl2 (CoPro d i ps kos) _ _ (FCPro decl fargs h1 h2) ok cp =
    case ps of
        [] -> case fargs of
            FProCoNil ->
                case actTyThinProNil th Zero sl1 d i of
                    Refl -> tyEqRefl sig w (TPro d i [] [])
            FProCoNat declN fc hn1 hn2 ->
                case kos of
                    c0 : kosRest -> case kosRest of
                        [] -> case groundDeclIdxIs declN of
                            Is d1 -> case coEnds sig (appendCtx g w0) c0 (fCoHasToCoHas fc) of
                                Is2 n1 n2 ->
                                    let sub1 = toIrrelCloseSub (closingPairLeft cp)
                                        eqN = fundCo sig g mctx w0 w th sl1 sl2 c0 n1 n2 fc ok cp
                                     in case actTyThinProOne th Zero sl1 d i n1 of
                                            Refl -> case actTyThinProOne th Zero sl1 d i n2 of
                                                Refl ->
                                                    let hkN1 = closeSubKindIdx sig g w0 w th sl1 n1 (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon d1)) (IKFData declN) sub1 hn1
                                                        hkP1 = closeSubKindIdx sig g w0 w th sl1 (TPro d i [] [n1]) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon d)) (IKFData decl) sub1 h1
                                                        hkP2 = closeSubKindIdx sig g w0 w th sl1 (TPro d i [] [n2]) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon d)) (IKFData decl) sub1 h2
                                                     in case hasKindDataIdxIsLeaf sig (actTyThin th Zero sl1 n1) hkN1 of
                                                            Refl -> case eqN of
                                                                MkTyEq _ Refl Refl (TEqLeaf _ _ lrN) ->
                                                                    case leafToIdxEq sig (actTyThin th Zero sl1 n1) (actTyThin th Zero sl1 n2) (IKFData declN) hkN1 lrN of
                                                                        IEData declN' obsN ->
                                                                            case groundDeclUnique declN declN' of
                                                                                Refl ->
                                                                                    MkTyEq
                                                                                        ShLeaf
                                                                                        Refl
                                                                                        Refl
                                                                                        ( TEqLeaf
                                                                                            Refl
                                                                                            Refl
                                                                                            ( LeafIdx
                                                                                                (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon d))
                                                                                                (IKFData decl)
                                                                                                hkP1
                                                                                                hkP2
                                                                                                (kindAgreeSame hkP1 hkP2)
                                                                                                (IEData decl (allObsConCong sig (Succ d) i [eraseTy (actTyThin th Zero sl1 n1)] [eraseTy (actTyThin th Zero sl1 n2)] (AOLCons obsN AOLNil)))
                                                                                            )
                                                                                        )
fundCo sig g _ w0 w th sl1 _ (CoStep e e') _ _ (FCStep ik st d' d) ok cp =
    let fw = closingPairWorld sig w0 cp
        cc = worldCoerCtx fw
        fw0 = closingPairBaseWorld cp
        sub1 = toIrrelCloseSub (closingPairLeft cp)
     in case idxKindFResTy ik of
            Is a -> case cpModeRelCtx ok (worldCoerCtx fw0) of
                Refl -> case coerCtxRel cc of
                    Refl -> case closedKindActThin th Zero sl1 (idxKindFToClosed ik) of
                        Refl -> case idxKindFActThinTy th Zero sl1 a ik of
                            Refl -> case stepReflectLocal e st of
                                Refl -> case actTyThinReflect th Zero sl1 e of
                                    Refl -> case actTyThinTmLocal th Zero sl1 e of
                                        Refl ->
                                            let de1 = closeSubTy sig g w0 w th sl1 e sub1 d
                                                de'1 = closeSubTy sig g w0 w th sl1 e' sub1 d'
                                                hk1 = KTm de1 (liftedResult (idxKindFHasKindLocal ik)) Refl :: HasKind sig w (TTm (actEThin th Zero sl1 e)) (KVal a)
                                                hk2 = reflectKind sig w (actEThin th Zero sl1 e') de'1 (liftedResult (idxKindFHasKindLocal ik))
                                                jStep = joinNomStar (stepParNom sig e st)
                                                jClosed = joinNomActUThin th Zero (eraseCloseSub sl1) (eraseE e) (eraseE e') jStep
                                             in case actTyThinReflect th Zero sl1 e' of
                                                    Refl -> case eraseActEThin th Zero sl1 e of
                                                        Refl -> case eraseActEThin th Zero sl1 e' of
                                                            Refl -> case eraseReflect (actEThin th Zero sl1 e') of
                                                                Refl ->
                                                                    tyEqFromJoinKinded
                                                                        sig
                                                                        w
                                                                        (TTm (actEThin th Zero sl1 e))
                                                                        (reflect (actEThin th Zero sl1 e'))
                                                                        cc
                                                                        (kindAgreeSame hk1 hk2)
                                                                        jClosed
                                                                        Refl
                                                                        (tyShapeReflectTyped (actEThin th Zero sl1 e') de'1 (idxKindNotSize ik))
fundCo sig g mctx w0 w th sl1 sl2 (CoCall f kos) _ _ (FCCall df fargs d1 d2) ok cp =
    case typeOfD sig (appendCtx g w0) f (fHasTypeToHasType df) of
        Is fTy -> case fCallArgsTs sig (appendCtx g w0) kos fargs of
            Is2 ts1 ts2 ->
                let ik = fCallArgsResIdx fargs
                 in case idxKindFResTy ik of
                        Is resTy ->
                            case fundTerm sig g mctx w0 w th sl1 sl1 f fTy df (cpModeDiagLeft ok) (closingPairDiagLeft sig w0 w cp) of
                                MkFundTermRes _ _ _ srF ->
                                    let fw0 = closingPairBaseWorld cp
                                        sub1 = toIrrelCloseSub (closingPairLeft cp)
                                        idxEq = fundCallArgs sig g mctx w0 w th sl1 sl2 fTy kos ts1 ts2 resTy (actUThin th Zero (eraseCloseSub sl1) (eraseE f)) (actUThin th Zero (eraseCloseSub sl1) (eraseE f)) fargs ok cp srF
                                     in case cpModeRelCtx ok (worldCoerCtx fw0) of
                                            Refl -> case closedKindActThin th Zero sl1 (idxKindFToClosed ik) of
                                                Refl -> case idxKindFActThinTy th Zero sl1 resTy ik of
                                                    Refl ->
                                                        let de1 = closeSubTy sig g w0 w th sl1 (applyArgs f (unreflects ts1)) sub1 d1
                                                            de2 = closeSubTy sig g w0 w th sl1 (applyArgs f (unreflects ts2)) sub1 d2
                                                            hk1 = reflectKind sig w (actEThin th Zero sl1 (applyArgs f (unreflects ts1))) de1 (liftedResult (idxKindFHasKindLocal ik))
                                                            hk2 = reflectKind sig w (actEThin th Zero sl1 (applyArgs f (unreflects ts2))) de2 (liftedResult (idxKindFHasKindLocal ik))
                                                         in case actTyThinReflect th Zero sl1 (applyArgs f (unreflects ts1)) of
                                                                Refl -> case actTyThinReflect th Zero sl1 (applyArgs f (unreflects ts2)) of
                                                                    Refl -> case actEThinApplyArgs th Zero sl1 f (unreflects ts1) of
                                                                        Refl -> case actEThinApplyArgs th Zero sl1 f (unreflects ts2) of
                                                                            Refl -> case eraseReflect (applyArgs (actEThin th Zero sl1 f) (actEsThin th Zero sl1 (unreflects ts1))) of
                                                                                Refl -> case eraseReflect (applyArgs (actEThin th Zero sl1 f) (actEsThin th Zero sl1 (unreflects ts2))) of
                                                                                    Refl -> case eraseApplyArgs (actEThin th Zero sl1 f) (actEsThin th Zero sl1 (unreflects ts1)) of
                                                                                        Refl -> case eraseApplyArgs (actEThin th Zero sl1 f) (actEsThin th Zero sl1 (unreflects ts2)) of
                                                                                            Refl -> case eraseActEThin th Zero sl1 f of
                                                                                                Refl ->
                                                                                                    let s1 = tyShapeReflectTyped (applyArgs (actEThin th Zero sl1 f) (actEsThin th Zero sl1 (unreflects ts1))) de1 (idxKindNotSize ik)
                                                                                                        s2 = tyShapeReflectTyped (applyArgs (actEThin th Zero sl1 f) (actEsThin th Zero sl1 (unreflects ts2))) de2 (idxKindNotSize ik)
                                                                                                     in MkTyEq ShLeaf s1 s2 (TEqLeaf s1 s2 (LeafIdx (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) resTy) ik hk1 hk2 (kindAgreeSame hk1 hk2) idxEq))
fundCo sig g mctx w0 w th sl1 sl2 (CoCoArr e1 e2 b) (TCoArr k1 k1' t1 s1 b1) (TCoArr k2 k2' t2 s2 _) (FCCoArr _ _ _ _ ht1 hs1 _ _ hb1 hb2 _ _ fe1 fe2 fb dv) ok cp =
    case coEnds sig (ECoer t1 s1 : appendCtx g w0) b (fCoHasToCoHas fb) of
        Is2 _ b2 ->
            case actEntryThinCoer th Zero sl1 t1 s1 of
                Refl ->
                    let fw = closingPairWorld sig w0 cp
                        cc = worldCoerCtx fw
                        sub1 = toIrrelCloseSub (closingPairLeft cp)
                        eqE1 = fundCo sig g mctx w0 w th sl1 sl2 e1 t1 t2 fe1 ok cp
                        eqE2 = fundCo sig g mctx w0 w th sl1 sl2 e2 s1 s2 fe2 ok cp
                        t1' = actTyThin th Zero sl1 t1
                        s1' = actTyThin th Zero sl1 s1
                        t2' = actTyThin th Zero sl1 t2
                        s2' = actTyThin th Zero sl1 s2
                        b1' = actTyThin th (Succ Zero) sl1 b1
                        b2' = actTyThin th (Succ Zero) sl1 b2
                        e1' = actCoThin th Zero sl1 e1
                        e2' = actCoThin th Zero sl1 e2
                        hkT1 = closeSubKind sig g w0 w th sl1 t1 sub1 (fHasKindToHasKind ht1)
                        hkS1 = closeSubKind sig g w0 w th sl1 s1 sub1 (fHasKindToHasKind hs1)
                        hkB1 = closeSubKindTypeAt1 sig g w0 w th sl1 (ECoer t1 s1) b1 sub1 (fHasKindToHasKind hb1)
                        hkB2 = closeSubKindTypeAt1 sig g w0 w th sl1 (ECoer t1 s1) b2 sub1 (fHasKindToHasKind hb2)
                        nv1 = coerNoVarKindTop sig hkB1
                        dcE1 = closeSubCo sig g w0 w th sl1 e1 (closingPairLeft cp) (fCoHasToCoHas fe1)
                        dcE2 = closeSubCo sig g w0 w th sl1 e2 (closingPairLeft cp) (fCoHasToCoHas fe2)
                        cTrans = CoTrans (CoTrans (shiftCo Zero e1') (CoVar Zero)) (CoSym (shiftCo Zero e2'))
                        dcTrans = CTrans (CTrans (coerWkCo sig w e1' (coerWkTop t2' s2' w) dcE1) (CVar EHere)) (CSym (coerWkCo sig w e2' (coerWkTop t2' s2' w) dcE2))
                        hkB2Shift = kindWk sig (Succ Zero) (ECoer t1' s1' : w) b2' (InsS InsZ) hkB2
                        hkB2Inst = kindSubst sig Zero (ECoer (shiftTy Zero t1') (shiftTy Zero s1') : ECoer t2' s2' : w) (ECoer t2' s2' : w) (RANom cTrans) (ETy unitBody) (shiftTy (Succ Zero) b2') (SZ (Is (ECoer (shiftTy Zero t1') (shiftTy Zero s1'))) (HitCoer (Is cTrans) dcTrans)) hkB2Shift
                        nv2 = coerNoVarKindTop sig hkB2Inst
                        eqShapeB = fCoHasDevoidShape sig [ECoer t1 s1] g mctx w0 w th sl1 sl2 b b1 b2 (CoerCtxCons CoerCtxNil) dv fb ok cp
                     in case actTyThinCoArr th Zero sl1 k1 k1' t1 s1 b1 of
                            Refl -> case actTyThinCoArr th Zero sl1 k2 k2' t2 s2 (instCo (shiftTy (Succ Zero) b2) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2)))) of
                                Refl -> case actTyThinFCCoArrBody th sl1 b2 e1 e2 of
                                    Refl -> case eqE1 of
                                        MkTyEq sh1 Refl Refl eqE1At -> case eqE2 of
                                            MkTyEq sh2 Refl Refl eqE2At ->
                                                case eraseShiftTy (Succ Zero) b2' of
                                                    Refl -> case tyShapeInstCo (shiftTy (Succ Zero) b2') cTrans (noVarZeroShiftAt1 (eraseTy b2') (coerNoVarKindTop sig hkB2)) of
                                                        Refl -> case tyShapeShift (Succ Zero) b2' of
                                                            Refl ->
                                                                MkTyEq
                                                                    (ShCoArr sh1 sh2 (tyShape b1'))
                                                                    Refl
                                                                    (case eqShapeB of Refl -> Refl)
                                                                    ( TEqCoArr
                                                                        nv1
                                                                        nv2
                                                                        eqE1At
                                                                        eqE2At
                                                                        ( \Refl wk2 eqTS1' c1 c2 dc1 dc2 ->
                                                                            case thinOfWk wk2 of
                                                                                Is th2 -> case coerWkTargetIs w wk2 of
                                                                                    Is w' ->
                                                                                        let cc' = coerWkCtx wk2 cc
                                                                                            eqTS1 = tyEqStrengthenWk sig w w' th2 t1' s1' cc wk2 (MkTyEq sh1 (tyShapeShiftThin th2 t1') (tyShapeShiftThin th2 s1') eqTS1')
                                                                                            we1 = NomEntry hkT1 hkS1
                                                                                            wPlus = ECoer t1' s1' : w
                                                                                            thP = appendThin th [Zero]
                                                                                            t1'' = shiftTyThin th2 t1'
                                                                                            s1'' = shiftTyThin th2 s1'
                                                                                            e1'' = shiftCoThin th2 e1'
                                                                                            e2'' = shiftCoThin th2 e2'
                                                                                            thFull = appendThin th2 [Zero]
                                                                                            c1'' = shiftCo Zero c1
                                                                                         in let w'' = ECoer t1'' s1'' : w'
                                                                                                thAll = appendThin th thFull
                                                                                                c3 = CoTrans (CoTrans e1'' c2) (CoSym e2'')
                                                                                                wwTop = worldWkTop t1' s1' w we1 eqTS1
                                                                                                wkFull = coerWkComp wk2 (coerWkTop t1'' s1'' w')
                                                                                                dcE1'' = coerWkCo sig w e1' wk2 dcE1
                                                                                                dcE2'' = coerWkCo sig w e2' wk2 dcE2
                                                                                             in let wkTop = worldWkToCoerWk wwTop
                                                                                                    c3'' = shiftCo Zero c3
                                                                                                    cc'' = CoerCtxCons cc' :: CoerCtx w''
                                                                                                    cpDiag = closingPairDiagLeft sig w0 w cp
                                                                                                    okDiag = cpModeDiagLeft ok
                                                                                                    cpPlus = closingPairWk sig g w0 w wPlus th [Zero] sl1 sl1 wwTop cpDiag
                                                                                                    okPlus = cpModeWk sig g mctx w0 w wPlus th [Zero] sl1 sl1 wwTop okDiag
                                                                                                    hkT1P = coerWkKind sig w t1' wkTop hkT1
                                                                                                    hkS1P = coerWkKind sig w s1' wkTop hkS1
                                                                                                    eqTS1P = tyEqWk sig w wPlus [Zero] t1' s1' cc wkTop eqTS1
                                                                                                    er0 = ERelCoer (shiftTy Zero t1') (shiftTy Zero s1') (shiftTy Zero t1') (shiftTy Zero s1') (CoVar Zero) (CoVar Zero) hkT1P hkS1P hkT1P hkS1P (CVar EHere) (CVar EHere) (tyEqRefl sig wPlus (shiftTy Zero t1')) (tyEqRefl sig wPlus (shiftTy Zero s1')) eqTS1P
                                                                                                    sub1'' = closeSubWk sig g w0 w th sl1 sub1 wkFull
                                                                                                    dc1'' = coerWkCo sig w' c1 (coerWkTop t1'' s1'' w') dc1
                                                                                                    dc3 = CTrans (CTrans dcE1'' dc2) (CSym dcE2'')
                                                                                                    dc3'' = coerWkCo sig w' c3 (coerWkTop t1'' s1'' w') dc3
                                                                                                    jMaskAll = joinAtMaskDiagShift thFull sl1 (cpModeLeftJoinMask sig g mctx w0 w th sl1 sl2 ok cp)
                                                                                                 in case liftThinNZero thFull of
                                                                                                        Refl -> case liftThinNZero [Zero] of
                                                                                                            Refl -> case shiftEntryThinCoer th2 t1' s1' of
                                                                                                                Refl -> case actTyThinWkZero th sl1 t1 of
                                                                                                                    Refl -> case actTyThinWkZero th sl1 s1 of
                                                                                                                        Refl -> case actEntryThinCoer thP Zero (shiftCloseSubThin [Zero] sl1) t1 s1 of
                                                                                                                            Refl -> case shiftTyThinAppendOne th2 Zero t1' of
                                                                                                                                Refl -> case shiftTyThinAppendOne th2 Zero s1' of
                                                                                                                                    Refl -> case actTyThinWk th thFull Zero sl1 t1 of
                                                                                                                                        Refl -> case actTyThinWk th thFull Zero sl1 s1 of
                                                                                                                                            Refl -> case actEntryThinCoer thAll Zero (shiftCloseSubThin thFull sl1) t1 s1 of
                                                                                                                                                Refl ->
                                                                                                                                                    let wkLift = coerWkLift (ECoer t1' s1') wk2
                                                                                                                                                        cpExt = CPCons (ECoer t1 s1) cpPlus er0
                                                                                                                                                        okExt = CPModeCoer okPlus
                                                                                                                                                        eqBPlus = fundCo sig (ECoer t1 s1 : g) (VSCoer : mctx) w0 wPlus thP (MkCloseItem (RANom (CoVar Zero)) (ETy unitBody) : shiftCloseSubThin [Zero] sl1) (MkCloseItem (RANom (CoVar Zero)) (ETy unitBody) : shiftCloseSubThin [Zero] sl1) b b1 b2 fb okExt cpExt
                                                                                                                                                        sA1 = CSCons (Is (ECoer t1 s1)) sub1'' (CHCoer (Is c1'') dc1'')
                                                                                                                                                        sB0 = CSCons (Is (ECoer t1 s1)) sub1'' (CHCoer (Is (CoVar Zero)) (CVar EHere))
                                                                                                                                                        sB3 = CSCons (Is (ECoer t1 s1)) sub1'' (CHCoer (Is c3'') dc3'')
                                                                                                                                                        eqL = lemmaKMasked sig (ECoer t1 s1 : g) (VSCoer : mctx) w0 w'' thAll (MkCloseItem (RANom c1'') (ETy unitBody) : shiftCloseSubThin thFull sl1) (MkCloseItem (RANom (CoVar Zero)) (ETy unitBody) : shiftCloseSubThin thFull sl1) b1 cc'' sA1 sB0 (JAMTrue joinNomRefl jMaskAll) hb1
                                                                                                                                                        eqR = lemmaKMasked sig (ECoer t1 s1 : g) (VSCoer : mctx) w0 w'' thAll (MkCloseItem (RANom (CoVar Zero)) (ETy unitBody) : shiftCloseSubThin thFull sl1) (MkCloseItem (RANom c3'') (ETy unitBody) : shiftCloseSubThin thFull sl1) b2 cc'' sB0 sB3 (JAMTrue joinNomRefl jMaskAll) hb2
                                                                                                                                                     in case shiftTyThinFCCoArrBody th2 b2' e1' e2' of
                                                                                                                                                            Refl -> case instCoTransCancel (shiftTyThin (liftThin th2) b2') (CoTrans (CoTrans (shiftCo Zero e1'') (CoVar Zero)) (CoSym (shiftCo Zero e2''))) c2 of
                                                                                                                                                                Refl -> case substShiftCoZero (coerRepl c2) e1'' of
                                                                                                                                                                    Refl -> case substShiftCoZero (coerRepl c2) e2'' of
                                                                                                                                                                        Refl -> case actTyThinConsInstCo thP (CoVar Zero) (shiftCloseSubThin [Zero] sl1) b1 of
                                                                                                                                                                            Refl -> case actTyThinConsInstCo thP (CoVar Zero) (shiftCloseSubThin [Zero] sl1) b2 of
                                                                                                                                                                                Refl -> case actTyThinWkSuccZero th sl1 b1 of
                                                                                                                                                                                    Refl -> case actTyThinWkSuccZero th sl1 b2 of
                                                                                                                                                                                        Refl ->
                                                                                                                                                                                            let b1P = instCo (shiftTy (Succ Zero) b1') (CoVar Zero)
                                                                                                                                                                                                b2P = instCo (shiftTy (Succ Zero) b2') (CoVar Zero)
                                                                                                                                                                                                eqBMid = tyEqWk sig wPlus w'' (liftThin th2) b1P b2P (CoerCtxCons cc) wkLift eqBPlus
                                                                                                                                                                                             in case actTyThinConsInstCo thAll c1'' (shiftCloseSubThin thFull sl1) b1 of
                                                                                                                                                                                                    Refl -> case actTyThinConsInstCo thAll (CoVar Zero) (shiftCloseSubThin thFull sl1) b1 of
                                                                                                                                                                                                        Refl -> case actTyThinConsInstCo thAll (CoVar Zero) (shiftCloseSubThin thFull sl1) b2 of
                                                                                                                                                                                                            Refl -> case actTyThinConsInstCo thAll c3'' (shiftCloseSubThin thFull sl1) b2 of
                                                                                                                                                                                                                Refl -> case actTyThinWk th thFull (Succ Zero) sl1 b1 of
                                                                                                                                                                                                                    Refl -> case actTyThinWk th thFull (Succ Zero) sl1 b2 of
                                                                                                                                                                                                                        Refl -> case liftThinNSucc Zero thFull of
                                                                                                                                                                                                                            Refl -> case liftThinAppendLocal2 th2 [Zero] of
                                                                                                                                                                                                                                Refl -> case shiftTyThinAppendOne (liftThin th2) (Succ Zero) b1' of
                                                                                                                                                                                                                                    Refl -> case shiftTyThinAppendOne (liftThin th2) (Succ Zero) b2' of
                                                                                                                                                                                                                                        Refl -> case shiftTyInstCoZero (shiftTyThin (liftThin th2) b1') c1 of
                                                                                                                                                                                                                                            Refl -> case shiftTyInstCoZero (shiftTyThin (liftThin th2) b2') c3 of
                                                                                                                                                                                                                                                Refl -> case shiftTyThinInstCo (liftThin th2) (shiftTy (Succ Zero) b1') (CoVar Zero) of
                                                                                                                                                                                                                                                    Refl -> case shiftTyThinInstCo (liftThin th2) (shiftTy (Succ Zero) b2') (CoVar Zero) of
                                                                                                                                                                                                                                                        Refl -> case shiftTyThinShiftAt1 th2 b1' of
                                                                                                                                                                                                                                                            Refl -> case shiftTyThinShiftAt1 th2 b2' of
                                                                                                                                                                                                                                                                Refl -> case shiftCoThinLiftVarZero th2 of
                                                                                                                                                                                                                                                                    Refl ->
                                                                                                                                                                                                                                                                        let eqChain = tyEqTrans sig w'' (shiftTy Zero (instCo (shiftTyThin (liftThin th2) b1') c1)) (instCo (shiftTy (Succ Zero) (shiftTyThin (liftThin th2) b1')) (CoVar Zero)) (shiftTy Zero (instCo (shiftTyThin (liftThin th2) b2') c3)) cc'' eqL (tyEqTrans sig w'' (instCo (shiftTy (Succ Zero) (shiftTyThin (liftThin th2) b1')) (CoVar Zero)) (instCo (shiftTy (Succ Zero) (shiftTyThin (liftThin th2) b2')) (CoVar Zero)) (shiftTy Zero (instCo (shiftTyThin (liftThin th2) b2') c3)) cc'' eqBMid eqR)
                                                                                                                                                                                                                                                                            eqPop = tyEqStrengthenTop sig w' t1'' s1'' (instCo (shiftTyThin (liftThin th2) b1') c1) (instCo (shiftTyThin (liftThin th2) b2') c3) cc' eqChain
                                                                                                                                                                                                                                                                         in case eqPop of
                                                                                                                                                                                                                                                                                MkTyEq _ eqS1 _ eqRes ->
                                                                                                                                                                                                                                                                                    case eqS1 of
                                                                                                                                                                                                                                                                                        Refl -> case tyShapeInstCo (shiftTyThin (liftThin th2) b1') c1 (noVarZeroLiftThin th2 b1' nv1) of
                                                                                                                                                                                                                                                                                            Refl -> case tyShapeShiftThin (liftThin th2) b1' of
                                                                                                                                                                                                                                                                                                Refl -> eqRes
                                                                        )
                                                                    )
  where
    liftThinAppendLocal2 :: foreach (a0 :: Thin) (b0 :: Thin) -> liftThin (appendThin a0 b0) :~: appendThin (liftThin a0) (liftThin b0)
    liftThinAppendLocal2 [] _ = Refl
    liftThinAppendLocal2 (_ : xs) b0 = case liftThinAppendLocal2 xs b0 of Refl -> Refl
    shiftCoThinLiftVarZero :: foreach (t0 :: Thin) -> shiftCoThin (liftThin t0) (CoVar Zero) :~: CoVar Zero
    shiftCoThinLiftVarZero [] = Refl
    shiftCoThinLiftVarZero (_ : ks) = shiftCoThinLiftVarZero ks
fundCo sig g mctx w0 w th sl1 sl2 (CoNth _ c0) _ _ (FCNthCon fc sp1 sp2 l1 l2) ok cp =
    case coEnds sig (appendCtx g w0) c0 (fCoHasToCoHas fc) of
        Is2 u1 u2 -> case isConSpineVal (tConSpine u1) sp1 of
            Is2 d1 ts1 -> case isConSpineVal (tConSpine u2) sp2 of
                Is2 d2 ts2 ->
                    case tConSpineEq u1 sp1 of
                        Refl -> case tConSpineEq u2 sp2 of
                            Refl ->
                                let eq = fundCo sig g mctx w0 w th sl1 sl2 c0 (tConApp d1 ts1) (tConApp d2 ts2) fc ok cp
                                 in case actTyThinConApp th Zero sl1 d1 ts1 of
                                        Refl -> case actTyThinConApp th Zero sl1 d2 ts2 of
                                            Refl -> tyEqConAppProj d1 d2 (actTysThin th Zero sl1 ts1) (actTysThin th Zero sl1 ts2) eq (lookupActTys th Zero sl1 ts1 l1) (lookupActTys th Zero sl1 ts2 l2)
fundCo sig g mctx w0 w th sl1 sl2 (CoFieldR Zero _ _ _ _ r0) _ _ (FCFieldREq _ fr _ l1 l2) ok cp =
    case rcoEnds sig (appendCtx g w0) r0 (fRCoHasToRCoHas fr) of
        Is2 (TApp (TApp (TApp (TCon d) k1) a1) b1) (TApp (TApp (TApp (TCon _) k2) a2) b2) ->
            let eq = fundRCo sig g mctx w0 w th sl1 sl2 r0 (tConApp d [k1, a1, b1]) (tConApp d [k2, a2, b2]) fr ok cp
             in case actTyThinEq3 th Zero sl1 d k1 a1 b1 of
                    Refl -> case actTyThinEq3 th Zero sl1 d k2 a2 b2 of
                        Refl -> tyEqConAppProj d d [actTyThin th Zero sl1 k1, actTyThin th Zero sl1 a1, actTyThin th Zero sl1 b1] [actTyThin th Zero sl1 k2, actTyThin th Zero sl1 a2, actTyThin th Zero sl1 b2] eq (lookupActTys th Zero sl1 [k1, a1, b1] l1) (lookupActTys th Zero sl1 [k2, a2, b2] l2)
fundCo sig g mctx w0 w th sl1 sl2 (CoCoArrL r0) t1 u1 (FCCoArrL fr) ok cp =
    case rcoEnds sig (appendCtx g w0) r0 (fRCoHasToRCoHas fr) of
        Is2 (TCoArr k1 k1' _ t2 b1) (TCoArr k2 k2' _ u2 b2) ->
            let eq = fundRCo sig g mctx w0 w th sl1 sl2 r0 (TCoArr k1 k1' t1 t2 b1) (TCoArr k2 k2' u1 u2 b2) fr ok cp
             in case actTyThinCoArr th Zero sl1 k1 k1' t1 t2 b1 of
                    Refl -> case actTyThinCoArr th Zero sl1 k2 k2' u1 u2 b2 of
                        Refl -> case eq of
                            MkTyEq _ Refl Refl teq -> case teq of
                                TEqCoArrRefl -> tyEqRefl sig w (actTyThin th Zero sl1 t1)
                                TEqCoArr _ _ eqL _ _ -> MkTyEq (tyShape (actTyThin th Zero sl1 t1)) Refl Refl eqL
fundCo sig g mctx w0 w th sl1 sl2 (CoCoArrR r0) t2 u2 (FCCoArrR fr) ok cp =
    case rcoEnds sig (appendCtx g w0) r0 (fRCoHasToRCoHas fr) of
        Is2 (TCoArr k1 k1' t1 _ b1) (TCoArr k2 k2' u1 _ b2) ->
            let eq = fundRCo sig g mctx w0 w th sl1 sl2 r0 (TCoArr k1 k1' t1 t2 b1) (TCoArr k2 k2' u1 u2 b2) fr ok cp
             in case actTyThinCoArr th Zero sl1 k1 k1' t1 t2 b1 of
                    Refl -> case actTyThinCoArr th Zero sl1 k2 k2' u1 u2 b2 of
                        Refl -> case eq of
                            MkTyEq _ Refl Refl teq -> case teq of
                                TEqCoArrRefl -> tyEqRefl sig w (actTyThin th Zero sl1 t2)
                                TEqCoArr _ _ _ eqR _ -> MkTyEq (tyShape (actTyThin th Zero sl1 t2)) Refl Refl eqR

-- | Fundamental Lemma (@T-sem@) for fragment-F representational coercions ('FRCoHas', single-sided at @sl1@).
fundRCo ::
    foreach
        (sig :: Sig)
        (g :: List Entry)
        (mctx :: ModeCtx)
        (w0 :: List Entry)
        (w :: List Entry)
        (th :: Thin)
        (sl1 :: List CloseItem)
        (sl2 :: List CloseItem)
        (rco :: RCo)
        (t1 :: Ty)
        (t2 :: Ty) ->
    FRCoHas sig (appendCtx g w0) (appendModeCtx mctx (coerModeCtx w0)) rco t1 t2 ->
    CPModeOk sig g mctx w0 w th sl1 sl2 ->
    ClosingPair sig g w0 w th sl1 sl2 ->
    TyEq sig w (actTyThin th Zero sl1 t1) (actTyThin th Zero sl1 t2)
fundRCo sig _ _ _ w th sl1 _ (RCoRefl t) _ _ (FRCRefl _) _ _ =
    tyEqRefl sig w (actTyThin th Zero sl1 t)
fundRCo sig g mctx w0 w th sl1 sl2 (RCoSym r) t2 t1 (FRCSym fr) ok cp =
    let cc = worldCoerCtx (closingPairWorld sig w0 cp)
     in tyEqSym sig w (actTyThin th Zero sl1 t1) (actTyThin th Zero sl1 t2) cc (fundRCo sig g mctx w0 w th sl1 sl2 r t1 t2 fr ok cp)
fundRCo sig g mctx w0 w th sl1 sl2 (RCoTrans r1 r2) t1 t3 (FRCTrans fr1 fr2) ok cp =
    case rcoEnds sig (appendCtx g w0) r1 (fRCoHasToRCoHas fr1) of
        Is2 _ t2 ->
            let cc = worldCoerCtx (closingPairWorld sig w0 cp)
                eq1 = fundRCo sig g mctx w0 w th sl1 sl2 r1 t1 t2 fr1 ok cp
                eq2 = fundRCo sig g mctx w0 w th sl1 sl2 r2 t2 t3 fr2 ok cp
             in tyEqTrans sig w (actTyThin th Zero sl1 t1) (actTyThin th Zero sl1 t2) (actTyThin th Zero sl1 t3) cc eq1 eq2
fundRCo sig g mctx w0 w th sl1 sl2 (RCoSub co) t1 t2 (FRCSub fc) ok cp =
    fundCo sig g mctx w0 w th sl1 sl2 co t1 t2 fc ok cp
fundRCo sig g mctx w0 w th sl1 sl2 (RCoCon d rargs) _ _ (FRCConEq _ _ _ (FRoleArgsEq fcK fcL fcR) _ _) ok cp =
    case rargs of
        [RANom cK, RANom cL, RANom cR] ->
            case coEnds sig (appendCtx g w0) cK (fCoHasToCoHas fcK) of
                Is2 k1 k2 -> case coEnds sig (appendCtx g w0) cL (fCoHasToCoHas fcL) of
                    Is2 l1 l2 -> case coEnds sig (appendCtx g w0) cR (fCoHasToCoHas fcR) of
                        Is2 r1 r2 ->
                            let eqK = fundCo sig g mctx w0 w th sl1 sl2 cK k1 k2 fcK ok cp
                                eqL = fundCo sig g mctx w0 w th sl1 sl2 cL l1 l2 fcL ok cp
                                eqR = fundCo sig g mctx w0 w th sl1 sl2 cR r1 r2 fcR ok cp
                             in case actTyThinEq3 th Zero sl1 d k1 l1 r1 of
                                    Refl -> case actTyThinEq3 th Zero sl1 d k2 l2 r2 of
                                        Refl -> tyEqConApp sig w d [actTyThin th Zero sl1 k1, actTyThin th Zero sl1 l1, actTyThin th Zero sl1 r1] [actTyThin th Zero sl1 k2, actTyThin th Zero sl1 l2, actTyThin th Zero sl1 r2] (TECons eqK (TECons eqL (TECons eqR TENil)))
fundRCo sig g mctx w0 w th sl1 sl2 (RCoFunDom r0) a1 a2 (FRCFunDom v1 v2 fr) ok cp =
    case rcoEnds sig (appendCtx g w0) r0 (fRCoHasToRCoHas fr) of
        Is2 t1 t2 ->
            let eq = fundRCo sig g mctx w0 w th sl1 sl2 r0 t1 t2 fr ok cp
             in case v1 of
                    OrdinaryFun -> case v2 of
                        OrdinaryFun -> case t1 of
                            TArr tm1 mf1 mp1 h11 h12 _ b1 -> case t2 of
                                TArr tm2 mf2 mp2 h21 h22 _ b2 ->
                                    case actTyThinArr th Zero sl1 tm1 mf1 mp1 h11 h12 a1 b1 of
                                        Refl -> case actTyThinArr th Zero sl1 tm2 mf2 mp2 h21 h22 a2 b2 of
                                            Refl -> case eq of
                                                MkTyEq _ Refl Refl (TEqArr _ _ eqA _) -> MkTyEq (tyShape (actTyThin th Zero sl1 a1)) Refl Refl eqA
                        RetainedFun -> case t1 of
                            TArr tm1 mf1 mp1 h11 h12 _ b1 -> case t2 of
                                TPi tm2 vis2 mp2 _ b2 ->
                                    case actTyThinArr th Zero sl1 tm1 mf1 mp1 h11 h12 a1 b1 of
                                        Refl -> case actTyThinPi th Zero sl1 tm2 vis2 mp2 a2 b2 of
                                            Refl -> case eq of MkTyEq _ Refl s2 _ -> case s2 of {}
                    RetainedFun -> case v2 of
                        RetainedFun -> case t1 of
                            TPi tm1 vis1 mp1 _ b1 -> case t2 of
                                TPi tm2 vis2 mp2 _ b2 ->
                                    case actTyThinPi th Zero sl1 tm1 vis1 mp1 a1 b1 of
                                        Refl -> case actTyThinPi th Zero sl1 tm2 vis2 mp2 a2 b2 of
                                            Refl -> case eq of
                                                MkTyEq _ eq1 Refl teq -> case tm1 of
                                                    ModeL -> case eq1 of
                                                        Refl -> case asTyEqPiL eq1 teq of
                                                            TEqPiLRefl _ -> tyEqRefl sig w (actTyThin th Zero sl1 a1)
                                                            TEqPiL _ _ _ _ _ _ -> tyEqRefl sig w (actTyThin th Zero sl1 a1)
                                                    ModeP -> case eq1 of
                                                        Refl -> case asTyEqPiP eq1 teq of
                                                            TEqPiPRefl _ -> tyEqRefl sig w (actTyThin th Zero sl1 a1)
                                                            TEqPiP _ _ _ _ _ _ -> tyEqRefl sig w (actTyThin th Zero sl1 a1)
                        OrdinaryFun -> case t1 of
                            TPi tm1 vis1 mp1 _ b1 -> case t2 of
                                TArr tm2 mf2 mp2 h21 h22 _ b2 ->
                                    case actTyThinPi th Zero sl1 tm1 vis1 mp1 a1 b1 of
                                        Refl -> case actTyThinArr th Zero sl1 tm2 mf2 mp2 h21 h22 a2 b2 of
                                            Refl -> case eq of MkTyEq _ Refl s2 _ -> case s2 of {}
fundRCo sig g mctx w0 w th sl1 sl2 (RCoFunInst r0 e) _ _ (FRCFunInst v1 v2 fr hk1 hk2 fe) ok cp =
    case rcoEnds sig (appendCtx g w0) r0 (fRCoHasToRCoHas fr) of
        Is2 t1 t2 ->
            let fw = closingPairWorld sig w0 cp
                cc = worldCoerCtx fw
                sub1 = toIrrelCloseSub (closingPairLeft cp)
                eq = fundRCo sig g mctx w0 w th sl1 sl2 r0 t1 t2 fr ok cp
             in case v1 of
                    OrdinaryFun -> case v2 of
                        OrdinaryFun -> case t1 of
                            TArr tm1 mf1 mp1 h11 h12 a1 b1 -> case t2 of
                                TArr tm2 mf2 mp2 h21 h22 a2 b2 ->
                                    case actTyThinArr th Zero sl1 tm1 mf1 mp1 h11 h12 a1 b1 of
                                        Refl -> case actTyThinArr th Zero sl1 tm2 mf2 mp2 h21 h22 a2 b2 of
                                            Refl -> case substShiftTy Zero (termRepl (ECastR e (RCoSym (RCoFunDom r0)))) b1 of
                                                Refl -> case substShiftTy Zero (termRepl e) b2 of
                                                    Refl -> case eq of
                                                        MkTyEq _ Refl Refl (TEqArr _ _ _ eqB) -> MkTyEq (tyShape (actTyThin th Zero sl1 b1)) Refl Refl eqB
                        RetainedFun -> case t1 of
                            TArr tm1 mf1 mp1 h11 h12 a1 b1 -> case t2 of
                                TPi tm2 vis2 mp2 a2 b2 ->
                                    case actTyThinArr th Zero sl1 tm1 mf1 mp1 h11 h12 a1 b1 of
                                        Refl -> case actTyThinPi th Zero sl1 tm2 vis2 mp2 a2 b2 of
                                            Refl -> case eq of MkTyEq _ Refl s2 _ -> case s2 of {}
                    RetainedFun -> case v2 of
                        RetainedFun -> case t1 of
                            TPi tm1 vis1 mp1 a1 b1 -> case t2 of
                                TPi tm2 vis2 mp2 a2 b2 ->
                                    case hk1 of
                                        FKPi _ decl1 _ _ fb1 -> case hk2 of
                                            FKPi _ decl2 _ _ fb2 ->
                                                case groundDeclIdxIs decl1 of
                                                    Is d1 -> case groundDeclIdxIs decl2 of
                                                        Is d2 ->
                                                            case actTyThinPi th Zero sl1 tm1 vis1 mp1 a1 b1 of
                                                                Refl -> case actTyThinPi th Zero sl1 tm2 vis2 mp2 a2 b2 of
                                                                    Refl -> case actTyThinCon th Zero sl1 d1 of
                                                                        Refl -> case actTyThinCon th Zero sl1 d2 of
                                                                            Refl -> case actEntryThinRet th Zero sl1 a1 of
                                                                                Refl -> case actEntryThinRet th Zero sl1 a2 of
                                                                                    Refl ->
                                                                                        let e2' = actEThin th Zero sl1 e
                                                                                            rco' = actRCoThin th Zero sl1 r0
                                                                                            e1' = ECastR e2' (RCoSym (RCoFunDom rco'))
                                                                                            de2' = closeSubTy sig g w0 w th sl1 e (closingPairLeft cp) (fHasTypeToHasType fe)
                                                                                            dr' = closeSubRCo sig g w0 w th sl1 r0 (closingPairLeft cp) (fRCoHasToRCoHas fr)
                                                                                            de1' = TyCastR de2' (RCSym (RCFunDom RetainedFun RetainedFun dr')) (liftedResult (groundDeclKindLocal decl1 :: HasKind sig w (TCon d1) KType))
                                                                                            subE1 = CSCons (Is (ERet a1)) sub1 (CHRet (Is e1') Refl (toIrrel de1'))
                                                                                            subE2 = CSCons (Is (ERet a2)) sub1 (CHRet (Is e2') Refl (toIrrel de2'))
                                                                                            jMaskL = cpModeLeftJoinMask sig g mctx w0 w th sl1 sl2 ok cp
                                                                                         in case actTyThinInstTm th sl1 b1 (ECastR e (RCoSym (RCoFunDom r0))) of
                                                                                                Refl -> case actTyThinInstTm th sl1 b2 e of
                                                                                                    Refl -> case actEThinCastRFunDom th Zero sl1 e r0 of
                                                                                                        Refl -> case actTyThinConsInstTm th e1' sl1 b1 of
                                                                                                            Refl -> case actTyThinConsInstTm th e2' sl1 b2 of
                                                                                                                Refl -> case eq of
                                                                                                                    MkTyEq _ eq1 Refl teq -> case tm1 of
                                                                                                                        ModeL -> case eq1 of
                                                                                                                            Refl -> case asTyEqPiL eq1 teq of
                                                                                                                                TEqPiLRefl _ ->
                                                                                                                                    lemmaKMasked sig (ERet a1 : g) (modeOfGround ModeL : mctx) w0 w th (MkCloseItem (RANom (CoRefl unitBody)) e1' : sl1) (MkCloseItem (RANom (CoRefl unitBody)) e2' : sl1) b1 cc subE1 subE2 (JAMTrue joinNomRefl jMaskL) fb1
                                                                                                                                TEqPiL _ _ _ declE _ fPi ->
                                                                                                                                    case groundDeclUnique decl1 declE of
                                                                                                                                        Refl -> case groundDeclUnique decl2 declE of
                                                                                                                                            Refl -> case fundTerm sig g mctx w0 w th sl1 sl1 e a2 fe (cpModeDiagLeft ok) (closingPairDiagLeft sig w0 w cp) of
                                                                                                                                                MkFundTermRes _ _ _ srE ->
                                                                                                                                                    case srE of
                                                                                                                                                        MkSemRel _ Refl (SRGround (GroundSettlement valE declV val r1 _)) ->
                                                                                                                                                            case groundDeclUnique declE declV of
                                                                                                                                                                Refl -> case eraseActEThin th Zero sl1 e of
                                                                                                                                                                    Refl -> case tyShapeInstTmGround (actTyThin th (Succ Zero) sl1 b1) valE val of
                                                                                                                                                                        Refl -> case tyShapeInstTmGround (actTyThin th (Succ Zero) sl1 b2) valE val of
                                                                                                                                                                            Refl -> case actTyThinConsInstTm th valE sl1 b1 of
                                                                                                                                                                                Refl -> case actTyThinConsInstTm th valE sl1 b2 of
                                                                                                                                                                                    Refl ->
                                                                                                                                                                                        let dVal = groundValueInWorld sig w d1 valE fw declE val
                                                                                                                                                                                            subVal = CSCons (Is (ERet a1)) sub1 (CHRet (Is valE) Refl (toIrrel dVal))
                                                                                                                                                                                            eqMid = MkTyEq (tyShape (actTyThin th (Succ Zero) sl1 b1)) Refl Refl (fPi valE val)
                                                                                                                                                                                            eqL = lemmaKMasked sig (ERet a1 : g) (modeOfGround ModeL : mctx) w0 w th (MkCloseItem (RANom (CoRefl unitBody)) e1' : sl1) (MkCloseItem (RANom (CoRefl unitBody)) valE : sl1) b1 cc subE1 subVal (JAMTrue (MkJoin r1 StarRefl) jMaskL) fb1
                                                                                                                                                                                            eqR = lemmaKMasked sig (ERet a2 : g) (modeOfGround ModeL : mctx) w0 w th (MkCloseItem (RANom (CoRefl unitBody)) valE : sl1) (MkCloseItem (RANom (CoRefl unitBody)) e2' : sl1) b2 cc subVal subE2 (JAMTrue (MkJoin StarRefl r1) jMaskL) fb2
                                                                                                                                                                                         in tyEqTrans sig w (instTm (actTyThin th (Succ Zero) sl1 b1) e1') (instTm (actTyThin th (Succ Zero) sl1 b1) valE) (instTm (actTyThin th (Succ Zero) sl1 b2) e2') cc eqL (tyEqTrans sig w (instTm (actTyThin th (Succ Zero) sl1 b1) valE) (instTm (actTyThin th (Succ Zero) sl1 b2) valE) (instTm (actTyThin th (Succ Zero) sl1 b2) e2') cc eqMid eqR)
                                                                                                                        ModeP -> case eq1 of
                                                                                                                            Refl -> case asTyEqPiP eq1 teq of
                                                                                                                                TEqPiPRefl _ ->
                                                                                                                                    lemmaKMasked sig (ERet a1 : g) (modeOfGround ModeP : mctx) w0 w th (MkCloseItem (RANom (CoRefl unitBody)) e1' : sl1) (MkCloseItem (RANom (CoRefl unitBody)) e2' : sl1) b1 cc subE1 subE2 (JAMTrue joinNomRefl jMaskL) fb1
                                                                                                                                TEqPiP _ _ _ declE _ fPi ->
                                                                                                                                    case groundDeclUnique decl1 declE of
                                                                                                                                        Refl -> case groundDeclUnique decl2 declE of
                                                                                                                                            Refl -> case tyShapeInstTmTyped (actTyThin th (Succ Zero) sl1 b1) e2' (toIrrel de2') Refl of
                                                                                                                                                Refl -> case tyShapeInstTmTyped (actTyThin th (Succ Zero) sl1 b2) e2' (toIrrel de2') Refl of
                                                                                                                                                    Refl -> case actTyThinConsInstTm th e2' sl1 b1 of
                                                                                                                                                        Refl ->
                                                                                                                                                            let eqMid = MkTyEq (tyShape (actTyThin th (Succ Zero) sl1 b1)) Refl Refl (fPi CWId e2' (toIrrel de2'))
                                                                                                                                                                eqL = lemmaKMasked sig (ERet a1 : g) (modeOfGround ModeP : mctx) w0 w th (MkCloseItem (RANom (CoRefl unitBody)) e1' : sl1) (MkCloseItem (RANom (CoRefl unitBody)) e2' : sl1) b1 cc subE1 subE2 (JAMTrue joinNomRefl jMaskL) fb1
                                                                                                                                                             in tyEqTrans sig w (instTm (actTyThin th (Succ Zero) sl1 b1) e1') (instTm (actTyThin th (Succ Zero) sl1 b1) e2') (instTm (actTyThin th (Succ Zero) sl1 b2) e2') cc eqL eqMid
                        OrdinaryFun -> case t1 of
                            TPi tm1 vis1 mp1 a1 b1 -> case t2 of
                                TArr tm2 mf2 mp2 h21 h22 a2 b2 ->
                                    case actTyThinPi th Zero sl1 tm1 vis1 mp1 a1 b1 of
                                        Refl -> case actTyThinArr th Zero sl1 tm2 mf2 mp2 h21 h22 a2 b2 of
                                            Refl -> case eq of MkTyEq _ Refl s2 _ -> case s2 of {}
fundRCo sig g mctx w0 w th sl1 sl2 (RCoCoInst r0 c0) _ _ (FRCCoInst fr hk1 _ fc) ok cp =
    case rcoEnds sig (appendCtx g w0) r0 (fRCoHasToRCoHas fr) of
        Is2 (TCoArr k1 k1' t1 t2 b1) (TCoArr k2 k2' u1 u2 b2) ->
            let cc = worldCoerCtx (closingPairWorld sig w0 cp)
                sub1 = toIrrelCloseSub (closingPairLeft cp)
                eqCA = fundRCo sig g mctx w0 w th sl1 sl2 r0 (TCoArr k1 k1' t1 t2 b1) (TCoArr k2 k2' u1 u2 b2) fr ok cp
                eqU = fundCo sig g mctx w0 w th sl1 sl2 c0 u1 u2 fc ok cp
                rco' = actRCoThin th Zero sl1 r0
                co' = actCoThin th Zero sl1 c0
                c1 = CoTrans (CoCoArrL rco') (CoTrans co' (CoSym (CoCoArrR rco')))
                dr' = closeSubRCo sig g w0 w th sl1 r0 (closingPairLeft cp) (fRCoHasToRCoHas fr)
                dc2 = closeSubCo sig g w0 w th sl1 c0 (closingPairLeft cp) (fCoHasToCoHas fc)
             in case actTyThinCoArr th Zero sl1 k1 k1' t1 t2 b1 of
                    Refl -> case actTyThinCoArr th Zero sl1 k2 k2' u1 u2 b2 of
                        Refl -> case actTyThinInstCo th sl1 b1 (CoTrans (CoCoArrL r0) (CoTrans c0 (CoSym (CoCoArrR r0)))) of
                            Refl -> case actTyThinInstCo th sl1 b2 c0 of
                                Refl -> case actCoThinCoInstArg th Zero sl1 r0 c0 of
                                    Refl ->
                                        let dc1 = CTrans (CCoArrL dr') (CTrans dc2 (CSym (CCoArrR dr')))
                                         in case eqCA of
                                                MkTyEq _ Refl Refl teq -> case teq of
                                                    TEqCoArrRefl ->
                                                        case hk1 of
                                                            FKCoArr _ _ _ _ fb1 _ ->
                                                                case actEntryThinCoer th Zero sl1 t1 t2 of
                                                                    Refl ->
                                                                        let subC1 = CSCons (Is (ECoer t1 t2)) sub1 (CHCoer (Is c1) dc1)
                                                                            subC2 = CSCons (Is (ECoer t1 t2)) sub1 (CHCoer (Is co') dc2)
                                                                         in case actTyThinConsInstCo th c1 sl1 b1 of
                                                                                Refl -> case actTyThinConsInstCo th co' sl1 b1 of
                                                                                    Refl -> lemmaKMasked sig (ECoer t1 t2 : g) (VSCoer : mctx) w0 w th (MkCloseItem (RANom c1) (ETy unitBody) : sl1) (MkCloseItem (RANom co') (ETy unitBody) : sl1) b1 cc subC1 subC2 (JAMTrue joinNomRefl (cpModeLeftJoinMask sig g mctx w0 w th sl1 sl2 ok cp)) fb1
                                                    TEqCoArr nv1 nv2 eqL eqR fBody ->
                                                        case eqU of
                                                            MkTyEq shU Refl Refl eqUAt ->
                                                                let eqT = tyEqTrans sig w (actTyThin th Zero sl1 t1) (actTyThin th Zero sl1 u1) (actTyThin th Zero sl1 t2) cc (MkTyEq (tyShape (actTyThin th Zero sl1 t1)) Refl Refl eqL) (tyEqTrans sig w (actTyThin th Zero sl1 u1) (actTyThin th Zero sl1 u2) (actTyThin th Zero sl1 t2) cc (MkTyEq shU Refl Refl eqUAt) (tyEqSym sig w (actTyThin th Zero sl1 t2) (actTyThin th Zero sl1 u2) cc (MkTyEq (tyShape (actTyThin th Zero sl1 t2)) Refl Refl eqR)))
                                                                 in case eqT of
                                                                        MkTyEq _ Refl eqSh12 eqTAt ->
                                                                            case tyShapeInstCo (actTyThin th (Succ Zero) sl1 b1) c1 nv1 of
                                                                                Refl -> case tyShapeInstCo (actTyThin th (Succ Zero) sl1 b2) co' nv2 of
                                                                                    Refl -> MkTyEq (tyShape (actTyThin th (Succ Zero) sl1 b1)) Refl Refl (fBody eqSh12 CWId eqTAt c1 co' dc1 dc2)
fundRCo sig _ _ _ w th sl1 _ (RCoField (Succ Zero) Zero _ _ _ _) (TCon d) (TCon _) (FRCFieldNat _ _ _) _ _ =
    case actTyThinCon th Zero sl1 d of
        Refl -> tyEqRefl sig w (TCon d)
fundRCo sig g mctx w0 w th sl1 sl2 (RCoField Zero _ _ _ _ r0) _ _ (FRCFieldEq _ fr _ l1 l2) ok cp =
    case rcoEnds sig (appendCtx g w0) r0 (fRCoHasToRCoHas fr) of
        Is2 (TApp (TApp (TApp (TCon d) k1) a1) b1) (TApp (TApp (TApp (TCon _) k2) a2) b2) ->
            let eq = fundRCo sig g mctx w0 w th sl1 sl2 r0 (tConApp d [k1, a1, b1]) (tConApp d [k2, a2, b2]) fr ok cp
             in case actTyThinEq3 th Zero sl1 d k1 a1 b1 of
                    Refl -> case actTyThinEq3 th Zero sl1 d k2 a2 b2 of
                        Refl -> tyEqConAppProj d d [actTyThin th Zero sl1 k1, actTyThin th Zero sl1 a1, actTyThin th Zero sl1 b1] [actTyThin th Zero sl1 k2, actTyThin th Zero sl1 a2, actTyThin th Zero sl1 b2] eq (lookupActTys th Zero sl1 [k1, a1, b1] l1) (lookupActTys th Zero sl1 [k2, a2, b2] l2)

--------------------------------------------------------------------------------
-- Part 4d: Stage B CFunExt semantic step (funExtSemStep)
--------------------------------------------------------------------------------

{- | Standalone semantic step for Stage B @CFunExt@: given a 'FCoFunExtPremise'
containing a pointwise equality proof @p :: Pi_L (x :: D1). f x :~: g x@ at
closed ground datatypes @D1, D2@, produces @TyEq sig w f' g'@ at the logical
function index kind @KTy (D1 ->L D2)@. The ordinary coercion checker rejects
raw @CoFunExt@. This step takes the separate premise bundle directly.
-}
funExtSemStep ::
    foreach
        (sig :: Sig)
        (g :: List Entry)
        (mctx :: ModeCtx)
        (w0 :: List Entry)
        (w :: List Entry)
        (th :: Thin)
        (sl1 :: List CloseItem)
        (sl2 :: List CloseItem)
        (f :: Ty)
        (gTm :: Ty) ->
    FCoFunExtPremise sig (appendCtx g w0) (appendModeCtx mctx (coerModeCtx w0)) f gTm ->
    CPModeOk sig g mctx w0 w th sl1 sl2 ->
    ClosingPair sig g w0 w th sl1 sl2 ->
    TyEq sig w (actTyThin th Zero sl1 f) (actTyThin th Zero sl1 gTm)
funExtSemStep sig g mctx w0 w th sl1 _ f gTm (MkFCoFunExtPremise d1 d2 dEq vis mp p decl1 decl2 _ hf hg dp) ok cp =
    case fundTerm sig g mctx w0 w th sl1 sl1 p (TPi ModeL vis mp (TCon d1) (tConApp dEq [TCon d2, TTm (EApp (shiftE Zero (unreflect f)) (EVar Zero)), TTm (EApp (shiftE Zero (unreflect gTm)) (EVar Zero))])) dp (cpModeDiagLeft ok) (closingPairDiagLeft sig w0 w cp) of
        MkFundTermRes _ _ _ srP ->
            let fw = closingPairWorld sig w0 cp
                sub1 = toIrrelCloseSub (closingPairLeft cp)
                ikFun = IKFFun decl1 decl2
             in case closedKindActThin th Zero sl1 (idxKindFToClosed ikFun) of
                    Refl -> case fHasKindIdxIsLeaf hf of
                        Refl -> case fHasKindIdxIsLeaf hg of
                            Refl -> case tyShapeActTyThin sig g w0 w th sl1 f sub1 (fHasKindToHasKind hf) of
                                Refl -> case tyShapeActTyThin sig g w0 w th sl1 gTm sub1 (fHasKindToHasKind hg) of
                                    Refl ->
                                        let hkF = closeSubKind sig g w0 w th sl1 f sub1 (fHasKindToHasKind hf)
                                            hkG = closeSubKind sig g w0 w th sl1 gTm sub1 (fHasKindToHasKind hg)
                                         in case actTyThinPi th Zero sl1 ModeL vis mp (TCon d1) (tConApp dEq [TCon d2, TTm (EApp (shiftE Zero (unreflect f)) (EVar Zero)), TTm (EApp (shiftE Zero (unreflect gTm)) (EVar Zero))]) of
                                                Refl -> case actTyThinCon th Zero sl1 d1 of
                                                    Refl -> case srP of
                                                        MkSemRel _ Refl (SRPi declP _ _ fBody) ->
                                                            case groundDeclUnique decl1 declP of
                                                                Refl ->
                                                                    let ieFun =
                                                                            IEFun
                                                                                decl1
                                                                                decl2
                                                                                ( \arg val ->
                                                                                    let srEq = fBody (eraseE arg) (eraseE arg) (groundEnt sig w d1 arg fw decl1 val) arg val StarRefl StarRefl
                                                                                     in case actTyThinEq3 th (Succ Zero) sl1 dEq (TCon d2) (TTm (EApp (shiftE Zero (unreflect f)) (EVar Zero))) (TTm (EApp (shiftE Zero (unreflect gTm)) (EVar Zero))) of
                                                                                            Refl -> case actTyThinCon th (Succ Zero) sl1 d2 of
                                                                                                Refl -> case actTyThinTmLocal th (Succ Zero) sl1 (EApp (shiftE Zero (unreflect f)) (EVar Zero)) of
                                                                                                    Refl -> case actTyThinTmLocal th (Succ Zero) sl1 (EApp (shiftE Zero (unreflect gTm)) (EVar Zero)) of
                                                                                                        Refl -> case actEThinAppShiftVarZero th sl1 (unreflect f) of
                                                                                                            Refl -> case actEThinAppShiftVarZero th sl1 (unreflect gTm) of
                                                                                                                Refl -> case substShiftE Zero (termRepl arg) (actEThin th Zero sl1 (unreflect f)) of
                                                                                                                    Refl -> case substShiftE Zero (termRepl arg) (actEThin th Zero sl1 (unreflect gTm)) of
                                                                                                                        Refl -> case srEq of
                                                                                                                            SREq k0' _ ik' eqK' _ _ _ _ idxEq ->
                                                                                                                                case idxKindFTyEqEq k0' (TCon d2) ik' (IKFData decl2) eqK' of
                                                                                                                                    Refl -> case eraseActEThin th Zero sl1 (unreflect f) of
                                                                                                                                        Refl -> case eraseActEThin th Zero sl1 (unreflect gTm) of
                                                                                                                                            Refl -> case eraseUnreflect f of
                                                                                                                                                Refl -> case eraseUnreflect gTm of
                                                                                                                                                    Refl -> case eraseActTyThin th Zero sl1 f of
                                                                                                                                                        Refl -> case eraseActTyThin th Zero sl1 gTm of
                                                                                                                                                            Refl -> case idxEq of IEData _ obs -> obs
                                                                                )
                                                                     in MkTyEq ShLeaf Refl Refl (TEqLeaf Refl Refl (LeafIdx (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TArr ModeL (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TCon d1) (TCon d2))) ikFun hkF hkG (kindAgreeSame hkF hkG) ieFun))

--------------------------------------------------------------------------------
-- Part 5: Corollaries 1 through 3 (closed consistency, canonicity, soundness)
--------------------------------------------------------------------------------

-- | Corollary 1: No closed fragment-F term inhabits the empty datatype @E@.
funExtEmptyConsistent ::
    foreach (sig :: Sig) (d :: Nat) (e :: Expr) ->
    GroundDecl sig EmptyDatatype d ->
    FHasType sig [] [] e (TCon d) ->
    Void
funExtEmptyConsistent sig d e decl de =
    case fundTerm sig [] [] [] [] [] [] [] e (TCon d) de CPModeId (CPId WEmpty WWId) of
        MkFundTermRes _ _ _ sr -> semRelEmptyVoid decl sr

-- | Corollary 2 (Bool): Every closed fragment-F term of type @Bool@ reduces to a canonical boolean constructor.
funExtBoolErasedCanonical ::
    foreach (sig :: Sig) (d :: Nat) (e :: Expr) ->
    GroundDecl sig BoolDatatype d ->
    FHasType sig [] [] e (TCon d) ->
    GroundSettlement sig BoolDatatype d (eraseE e) (eraseE e)
funExtBoolErasedCanonical sig d e decl de =
    case fundTerm sig [] [] [] [] [] [] [] e (TCon d) de CPModeId (CPId WEmpty WWId) of
        MkFundTermRes _ _ _ (MkSemRel _ Refl (SRGround gs@(GroundSettlement _ decl' _ _ _))) ->
            case groundDeclUnique decl decl' of
                Refl -> gs

-- | Corollary 2 (Nat): Every closed fragment-F term of type @Nat@ reduces to a canonical Peano numeral.
funExtNatErasedCanonical ::
    foreach (sig :: Sig) (d :: Nat) (e :: Expr) ->
    GroundDecl sig NatDatatype d ->
    FHasType sig [] [] e (TCon d) ->
    GroundSettlement sig NatDatatype d (eraseE e) (eraseE e)
funExtNatErasedCanonical sig d e decl de =
    case fundTerm sig [] [] [] [] [] [] [] e (TCon d) de CPModeId (CPId WEmpty WWId) of
        MkFundTermRes _ _ _ (MkSemRel _ Refl (SRGround gs@(GroundSettlement _ decl' _ _ _))) ->
            case groundDeclUnique decl decl' of
                Refl -> gs

-- | Corollary 3 (nominal soundness): Every closed fragment-F nominal coercion is semantically sound in 'TyEq'.
funExtClosedCoSound ::
    foreach (sig :: Sig) (co :: Co) (t1 :: Ty) (t2 :: Ty) ->
    FCoHas sig [] [] co t1 t2 ->
    TyEq sig [] t1 t2
funExtClosedCoSound sig co t1 t2 fc =
    fundCo sig [] [] [] [] [] [] [] co t1 t2 fc CPModeId (CPId WEmpty WWId)

-- | Corollary 3 (representational soundness): Every closed fragment-F representational coercion is semantically sound in 'TyEq'.
funExtClosedRCoSound ::
    foreach (sig :: Sig) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) ->
    FRCoHas sig [] [] rco t1 t2 ->
    TyEq sig [] t1 t2
funExtClosedRCoSound sig rco t1 t2 fr =
    fundRCo sig [] [] [] [] [] [] [] rco t1 t2 fr CPModeId (CPId WEmpty WWId)

-- | Corollary 3 (apartness refutation, nominal): No closed fragment-F nominal coercion equates apart types.
funExtRefutesClosedApart ::
    foreach (sig :: Sig) (co :: Co) (t1 :: Ty) (t2 :: Ty) ->
    FCoHas sig [] [] co t1 t2 ->
    Apart t1 t2 ->
    Void
funExtRefutesClosedApart sig co t1 t2 fc ap =
    tyEqRefutesApart sig [] t1 t2 (funExtClosedCoSound sig co t1 t2 fc) ap

-- | Corollary 3 (apartness refutation, representational): No closed fragment-F representational coercion equates apart types.
funExtRefutesClosedApartR ::
    foreach (sig :: Sig) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) ->
    FRCoHas sig [] [] rco t1 t2 ->
    Apart t1 t2 ->
    Void
funExtRefutesClosedApartR sig rco t1 t2 fr ap =
    tyEqRefutesApart sig [] t1 t2 (funExtClosedRCoSound sig rco t1 t2 fr) ap

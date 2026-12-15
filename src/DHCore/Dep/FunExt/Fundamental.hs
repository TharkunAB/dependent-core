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

See Note [Fundamental lemma T-sem and Stage B CFunExt hook].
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

    -- * Fundamental lemma T-sem and Stage B CFunExt hook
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

import DHCore.Arith (LE (..), LTNat, Neq (..), invNeqSucc, leRefl, leShiftVar, leSuccR, leTrans, ltLeTrans, neqIrrefl, shiftVarLtE)
import DHCore.Dep.AlmostDevoid (
    DevoidCo (..),
    DevoidCos (..),
    DevoidRArg (..),
    DevoidRArgs (..),
    DevoidRCo (..),
    devoidUnion,
    lookupMask (..),
 )
import DHCore.Dep.AppendixC.Determinacy (kindUnique)
import DHCore.Dep.AppendixC.Scoping (ScopedU (..), ScopedUs (..))
import DHCore.Dep.Context (Insert (..), Is (..), Is2 (..), coEnds, isConSpineVal, rcoEnds, typeOfD)
import DHCore.Dep.Erase (
    eraseE (..),
    eraseEs (..),
    eraseReflect,
    eraseShiftE,
    eraseShiftTy,
    eraseSubstE,
    eraseTy (..),
    eraseUnreflect,
    retClass (..),
    shiftUN (..),
 )
import DHCore.Dep.EraseCoerFree (CoerAt (..), NoVarU (..), NoVarUs (..), coerNoVarKind, coerNoVarTy)
import DHCore.Dep.Fresh (FreshTy)
import DHCore.Dep.FunExt.ClosedErase (
    CloseItem (..),
    ClosedU,
    CoerCtx (..),
    closeItemRepl (..),
    coerCtxClosedTy,
    eraseCloseSub (..),
    parNomStarAppLeft,
    parNomStarAppRight,
    parNomStarCaseRScrut,
    parNomStarCaseScrut,
    shiftUClosed,
    substInstCo,
    substInstTm,
    substUClosed,
 )
import DHCore.Dep.FunExt.FixUnfold (eraseUnfoldNatFixN, eraseUnfoldNatFixR)
import DHCore.Dep.FunExt.GroundArrow (GroundDatatype (..), GroundDecl (..), GroundSettlement (..), GroundValue (..))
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
    FProArgs (..),
    FProCoArgs (..),
    FRCoHas (..),
    FRoleArgsEq (..),
    FTelKinds (..),
    LetBinderKind (..),
    MaskFree (..),
    ModeCtx,
    ModeLRestriction (..),
    TermBinderKind (..),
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
    letGroundStatus (..),
    letOtherStatus (..),
    mkRetFunNatRSucc,
    modeOfGround (..),
    rdepAllowInTy (..),
    rdepLetOther,
    rdepMask (..),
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
    WorldPushout (..),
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
    semRelExpandLeft,
    semRelExpandRight,
    semRelIndexInv,
    semRelStrengthenTop,
    semRelStrengthenWkAt,
    semRelToIdxEqData,
    semRelToIdxEqFun,
    semRelWk,
    semRelWkAt,
    worldWkComp,
    worldWkPushout,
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
    KindAgree (..),
    LeafRel (..),
    TyEq (..),
    TyEqApp (..),
    TyEqArr (..),
    TyEqAt,
    TyEqCoArr (..),
    TyEqExact (..),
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
    tyShapeActTyThinAt1,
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
    actEThinWk,
    actEntryThin (..),
    actEntryThinCoer,
    actEntryThinRet,
    actEsThin (..),
    actLocThin (..),
    actRCoThin (..),
    actTyThin (..),
    actTyThinApp,
    actTyThinArr,
    actTyThinCoArr,
    actTyThinCon,
    actTyThinMatch,
    actTyThinMult,
    actTyThinPi,
    actTyThinWk,
    actTysThin (..),
    actUThin (..),
    appendCtx (..),
    appendThin (..),
    closeSubCo,
    closeSubKind,
    closeSubKindAt1,
    closeSubKindLoc,
    closeSubRCo,
    closeSubTy,
    closeSubWk,
    coerCtxRel,
    coerWkCo,
    coerWkComp,
    coerWkKind,
    coerWkLift,
    coerWkTarget,
    coerWkTop,
    coerWkTy,
    eraseActEThin,
    eraseActTyThin,
    eraseShiftEThin,
    eraseShiftEThinClosed,
    isSizeTy (..),
    isSizeTyShift,
    isSizeTyShiftThin,
    joinNomShiftThin,
    liftThin (..),
    liftThinN (..),
    liftThinNSucc,
    liftThinNZero,
    shiftCloseItemThin (..),
    shiftCloseSubThin (..),
    shiftCoThin (..),
    shiftEThin (..),
    shiftEThinAppend,
    shiftEntryThin (..),
    shiftKindThin (..),
    shiftRArgThin (..),
    shiftRArgThinAppend,
    shiftRCoThin (..),
    shiftTyThin (..),
    shiftTyThinAppend,
    shiftTyThinInstCo,
    shiftTyThinInstTm,
    shiftUThin (..),
    thinOfWk,
    toIrrelCloseSub,
 )
import DHCore.Dep.Lemmas (
    shiftShiftCo,
    shiftShiftE,
    shiftShiftRepl,
    shiftShiftTy,
    shiftSubstCo,
    shiftSubstE,
    shiftSubstTy,
    substShiftCo,
    substShiftE,
    substShiftTy,
    substSubstTy,
 )
import DHCore.Dep.LocalContext (WfEntry (..))
import DHCore.Dep.Logical.FixNatSyntax (
    LamB (..),
    NatDecl,
    RetIhTy,
    RetSuccCtx,
    RetZeroCtx,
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
import DHCore.Dep.Par (
    JoinNom,
    ParNom (..),
    ParNomStar,
    ParsNom (..),
    joinNomNode,
    joinNomNom,
    joinNomRefl,
    joinNomShift,
    joinNomStar,
    joinNomSubst2,
    parNomRefl,
    parNomRefls,
    parNomTarget,
    parNomTargets,
    shiftOrdered,
    stepParNom,
 )
import DHCore.Dep.Params (shiftReplNCoh)
import DHCore.Dep.Prim (PrimLit (LInt))
import DHCore.Dep.Prim.RuntimeRep (LevityVal (..), SortTyCon (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Reflect (shiftReflect)
import DHCore.Dep.Rel (toIrrel)
import DHCore.Dep.Retained (lowerFresh)
import DHCore.Dep.Sig (Lookup (..), Sig)
import DHCore.Dep.StepLemmas (substReflect)
import DHCore.Dep.StrictFields (FieldStep (..), LazySlot (..))
import DHCore.Dep.Subst (HitM (..), SubstAtM (..), apartSubst, kindSubst)
import DHCore.Dep.Syntax (
    Co (..),
    ConSpine (..),
    Expr (..),
    KTyClass (..),
    KType,
    KVal,
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (..),
    Repl (..),
    RetVis (..),
    SlotTag (..),
    TermMode (..),
    Ty (..),
    TypeHeadLifted,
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
    shiftCoN (..),
    shiftE (..),
    shiftEN (..),
    shiftEvidenceN (..),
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
    tConSpineAcc (..),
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
    EvalMode (..),
    FunView (..),
    HasKind (..),
    HasType,
    HasTypeM (..),
    LookupEntry (..),
    RCoHas (..),
    Step (..),
    TypeRetKind (..),
    WfResultKind (..),
    kArrLifted,
    lenCtx (..),
    liftedResult,
    relCtx (..),
    shiftEntry (..),
    substKindTRK,
    wfKTyLifted,
 )
import DHCore.Dep.Untyped (
    U (..),
    applyU (..),
    nthU (..),
    shiftApplyU,
    shiftInstU,
    shiftNthU,
    shiftOpenU,
    shiftParamsU,
    shiftShiftU,
    shiftSubstU,
    shiftU (..),
    shiftUs (..),
    substShiftU,
    substSubstU,
    substU (..),
    substUs (..),
 )
import DHCore.Dep.Weaken (apartShift, kindWk)
import DHCore.Type (shiftVar (..), thick (..))
import Data.Kind (Type)
import Data.List.Dependent.All (All2 (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void, absurd)
import GHC.List (List)

{- Note [Fundamental lemma T-sem and Stage B CFunExt hook]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module proves the consistency-free Fundamental Lemma @T-sem@ for the
fragment-F overlay ("DHCore.Dep.FunExt.Overlay"), following the split of
logical terms and coercion/kinding derivations:

  1. Standalone R-Dep Lemma K ('lemmaKMasked'): every 'FHasKind' derivation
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
         the numeral @n :: Nat@ via non-mutual helper loops, using
         "DHCore.Dep.FunExt.FixUnfold" for open unrolling.
  3. Stage B hook ('funExtSemStep'): proves @TyEq@ on @D1 ->L D2@ directly
     from 'FCoFunExtPremise' so Stage B wires @CFunExt@ in one line.
  4. Corollaries 1 through 3: empty consistency, canonical Boolean erasures,
     closed coercion soundness, and full @Apart@ refutation in every world.
-}

--------------------------------------------------------------------------------
-- Part 1: R-Dep masking, CPModeOk, and standalone Lemma K
--------------------------------------------------------------------------------

-- | Append two 'ModeCtx' lists.
appendModeCtx :: ModeCtx -> ModeCtx -> ModeCtx
appendModeCtx [] m2 = m2
appendModeCtx (st : m1) m2 = st : appendModeCtx m1 m2

-- | Append two boolean mask lists.
appendBools :: List Bool -> List Bool -> List Bool
appendBools [] bs2 = bs2
appendBools (b : bs1) bs2 = b : appendBools bs1 bs2

-- | 'rdepMask' distributes over 'appendModeCtx'.
rdepMaskAppend :: foreach (m1 :: ModeCtx) (m2 :: ModeCtx) -> rdepMask (appendModeCtx m1 m2) :~: appendBools (rdepMask m1) (rdepMask m2)
rdepMaskAppend [] _ = Refl
rdepMaskAppend (_ : m1) m2 = case rdepMaskAppend m1 m2 of Refl -> Refl

-- | Restrict a 'MaskFree' witness to a prefix of the mask list.
maskFreePrefix ::
    foreach (c :: Nat) (bs1 :: List Bool) (bs2 :: List Bool) (u :: U) ->
    MaskFree c (appendBools bs1 bs2) u ->
    MaskFree c bs1 u
maskFreePrefix _ [] _ _ _ = MFNil
maskFreePrefix c (True : bs1) bs2 u (MFTrue rest) = MFTrue (maskFreePrefix (Succ c) bs1 bs2 u rest)
maskFreePrefix c (False : bs1) bs2 u (MFFalse nv rest) = MFFalse nv (maskFreePrefix (Succ c) bs1 bs2 u rest)

-- | Pairwise nominal joinability on the @True@-masked slots of a closing pair.
type JoinAtMask :: Sig -> List Bool -> List U -> List U -> Type
data JoinAtMask sig bs us1 us2 where
    JAMNil :: JoinAtMask sig [] [] []
    JAMTrue :: JoinNom sig u1 u2 -> JoinAtMask sig bs us1 us2 -> JoinAtMask sig (True : bs) (u1 : us1) (u2 : us2)
    JAMFalse :: JoinAtMask sig bs us1 us2 -> JoinAtMask sig (False : bs) (u1 : us1) (u2 : us2)

-- | Helper: @c /= x@ implies @c /= shiftVar i x@ whenever @c < i@.
neqShiftAboveLocal :: foreach (c :: Nat) (i :: Nat) (x :: Nat) -> LE (Succ c) i -> Neq c x -> Neq c (shiftVar i x)
neqShiftAboveLocal c _ _ le (NeqGt lt) = case shiftVarLtE (ltLeTrans lt (leTrans (leSuccR (leRefl c)) le)) of Refl -> NeqGt lt
neqShiftAboveLocal _ i x _ (NeqLt lt) = NeqLt (leTrans lt (leShiftVar i x))

-- | Shifting an erased term above @c@ preserves 'NoVarU c'.
noVarShiftAboveLocal :: foreach (c :: Nat) (i :: Nat) (u :: U) -> LE (Succ c) i -> NoVarU c u -> NoVarU c (shiftU i u)
noVarShiftAboveLocal c i (UVar x) le (NVVar _ neq) = NVVar (Is (shiftVar i x)) (neqShiftAboveLocal c i x le neq)
noVarShiftAboveLocal _ _ (UVisibility _) _ NVVisibility = NVVisibility
noVarShiftAboveLocal _ _ (ULit _) _ NVLit = NVLit
noVarShiftAboveLocal c i (ULam b) le (NVLam nb) = NVLam (noVarShiftAboveLocal (Succ c) (Succ i) b (LESucc le) nb)
noVarShiftAboveLocal c i (UPack w e) le (NVPack nw ne) = NVPack (noVarShiftAboveLocal c i w le nw) (noVarShiftAboveLocal c i e le ne)
noVarShiftAboveLocal c i (UOpen p b) le (NVOpen np nb) = NVOpen (noVarShiftAboveLocal c i p le np) (noVarShiftAboveLocal (Succ (Succ c)) (Succ (Succ i)) b (LESucc (LESucc le)) nb)
noVarShiftAboveLocal c i (UIntAdd _ a b) le (NVIntAdd na nb) = NVIntAdd (noVarShiftAboveLocal c i a le na) (noVarShiftAboveLocal c i b le nb)
noVarShiftAboveLocal c i (UPrimOp1 _ _ a) le (NVPrimOp1 na) = NVPrimOp1 (noVarShiftAboveLocal c i a le na)
noVarShiftAboveLocal c i (UPrimOp2 _ _ a b) le (NVPrimOp2 na nb) = NVPrimOp2 (noVarShiftAboveLocal c i a le na) (noVarShiftAboveLocal c i b le nb)
noVarShiftAboveLocal c i (UUSum _ a) le (NVUSum na) = NVUSum (noVarShiftAboveLocal c i a le na)
noVarShiftAboveLocal c i (UCaseUSum s alts) le (NVCaseUSum ns nal) = NVCaseUSum (noVarShiftAboveLocal c i s le ns) (noVarShiftsAboveLocal c i alts le nal)
noVarShiftAboveLocal c i (UApp f a) le (NVApp nf na) = NVApp (noVarShiftAboveLocal c i f le nf) (noVarShiftAboveLocal c i a le na)
noVarShiftAboveLocal c i (UCon _ _ as) le (NVCon nas) = NVCon (noVarShiftsAboveLocal c i as le nas)
noVarShiftAboveLocal c i (UNode _ _ as) le (NVNode nas) = NVNode (noVarShiftsAboveLocal c i as le nas)
noVarShiftAboveLocal c i (UTyApp f a) le (NVTyApp nf na) = NVTyApp (noVarShiftAboveLocal c i f le nf) (noVarShiftAboveLocal c i a le na)
noVarShiftAboveLocal c i (UBind b) le (NVBind nb) = NVBind (noVarShiftAboveLocal (Succ c) (Succ i) b (LESucc le) nb)
noVarShiftAboveLocal c i (UNom u) le (NVNom nu) = NVNom (noVarShiftAboveLocal c i u le nu)
noVarShiftAboveLocal c i (UCase s alts) le (NVCase ns nal) = NVCase (noVarShiftAboveLocal c i s le ns) (noVarShiftsAboveLocal c i alts le nal)
noVarShiftAboveLocal c i (UCaseLit e _ arms def) le (NVCaseLit ne na nd) =
    NVCaseLit (noVarShiftAboveLocal c i e le ne) (noVarShiftsAboveLocal (Succ c) (Succ i) arms (LESucc le) na) (noVarShiftAboveLocal (Succ c) (Succ i) def (LESucc le) nd)
noVarShiftAboveLocal c i (UCaseR s alts) le (NVCaseR ns nal) = NVCaseR (noVarShiftAboveLocal c i s le ns) (noVarShiftsAboveLocal c i alts le nal)
noVarShiftAboveLocal c i (UFam _ args) le (NVFam nas) = NVFam (noVarShiftsAboveLocal c i args le nas)
noVarShiftAboveLocal c i (UFix b) le (NVFix nb) = NVFix (noVarShiftAboveLocal (Succ c) (Succ i) b (LESucc le) nb)

-- | List form of 'noVarShiftAboveLocal'.
noVarShiftsAboveLocal :: foreach (c :: Nat) (i :: Nat) (us :: List U) -> LE (Succ c) i -> NoVarUs c us -> NoVarUs c (shiftUs i us)
noVarShiftsAboveLocal _ _ [] _ NVNil = NVNil
noVarShiftsAboveLocal c i (u : us) le (NVCons nu nus) = NVCons (noVarShiftAboveLocal c i u le nu) (noVarShiftsAboveLocal c i us le nus)

-- | Shifting an erased term at index @Zero@ creates a fresh gap at index @Zero@.
noVarShiftZeroLocal :: foreach (u :: U) -> NoVarU Zero (shiftU Zero u)
noVarShiftZeroLocal (UVar x) = NVVar (Is (Succ x)) (NeqLt (LESucc LEZero))
noVarShiftZeroLocal (UVisibility _) = NVVisibility
noVarShiftZeroLocal (ULit _) = NVLit
noVarShiftZeroLocal (ULam b) = NVLam (noVarShiftAt (Succ Zero) b)
noVarShiftZeroLocal (UPack w e) = NVPack (noVarShiftZeroLocal w) (noVarShiftZeroLocal e)
noVarShiftZeroLocal (UOpen p b) = NVOpen (noVarShiftZeroLocal p) (noVarShiftAt (Succ (Succ Zero)) b)
noVarShiftZeroLocal (UIntAdd _ a b) = NVIntAdd (noVarShiftZeroLocal a) (noVarShiftZeroLocal b)
noVarShiftZeroLocal (UPrimOp1 _ _ a) = NVPrimOp1 (noVarShiftZeroLocal a)
noVarShiftZeroLocal (UPrimOp2 _ _ a b) = NVPrimOp2 (noVarShiftZeroLocal a) (noVarShiftZeroLocal b)
noVarShiftZeroLocal (UUSum _ a) = NVUSum (noVarShiftZeroLocal a)
noVarShiftZeroLocal (UCaseUSum s alts) = NVCaseUSum (noVarShiftZeroLocal s) (noVarShiftsAt Zero alts)
noVarShiftZeroLocal (UApp f a) = NVApp (noVarShiftZeroLocal f) (noVarShiftZeroLocal a)
noVarShiftZeroLocal (UCon _ _ as) = NVCon (noVarShiftsAt Zero as)
noVarShiftZeroLocal (UNode _ _ as) = NVNode (noVarShiftsAt Zero as)
noVarShiftZeroLocal (UTyApp f a) = NVTyApp (noVarShiftZeroLocal f) (noVarShiftZeroLocal a)
noVarShiftZeroLocal (UBind b) = NVBind (noVarShiftAt (Succ Zero) b)
noVarShiftZeroLocal (UNom u) = NVNom (noVarShiftZeroLocal u)
noVarShiftZeroLocal (UCase s alts) = NVCase (noVarShiftZeroLocal s) (noVarShiftsAt Zero alts)
noVarShiftZeroLocal (UCaseLit e _ arms def) = NVCaseLit (noVarShiftZeroLocal e) (noVarShiftsAt (Succ Zero) arms) (noVarShiftAt (Succ Zero) def)
noVarShiftZeroLocal (UCaseR s alts) = NVCaseR (noVarShiftZeroLocal s) (noVarShiftsAt Zero alts)
noVarShiftZeroLocal (UFam _ args) = NVFam (noVarShiftsAt Zero args)
noVarShiftZeroLocal (UFix b) = NVFix (noVarShiftAt (Succ Zero) b)

-- | Shifting an erased term at cutoff @c@ creates a fresh gap at index @c@.
noVarShiftAt :: foreach (c :: Nat) (u :: U) -> NoVarU c (shiftU c u)
noVarShiftAt c (UVar x) = NVVar (Is (shiftVar c x)) (neqShiftVarSelf c x)
noVarShiftAt _ (UVisibility _) = NVVisibility
noVarShiftAt _ (ULit _) = NVLit
noVarShiftAt c (ULam b) = NVLam (noVarShiftAt (Succ c) b)
noVarShiftAt c (UPack w e) = NVPack (noVarShiftAt c w) (noVarShiftAt c e)
noVarShiftAt c (UOpen p b) = NVOpen (noVarShiftAt c p) (noVarShiftAt (Succ (Succ c)) b)
noVarShiftAt c (UIntAdd _ a b) = NVIntAdd (noVarShiftAt c a) (noVarShiftAt c b)
noVarShiftAt c (UPrimOp1 _ _ a) = NVPrimOp1 (noVarShiftAt c a)
noVarShiftAt c (UPrimOp2 _ _ a b) = NVPrimOp2 (noVarShiftAt c a) (noVarShiftAt c b)
noVarShiftAt c (UUSum _ a) = NVUSum (noVarShiftAt c a)
noVarShiftAt c (UCaseUSum s alts) = NVCaseUSum (noVarShiftAt c s) (noVarShiftsAt c alts)
noVarShiftAt c (UApp f a) = NVApp (noVarShiftAt c f) (noVarShiftAt c a)
noVarShiftAt c (UCon _ _ as) = NVCon (noVarShiftsAt c as)
noVarShiftAt c (UNode _ _ as) = NVNode (noVarShiftsAt c as)
noVarShiftAt c (UTyApp f a) = NVTyApp (noVarShiftAt c f) (noVarShiftAt c a)
noVarShiftAt c (UBind b) = NVBind (noVarShiftAt (Succ c) b)
noVarShiftAt c (UNom u) = NVNom (noVarShiftAt c u)
noVarShiftAt c (UCase s alts) = NVCase (noVarShiftAt c s) (noVarShiftsAt c alts)
noVarShiftAt c (UCaseLit e _ arms def) = NVCaseLit (noVarShiftAt c e) (noVarShiftsAt (Succ c) arms) (noVarShiftAt (Succ c) def)
noVarShiftAt c (UCaseR s alts) = NVCaseR (noVarShiftAt c s) (noVarShiftsAt c alts)
noVarShiftAt c (UFam _ args) = NVFam (noVarShiftsAt c args)
noVarShiftAt c (UFix b) = NVFix (noVarShiftAt (Succ c) b)

-- | List form of 'noVarShiftAt'.
noVarShiftsAt :: foreach (c :: Nat) (us :: List U) -> NoVarUs c (shiftUs c us)
noVarShiftsAt _ [] = NVNil
noVarShiftsAt c (u : us) = NVCons (noVarShiftAt c u) (noVarShiftsAt c us)

-- | @shiftVar c x@ is never equal to @c@.
neqShiftVarSelf :: foreach (c :: Nat) (x :: Nat) -> Neq c (shiftVar c x)
neqShiftVarSelf Zero _ = NeqLt (LESucc LEZero)
neqShiftVarSelf (Succ _) Zero = NeqGt (LESucc LEZero)
neqShiftVarSelf (Succ c) (Succ x) = case neqShiftVarSelf c x of
    NeqLt lt -> NeqLt (LESucc lt)
    NeqGt gt -> NeqGt (LESucc gt)

-- | Shifting an erased term @k@ times at zero leaves every index @c < k@ absent.
noVarShiftUNLt :: foreach (c :: Nat) (k :: Nat) (u :: U) -> LTNat c k -> NoVarU c (shiftUN Zero k u)
noVarShiftUNLt Zero (Succ k) u _ = noVarShiftZeroLocal (shiftUN Zero k u)
noVarShiftUNLt (Succ c) (Succ k) u (LESucc lt) =
    noVarShiftAboveAt0 c (shiftUN Zero k u) (noVarShiftUNLt c k u lt)

-- | Shifting at zero shifts a @NoVarU c@ witness up to @NoVarU (Succ c)@.
noVarShiftAboveAt0 :: foreach (c :: Nat) (u :: U) -> NoVarU c u -> NoVarU (Succ c) (shiftU Zero u)
noVarShiftAboveAt0 c (UVar x) (NVVar _ neq) = NVVar (Is (Succ x)) (neqSucc neq)
  where
    neqSucc :: Neq a b -> Neq (Succ a) (Succ b)
    neqSucc (NeqLt lt) = NeqLt (LESucc lt)
    neqSucc (NeqGt gt) = NeqGt (LESucc gt)
noVarShiftAboveAt0 _ (UVisibility _) NVVisibility = NVVisibility
noVarShiftAboveAt0 _ (ULit _) NVLit = NVLit
noVarShiftAboveAt0 c (ULam b) (NVLam nb) = NVLam (noVarShiftBelowAt (Succ c) (Succ Zero) (LESucc LEZero) b nb)
noVarShiftAboveAt0 c (UPack w e) (NVPack nw ne) = NVPack (noVarShiftAboveAt0 c w nw) (noVarShiftAboveAt0 c e ne)
noVarShiftAboveAt0 c (UOpen p b) (NVOpen np nb) = NVOpen (noVarShiftAboveAt0 c p np) (noVarShiftBelowAt (Succ (Succ c)) (Succ (Succ Zero)) (LESucc (LESucc LEZero)) b nb)
noVarShiftAboveAt0 c (UIntAdd _ a b) (NVIntAdd na nb) = NVIntAdd (noVarShiftAboveAt0 c a na) (noVarShiftAboveAt0 c b nb)
noVarShiftAboveAt0 c (UPrimOp1 _ _ a) (NVPrimOp1 na) = NVPrimOp1 (noVarShiftAboveAt0 c a na)
noVarShiftAboveAt0 c (UPrimOp2 _ _ a b) (NVPrimOp2 na nb) = NVPrimOp2 (noVarShiftAboveAt0 c a na) (noVarShiftAboveAt0 c b nb)
noVarShiftAboveAt0 c (UUSum _ a) (NVUSum na) = NVUSum (noVarShiftAboveAt0 c a na)
noVarShiftAboveAt0 c (UCaseUSum s alts) (NVCaseUSum ns nal) = NVCaseUSum (noVarShiftAboveAt0 c s ns) (noVarShiftsBelowAt c Zero LEZero alts nal)
noVarShiftAboveAt0 c (UApp f a) (NVApp nf na) = NVApp (noVarShiftAboveAt0 c f nf) (noVarShiftAboveAt0 c a na)
noVarShiftAboveAt0 c (UCon _ _ as) (NVCon nas) = NVCon (noVarShiftsBelowAt c Zero LEZero as nas)
noVarShiftAboveAt0 c (UNode _ _ as) (NVNode nas) = NVNode (noVarShiftsBelowAt c Zero LEZero as nas)
noVarShiftAboveAt0 c (UTyApp f a) (NVTyApp nf na) = NVTyApp (noVarShiftAboveAt0 c f nf) (noVarShiftAboveAt0 c a na)
noVarShiftAboveAt0 c (UBind b) (NVBind nb) = NVBind (noVarShiftBelowAt (Succ c) (Succ Zero) (LESucc LEZero) b nb)
noVarShiftAboveAt0 c (UNom u) (NVNom nu) = NVNom (noVarShiftAboveAt0 c u nu)
noVarShiftAboveAt0 c (UCase s alts) (NVCase ns nal) = NVCase (noVarShiftAboveAt0 c s ns) (noVarShiftsBelowAt c Zero LEZero alts nal)
noVarShiftAboveAt0 c (UCaseLit e _ arms def) (NVCaseLit ne na nd) =
    NVCaseLit (noVarShiftAboveAt0 c e ne) (noVarShiftsBelowAt (Succ c) (Succ Zero) (LESucc LEZero) arms na) (noVarShiftBelowAt (Succ c) (Succ Zero) (LESucc LEZero) def nd)
noVarShiftAboveAt0 c (UCaseR s alts) (NVCaseR ns nal) = NVCaseR (noVarShiftAboveAt0 c s ns) (noVarShiftsBelowAt c Zero LEZero alts nal)
noVarShiftAboveAt0 c (UFam _ args) (NVFam nas) = NVFam (noVarShiftsBelowAt c Zero LEZero args nas)
noVarShiftAboveAt0 c (UFix b) (NVFix nb) = NVFix (noVarShiftBelowAt (Succ c) (Succ Zero) (LESucc LEZero) b nb)

-- | Shifting at @i <= c@ moves a @NoVarU c@ witness up to @NoVarU (Succ c)@.
noVarShiftBelowAt :: foreach (c :: Nat) (i :: Nat) -> LE i c -> foreach (u :: U) -> NoVarU c u -> NoVarU (Succ c) (shiftU i u)
noVarShiftBelowAt c i le (UVar x) (NVVar _ neq) = NVVar (Is (shiftVar i x)) (neqShiftBelow c i x le neq)
  where
    neqShiftBelow :: foreach (c0 :: Nat) (i0 :: Nat) (x0 :: Nat) -> LE i0 c0 -> Neq c0 x0 -> Neq (Succ c0) (shiftVar i0 x0)
    neqShiftBelow Zero Zero _ LEZero (NeqLt lt) = NeqLt (LESucc lt)
    neqShiftBelow Zero Zero _ LEZero (NeqGt gt) = case gt of {}
    neqShiftBelow (Succ c0) Zero _ LEZero (NeqLt lt) = NeqLt (LESucc lt)
    neqShiftBelow (Succ c0) Zero _ LEZero (NeqGt gt) = NeqGt (LESucc gt)
    neqShiftBelow (Succ _) (Succ _) Zero (LESucc _) _ = NeqGt (LESucc LEZero)
    neqShiftBelow (Succ c0) (Succ i0) (Succ x0) (LESucc le0) (NeqLt (LESucc lt)) =
        case neqShiftBelow c0 i0 x0 le0 (NeqLt lt) of
            NeqLt l -> NeqLt (LESucc l)
            NeqGt g -> NeqGt (LESucc g)
    neqShiftBelow (Succ c0) (Succ i0) (Succ x0) (LESucc le0) (NeqGt (LESucc gt)) =
        case neqShiftBelow c0 i0 x0 le0 (NeqGt gt) of
            NeqLt l -> NeqLt (LESucc l)
            NeqGt g -> NeqGt (LESucc g)
noVarShiftBelowAt _ _ _ (UVisibility _) NVVisibility = NVVisibility
noVarShiftBelowAt _ _ _ (ULit _) NVLit = NVLit
noVarShiftBelowAt c i le (ULam b) (NVLam nb) = NVLam (noVarShiftBelowAt (Succ c) (Succ i) (LESucc le) b nb)
noVarShiftBelowAt c i le (UPack w e) (NVPack nw ne) = NVPack (noVarShiftBelowAt c i le w nw) (noVarShiftBelowAt c i le e ne)
noVarShiftBelowAt c i le (UOpen p b) (NVOpen np nb) = NVOpen (noVarShiftBelowAt c i le p np) (noVarShiftBelowAt (Succ (Succ c)) (Succ (Succ i)) (LESucc (LESucc le)) b nb)
noVarShiftBelowAt c i le (UIntAdd _ a b) (NVIntAdd na nb) = NVIntAdd (noVarShiftBelowAt c i le a na) (noVarShiftBelowAt c i le b nb)
noVarShiftBelowAt c i le (UPrimOp1 _ _ a) (NVPrimOp1 na) = NVPrimOp1 (noVarShiftBelowAt c i le a na)
noVarShiftBelowAt c i le (UPrimOp2 _ _ a b) (NVPrimOp2 na nb) = NVPrimOp2 (noVarShiftBelowAt c i le a na) (noVarShiftBelowAt c i le b nb)
noVarShiftBelowAt c i le (UUSum _ a) (NVUSum na) = NVUSum (noVarShiftBelowAt c i le a na)
noVarShiftBelowAt c i le (UCaseUSum s alts) (NVCaseUSum ns nal) = NVCaseUSum (noVarShiftBelowAt c i le s ns) (noVarShiftsBelowAt c i le alts nal)
noVarShiftBelowAt c i le (UApp f a) (NVApp nf na) = NVApp (noVarShiftBelowAt c i le f nf) (noVarShiftBelowAt c i le a na)
noVarShiftBelowAt c i le (UCon _ _ as) (NVCon nas) = NVCon (noVarShiftsBelowAt c i le as nas)
noVarShiftBelowAt c i le (UNode _ _ as) (NVNode nas) = NVNode (noVarShiftsBelowAt c i le as nas)
noVarShiftBelowAt c i le (UTyApp f a) (NVTyApp nf na) = NVTyApp (noVarShiftBelowAt c i le f nf) (noVarShiftBelowAt c i le a na)
noVarShiftBelowAt c i le (UBind b) (NVBind nb) = NVBind (noVarShiftBelowAt (Succ c) (Succ i) (LESucc le) b nb)
noVarShiftBelowAt c i le (UNom u) (NVNom nu) = NVNom (noVarShiftBelowAt c i le u nu)
noVarShiftBelowAt c i le (UCase s alts) (NVCase ns nal) = NVCase (noVarShiftBelowAt c i le s ns) (noVarShiftsBelowAt c i le alts nal)
noVarShiftBelowAt c i le (UCaseLit e _ arms def) (NVCaseLit ne na nd) =
    NVCaseLit (noVarShiftBelowAt c i le e ne) (noVarShiftsBelowAt (Succ c) (Succ i) (LESucc le) arms na) (noVarShiftBelowAt (Succ c) (Succ i) (LESucc le) def nd)
noVarShiftBelowAt c i le (UCaseR s alts) (NVCaseR ns nal) = NVCaseR (noVarShiftBelowAt c i le s ns) (noVarShiftsBelowAt c i le alts nal)
noVarShiftBelowAt c i le (UFam _ args) (NVFam nas) = NVFam (noVarShiftsBelowAt c i le args nas)
noVarShiftBelowAt c i le (UFix b) (NVFix nb) = NVFix (noVarShiftBelowAt (Succ c) (Succ i) (LESucc le) b nb)

-- | List form of 'noVarShiftBelowAt'.
noVarShiftsBelowAt :: foreach (c :: Nat) (i :: Nat) -> LE i c -> foreach (us :: List U) -> NoVarUs c us -> NoVarUs (Succ c) (shiftUs i us)
noVarShiftsBelowAt _ _ _ [] NVNil = NVNil
noVarShiftsBelowAt c i le (u : us) (NVCons nu nus) = NVCons (noVarShiftBelowAt c i le u nu) (noVarShiftsBelowAt c i le us nus)

-- | Helper: if @c < i@ and @c /= x@ and @thick i x = Just y@, then @c /= y@.
neqThickAbove :: foreach (c :: Nat) (i :: Nat) (x :: Nat) (y :: Nat) -> LE (Succ c) i -> Neq c x -> thick i x :~: Just y -> Neq c y
neqThickAbove Zero (Succ _) Zero _ _ (NeqGt gt) _ = case gt of {}
neqThickAbove Zero (Succ _) Zero _ _ (NeqLt lt) _ = case lt of {}
neqThickAbove Zero (Succ _) (Succ _) _ _ (NeqGt gt) _ = case gt of {}
neqThickAbove Zero (Succ i) (Succ x) y _ (NeqLt _) eq = case thick i x of
    Nothing -> case eq of {}
    Just z -> case eq of Refl -> NeqLt (LESucc LEZero)
neqThickAbove (Succ _) (Succ _) Zero _ _ _ eq = case eq of Refl -> NeqGt (LESucc LEZero)
neqThickAbove (Succ c) (Succ i) (Succ x) y (LESucc le) (NeqLt (LESucc lt)) eq =
    case thick i x of
        Nothing -> case eq of {}
        Just z -> case eq of
            Refl -> case neqThickAbove c i x z le (NeqLt lt) Refl of
                NeqLt l -> NeqLt (LESucc l)
                NeqGt g -> NeqGt (LESucc g)
neqThickAbove (Succ c) (Succ i) (Succ x) y (LESucc le) (NeqGt (LESucc gt)) eq =
    case thick i x of
        Nothing -> case eq of {}
        Just z -> case eq of
            Refl -> case neqThickAbove c i x z le (NeqGt gt) Refl of
                NeqLt l -> NeqLt (LESucc l)
                NeqGt g -> NeqGt (LESucc g)

-- | Substituting above @c@ preserves 'NoVarU c' whenever the replacement also avoids @c@.
noVarSubstAbove ::
    foreach (c :: Nat) (i :: Nat) (s :: U) (u :: U) ->
    LE (Succ c) i ->
    NoVarU c s ->
    NoVarU c u ->
    NoVarU c (substU i s u)
noVarSubstAbove c i s (UVar x) le ns (NVVar _ neq) = case thick i x of
    Nothing -> ns
    Just y -> NVVar (Is y) (neqThickAbove c i x y le neq Refl)
noVarSubstAbove _ _ _ (UVisibility _) _ _ NVVisibility = NVVisibility
noVarSubstAbove _ _ _ (ULit _) _ _ NVLit = NVLit
noVarSubstAbove c i s (ULam b) le ns (NVLam nb) =
    NVLam (noVarSubstAbove (Succ c) (Succ i) (shiftU Zero s) b (LESucc le) (noVarShiftAboveAt0 c s ns) nb)
noVarSubstAbove c i s (UPack w e) le ns (NVPack nw ne) =
    NVPack (noVarSubstAbove c i s w le ns nw) (noVarSubstAbove c i s e le ns ne)
noVarSubstAbove c i s (UOpen p b) le ns (NVOpen np nb) =
    NVOpen
        (noVarSubstAbove c i s p le ns np)
        (noVarSubstAbove (Succ (Succ c)) (Succ (Succ i)) (shiftU Zero (shiftU Zero s)) b (LESucc (LESucc le)) (noVarShiftAboveAt0 (Succ c) (shiftU Zero s) (noVarShiftAboveAt0 c s ns)) nb)
noVarSubstAbove c i s (UIntAdd _ a b) le ns (NVIntAdd na nb) =
    NVIntAdd (noVarSubstAbove c i s a le ns na) (noVarSubstAbove c i s b le ns nb)
noVarSubstAbove c i s (UPrimOp1 _ _ a) le ns (NVPrimOp1 na) =
    NVPrimOp1 (noVarSubstAbove c i s a le ns na)
noVarSubstAbove c i s (UPrimOp2 _ _ a b) le ns (NVPrimOp2 na nb) =
    NVPrimOp2 (noVarSubstAbove c i s a le ns na) (noVarSubstAbove c i s b le ns nb)
noVarSubstAbove c i s (UUSum _ a) le ns (NVUSum na) =
    NVUSum (noVarSubstAbove c i s a le ns na)
noVarSubstAbove c i s (UCaseUSum sc alts) le ns (NVCaseUSum nsc nal) =
    NVCaseUSum (noVarSubstAbove c i s sc le ns nsc) (noVarSubstsAbove c i s alts le ns nal)
noVarSubstAbove c i s (UApp f a) le ns (NVApp nf na) =
    NVApp (noVarSubstAbove c i s f le ns nf) (noVarSubstAbove c i s a le ns na)
noVarSubstAbove c i s (UCon _ _ as) le ns (NVCon nas) =
    NVCon (noVarSubstsAbove c i s as le ns nas)
noVarSubstAbove c i s (UNode _ _ as) le ns (NVNode nas) =
    NVNode (noVarSubstsAbove c i s as le ns nas)
noVarSubstAbove c i s (UTyApp f a) le ns (NVTyApp nf na) =
    NVTyApp (noVarSubstAbove c i s f le ns nf) (noVarSubstAbove c i s a le ns na)
noVarSubstAbove c i s (UBind b) le ns (NVBind nb) =
    NVBind (noVarSubstAbove (Succ c) (Succ i) (shiftU Zero s) b (LESucc le) (noVarShiftAboveAt0 c s ns) nb)
noVarSubstAbove c i s (UNom u) le ns (NVNom nu) =
    NVNom (noVarSubstAbove c i s u le ns nu)
noVarSubstAbove c i s (UCase sc alts) le ns (NVCase nsc nal) =
    NVCase (noVarSubstAbove c i s sc le ns nsc) (noVarSubstsAbove c i s alts le ns nal)
noVarSubstAbove c i s (UCaseLit e _ arms def) le ns (NVCaseLit ne na nd) =
    NVCaseLit
        (noVarSubstAbove c i s e le ns ne)
        (noVarSubstsAbove (Succ c) (Succ i) (shiftU Zero s) arms (LESucc le) (noVarShiftAboveAt0 c s ns) na)
        (noVarSubstAbove (Succ c) (Succ i) (shiftU Zero s) def (LESucc le) (noVarShiftAboveAt0 c s ns) nd)
noVarSubstAbove c i s (UCaseR sc alts) le ns (NVCaseR nsc nal) =
    NVCaseR (noVarSubstAbove c i s sc le ns nsc) (noVarSubstsAbove c i s alts le ns nal)
noVarSubstAbove c i s (UFam _ args) le ns (NVFam nas) =
    NVFam (noVarSubstsAbove c i s args le ns nas)
noVarSubstAbove c i s (UFix b) le ns (NVFix nb) =
    NVFix (noVarSubstAbove (Succ c) (Succ i) (shiftU Zero s) b (LESucc le) (noVarShiftAboveAt0 c s ns) nb)

-- | List form of 'noVarSubstAbove'.
noVarSubstsAbove ::
    foreach (c :: Nat) (i :: Nat) (s :: U) (us :: List U) ->
    LE (Succ c) i ->
    NoVarU c s ->
    NoVarUs c us ->
    NoVarUs c (substUs i s us)
noVarSubstsAbove _ _ _ [] _ _ NVNil = NVNil
noVarSubstsAbove c i s (u : us) le ns (NVCons nu nus) =
    NVCons (noVarSubstAbove c i s u le ns nu) (noVarSubstsAbove c i s us le ns nus)

-- | Helper: @liftThinN k th@ shifts only at cutoffs @>= k@.
noVarShiftUThinAbove :: foreach (c :: Nat) (k :: Nat) (th :: Thin) (u :: U) -> LE (Succ c) k -> NoVarU c u -> NoVarU c (shiftUThin (liftThinN k th) u)
noVarShiftUThinAbove _ _ [] _ _ nv = nv
noVarShiftUThinAbove c k (c0 : cs) u le nv =
    case liftThinNConsLocal k c0 cs of
        Refl -> noVarShiftUThinAbove c k cs (shiftU (addNat k c0) u) le (noVarShiftAboveLocal c (addNat k c0) u (leTrans le (leAddNatRLocal k c0)) nv)
  where
    liftThinNConsLocal :: foreach (n :: Nat) (a :: Nat) (as :: Thin) -> liftThinN n (a : as) :~: addNat n a : liftThinN n as
    liftThinNConsLocal Zero _ _ = Refl
    liftThinNConsLocal (Succ n) a as = case liftThinNConsLocal n a as of Refl -> Refl
    leAddNatRLocal :: foreach (n :: Nat) (m :: Nat) -> LE n (addNat n m)
    leAddNatRLocal Zero _ = LEZero
    leAddNatRLocal (Succ n) m = LESucc (leAddNatRLocal n m)

-- | Applying 'actUThin' at offset @k > c@ preserves 'NoVarU c'.
noVarActUThinAbove ::
    foreach (c :: Nat) (k :: Nat) (th :: Thin) (us :: List U) (u :: U) ->
    LE (Succ c) k ->
    NoVarU c u ->
    NoVarU c (actUThin th k us u)
noVarActUThinAbove c k th [] u le nv = noVarShiftUThinAbove c k th u le nv
noVarActUThinAbove c k th (u0 : rest) u le nv =
    let rec = noVarActUThinAbove c (Succ k) th rest u (leSuccR le) nv
        ns = noVarShiftUNLt c k u0 le
     in noVarSubstAbove c k (shiftUN Zero k u0) (actUThin th (Succ k) rest u) le ns rec

-- | Helper: @Neq c x@ rules out @thick c x = Nothing@.
thickNeqNotNothing :: foreach (c :: Nat) (x :: Nat) -> Neq c x -> thick c x :~: Nothing -> Void
thickNeqNotNothing Zero Zero neq _ = neqIrrefl neq
thickNeqNotNothing Zero (Succ _) _ eq = case eq of {}
thickNeqNotNothing (Succ _) Zero _ eq = case eq of {}
thickNeqNotNothing (Succ c) (Succ x) neq eq = case thick c x of
    Nothing -> thickNeqNotNothing c x (invNeqSucc neq) Refl
    Just _ -> case eq of {}

-- | Substituting any two terms at an absent index yields identical erased terms.
substUNoVarAny ::
    foreach (c :: Nat) (s1 :: U) (s2 :: U) (v :: U) ->
    NoVarU c v ->
    substU c s1 v :~: substU c s2 v
substUNoVarAny c _ _ (UVar x) (NVVar _ neq) = case thick c x of
    Nothing -> case thickNeqNotNothing c x neq Refl of {}
    Just _ -> Refl
substUNoVarAny _ _ _ (UVisibility _) NVVisibility = Refl
substUNoVarAny _ _ _ (ULit _) NVLit = Refl
substUNoVarAny c s1 s2 (ULam b) (NVLam nb) =
    case substUNoVarAny (Succ c) (shiftU Zero s1) (shiftU Zero s2) b nb of Refl -> Refl
substUNoVarAny c s1 s2 (UPack w e) (NVPack nw ne) =
    case substUNoVarAny c s1 s2 w nw of
        Refl -> case substUNoVarAny c s1 s2 e ne of Refl -> Refl
substUNoVarAny c s1 s2 (UOpen p b) (NVOpen np nb) =
    case substUNoVarAny c s1 s2 p np of
        Refl -> case substUNoVarAny (Succ (Succ c)) (shiftU Zero (shiftU Zero s1)) (shiftU Zero (shiftU Zero s2)) b nb of Refl -> Refl
substUNoVarAny c s1 s2 (UIntAdd _ a b) (NVIntAdd na nb) =
    case substUNoVarAny c s1 s2 a na of
        Refl -> case substUNoVarAny c s1 s2 b nb of Refl -> Refl
substUNoVarAny c s1 s2 (UPrimOp1 _ _ a) (NVPrimOp1 na) =
    case substUNoVarAny c s1 s2 a na of Refl -> Refl
substUNoVarAny c s1 s2 (UPrimOp2 _ _ a b) (NVPrimOp2 na nb) =
    case substUNoVarAny c s1 s2 a na of
        Refl -> case substUNoVarAny c s1 s2 b nb of Refl -> Refl
substUNoVarAny c s1 s2 (UUSum _ a) (NVUSum na) =
    case substUNoVarAny c s1 s2 a na of Refl -> Refl
substUNoVarAny c s1 s2 (UCaseUSum sc alts) (NVCaseUSum nsc nal) =
    case substUNoVarAny c s1 s2 sc nsc of
        Refl -> case substUsNoVarAny c s1 s2 alts nal of Refl -> Refl
substUNoVarAny c s1 s2 (UApp f a) (NVApp nf na) =
    case substUNoVarAny c s1 s2 f nf of
        Refl -> case substUNoVarAny c s1 s2 a na of Refl -> Refl
substUNoVarAny c s1 s2 (UCon _ _ as) (NVCon nas) =
    case substUsNoVarAny c s1 s2 as nas of Refl -> Refl
substUNoVarAny c s1 s2 (UNode _ _ as) (NVNode nas) =
    case substUsNoVarAny c s1 s2 as nas of Refl -> Refl
substUNoVarAny c s1 s2 (UTyApp f a) (NVTyApp nf na) =
    case substUNoVarAny c s1 s2 f nf of
        Refl -> case substUNoVarAny c s1 s2 a na of Refl -> Refl
substUNoVarAny c s1 s2 (UBind b) (NVBind nb) =
    case substUNoVarAny (Succ c) (shiftU Zero s1) (shiftU Zero s2) b nb of Refl -> Refl
substUNoVarAny c s1 s2 (UNom u) (NVNom nu) =
    case substUNoVarAny c s1 s2 u nu of Refl -> Refl
substUNoVarAny c s1 s2 (UCase sc alts) (NVCase nsc nal) =
    case substUNoVarAny c s1 s2 sc nsc of
        Refl -> case substUsNoVarAny c s1 s2 alts nal of Refl -> Refl
substUNoVarAny c s1 s2 (UCaseLit e _ arms def) (NVCaseLit ne na nd) =
    case substUNoVarAny c s1 s2 e ne of
        Refl -> case substUsNoVarAny (Succ c) (shiftU Zero s1) (shiftU Zero s2) arms na of
            Refl -> case substUNoVarAny (Succ c) (shiftU Zero s1) (shiftU Zero s2) def nd of Refl -> Refl
substUNoVarAny c s1 s2 (UCaseR sc alts) (NVCaseR nsc nal) =
    case substUNoVarAny c s1 s2 sc nsc of
        Refl -> case substUsNoVarAny c s1 s2 alts nal of Refl -> Refl
substUNoVarAny c s1 s2 (UFam _ args) (NVFam nas) =
    case substUsNoVarAny c s1 s2 args nas of Refl -> Refl
substUNoVarAny c s1 s2 (UFix b) (NVFix nb) =
    case substUNoVarAny (Succ c) (shiftU Zero s1) (shiftU Zero s2) b nb of Refl -> Refl

-- | List form of 'substUNoVarAny'.
substUsNoVarAny ::
    foreach (c :: Nat) (s1 :: U) (s2 :: U) (vs :: List U) ->
    NoVarUs c vs ->
    substUs c s1 vs :~: substUs c s2 vs
substUsNoVarAny _ _ _ [] NVNil = Refl
substUsNoVarAny c s1 s2 (v : vs) (NVCons nv nvs) =
    case substUNoVarAny c s1 s2 v nv of
        Refl -> case substUsNoVarAny c s1 s2 vs nvs of Refl -> Refl

-- | Shifting a 'JoinNom' @n@ times at zero preserves joinability.
joinNomShiftUNLocal :: foreach (n :: Nat) (a :: U) (b :: U) -> JoinNom sig a b -> JoinNom sig (shiftUN Zero n a) (shiftUN Zero n b)
joinNomShiftUNLocal Zero _ _ j = j
joinNomShiftUNLocal (Succ n) a b j =
    joinNomShift Zero (shiftUN Zero n a) (shiftUN Zero n b) (joinNomShiftUNLocal n a b j)

-- | Masked closing-substitution congruence for 'JoinNom' under R-Dep.
joinNomActUThinMasked ::
    foreach (th :: Thin) (c :: Nat) (bs :: List Bool) (us1 :: List U) (us2 :: List U) (u :: U) ->
    JoinAtMask sig bs us1 us2 ->
    MaskFree c bs u ->
    JoinNom sig (actUThin th c us1 u) (actUThin th c us2 u)
joinNomActUThinMasked _ _ [] [] [] _ JAMNil MFNil = joinNomRefl
joinNomActUThinMasked th c (True : bs) (u1 : us1) (u2 : us2) u (JAMTrue ju rest) (MFTrue mf) =
    let jRec = joinNomActUThinMasked th (Succ c) bs us1 us2 u rest mf
     in joinNomSubst2 c (shiftUN Zero c u1) (shiftUN Zero c u2) (actUThin th (Succ c) us1 u) (actUThin th (Succ c) us2 u) (joinNomShiftUNLocal c u1 u2 ju) jRec
joinNomActUThinMasked th c (False : bs) (u1 : us1) (u2 : us2) u (JAMFalse rest) (MFFalse nv mf) =
    let jRec = joinNomActUThinMasked th (Succ c) bs us1 us2 u rest mf
        nv1 = noVarActUThinAbove c (Succ c) th us1 u (leRefl (Succ c)) nv
     in case substUNoVarAny c (shiftUN Zero c u1) (shiftUN Zero c u2) (actUThin th (Succ c) us1 u) nv1 of
            Refl -> joinNomSubst2 c (shiftUN Zero c u2) (shiftUN Zero c u2) (actUThin th (Succ c) us1 u) (actUThin th (Succ c) us2 u) joinNomRefl jRec

-- | Shifting a 'CloseSub' list shifts a 'JoinAtMask' witness.
joinAtMaskShiftCloseSub ::
    foreach (th :: Thin) (bs :: List Bool) (sl1 :: List CloseItem) (sl2 :: List CloseItem) ->
    JoinAtMask sig bs (eraseCloseSub sl1) (eraseCloseSub sl2) ->
    JoinAtMask sig bs (eraseCloseSub (shiftCloseSubThin th sl1)) (eraseCloseSub (shiftCloseSubThin th sl2))
joinAtMaskShiftCloseSub _ [] [] [] JAMNil = JAMNil
joinAtMaskShiftCloseSub th (True : bs) (MkCloseItem _ e1 : sl1) (MkCloseItem _ e2 : sl2) (JAMTrue j rest) =
    case eraseShiftEThinLocal th e1 of
        Refl -> case eraseShiftEThinLocal th e2 of
            Refl -> JAMTrue (joinNomShiftThin th (eraseE e1) (eraseE e2) j) (joinAtMaskShiftCloseSub th bs sl1 sl2 rest)
joinAtMaskShiftCloseSub th (False : bs) (_ : sl1) (_ : sl2) (JAMFalse rest) =
    JAMFalse (joinAtMaskShiftCloseSub th bs sl1 sl2 rest)

-- | Helper: thinning commutes with 'eraseE'.
eraseShiftEThinLocal :: foreach (th :: Thin) (e :: Expr) -> eraseE (shiftEThin th e) :~: shiftUThin th (eraseE e)
eraseShiftEThinLocal [] _ = Refl
eraseShiftEThinLocal (c : cs) e = case eraseShiftEThinLocal cs (shiftE c e) of
    Refl -> case eraseShiftE c e of Refl -> Refl

{- | Mode alignment between a local fragment-F 'ModeCtx' and a 'ClosingPair',
certifying that every binder with @rdepAllowInTy == True@ is either a ground
datatype in @U_F@ (so its two closing erasures join) or a coercion entry.
-}
type CPModeOk :: Sig -> List Entry -> ModeCtx -> List Entry -> List Entry -> Thin -> List CloseItem -> List CloseItem -> Type
data CPModeOk sig g mctx w0 w th sl1 sl2 where
    CPModeId :: CPModeOk sig [] [] w0 w th [] []
    CPModeGroundTerm ::
        GroundDecl sig dom d ->
        actTyThin th Zero sl1 a :~: TCon d ->
        CPModeOk sig g mctx w0 w th sl1 sl2 ->
        CPModeOk sig (ETerm a : g) (st : mctx) w0 w th (ci1 : sl1) (ci2 : sl2)
    CPModeGroundRet ::
        GroundDecl sig dom d ->
        actTyThin th Zero sl1 a :~: TCon d ->
        CPModeOk sig g mctx w0 w th sl1 sl2 ->
        CPModeOk sig (ERet a : g) (st : mctx) w0 w th (ci1 : sl1) (ci2 : sl2)
    CPModeOtherTerm ::
        rdepAllowInTy st :~: False ->
        CPModeOk sig g mctx w0 w th sl1 sl2 ->
        CPModeOk sig (ETerm a : g) (st : mctx) w0 w th (ci1 : sl1) (ci2 : sl2)
    CPModeCoer ::
        CPModeOk sig g mctx w0 w th sl1 sl2 ->
        CPModeOk sig (ECoer l r : g) (VSCoer : mctx) w0 w th (ci1 : sl1) (ci2 : sl2)

-- | Helper: thinning preserves @TCon d@.
shiftConThinLocal :: foreach (th :: Thin) (d :: Nat) -> shiftTyThin th (TCon d) :~: TCon d
shiftConThinLocal [] _ = Refl
shiftConThinLocal (_ : cs) d = shiftConThinLocal cs d

-- | Helper: 'actEntryThin' distributes into 'ETerm'.
actEntryThinTermLocal :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (a :: Ty) -> actEntryThin th c sl (ETerm a) :~: ETerm (actTyThin th c sl a)
actEntryThinTermLocal th c [] a = shiftEntryTermThin (liftThinN c th) a
  where
    shiftEntryTermThin :: foreach (th0 :: Thin) (a0 :: Ty) -> shiftEntryThin th0 (ETerm a0) :~: ETerm (shiftTyThin th0 a0)
    shiftEntryTermThin [] _ = Refl
    shiftEntryTermThin (c0 : cs) a0 = shiftEntryTermThin cs (shiftTy c0 a0)
actEntryThinTermLocal th c (_ : rest) a = case actEntryThinTermLocal th (Succ c) rest a of Refl -> Refl

-- | Extract a 'JoinAtMask' witness from a mode-aligned 'ClosingPair'.
cpModeToJoinMask ::
    foreach (sig :: Sig) (g :: List Entry) (mctx :: ModeCtx) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl1 :: List CloseItem) (sl2 :: List CloseItem) ->
    CPModeOk sig g mctx w0 w th sl1 sl2 ->
    ClosingPair sig g w0 w th sl1 sl2 ->
    JoinAtMask sig (rdepMask mctx) (eraseCloseSub sl1) (eraseCloseSub sl2)
cpModeToJoinMask _ [] [] _ _ _ [] [] CPModeId (CPId _ _) = JAMNil
cpModeToJoinMask sig (ETerm a : g) (st : mctx) w0 w th (_ : sl1) (_ : sl2) (CPModeGroundTerm _ eqD rest) (CPCons _ cp er) =
    case actEntryThinTermLocal th Zero sl1 a of
        Refl -> case actEntryThinTermLocal th Zero sl2 a of
            Refl -> case er of
                ERelTerm _ _ _ _ _ _ _ _ _ _ _ sr ->
                    case eqD of
                        Refl -> case sr of
                            MkSemRel _ Refl (SRGround (GroundSettlement _ _ _ r1 r2)) ->
                                let rec = cpModeToJoinMask sig g mctx w0 w th sl1 sl2 rest cp
                                 in case st of
                                        VSFiniteGround -> JAMTrue (MkJoin r1 r2) rec
                                        VSFiniteOther -> JAMFalse rec
                                        VSProgGround -> JAMTrue (MkJoin r1 r2) rec
                                        VSProgOther -> JAMFalse rec
                                        VSCoer -> JAMTrue (MkJoin r1 r2) rec
cpModeToJoinMask sig (ERet a : g) (st : mctx) w0 w th (_ : sl1) (_ : sl2) (CPModeGroundRet _ eqD rest) (CPCons _ cp er) =
    case actEntryThinRet th Zero sl1 a of
        Refl -> case actEntryThinRet th Zero sl2 a of
            Refl -> case er of
                ERelRet _ _ _ _ _ _ _ _ _ _ _ sr ->
                    case eqD of
                        Refl -> case sr of
                            MkSemRel _ Refl (SRGround (GroundSettlement _ _ _ r1 r2)) ->
                                let rec = cpModeToJoinMask sig g mctx w0 w th sl1 sl2 rest cp
                                 in case st of
                                        VSFiniteGround -> JAMTrue (MkJoin r1 r2) rec
                                        VSFiniteOther -> JAMFalse rec
                                        VSProgGround -> JAMTrue (MkJoin r1 r2) rec
                                        VSProgOther -> JAMFalse rec
                                        VSCoer -> JAMTrue (MkJoin r1 r2) rec
cpModeToJoinMask sig (ETerm _ : g) (st : mctx) w0 w th (_ : sl1) (_ : sl2) (CPModeOtherTerm eqF rest) (CPCons _ cp _) =
    case eqF of
        Refl -> JAMFalse (cpModeToJoinMask sig g mctx w0 w th sl1 sl2 rest cp)
cpModeToJoinMask sig (ECoer l r : g) (VSCoer : mctx) w0 w th (_ : sl1) (_ : sl2) (CPModeCoer rest) (CPCons _ cp er) =
    case actEntryThinCoer th Zero sl1 l r of
        Refl -> case actEntryThinCoer th Zero sl2 l r of
            Refl -> case er of
                ERelCoer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ -> JAMTrue joinNomRefl (cpModeToJoinMask sig g mctx w0 w th sl1 sl2 rest cp)

-- | Weaken 'CPModeOk' across any semantic world weakening.
cpModeWk ::
    foreach (sig :: Sig) (g :: List Entry) (mctx :: ModeCtx) (w0 :: List Entry) (w :: List Entry) (w' :: List Entry) (th :: Thin) (th2 :: Thin) (sl1 :: List CloseItem) (sl2 :: List CloseItem) ->
    WorldWk sig th2 w w' ->
    CPModeOk sig g mctx w0 w th sl1 sl2 ->
    CPModeOk sig g mctx w0 w' (appendThin th th2) (shiftCloseSubThin th2 sl1) (shiftCloseSubThin th2 sl2)
cpModeWk _ [] [] _ _ _ _ _ [] [] _ CPModeId = CPModeId
cpModeWk sig (ETerm a : g) (st : mctx) w0 w w' th th2 (_ : sl1) (_ : sl2) ww (CPModeGroundTerm decl eqD rest) =
    case groundDeclIdxIs decl of
        Is d -> case actTyThinWk th th2 Zero sl1 a of
            Refl -> case liftThinNZero th2 of
                Refl -> case eqD of
                    Refl -> case shiftConThinLocal th2 d of
                        Refl -> CPModeGroundTerm decl Refl (cpModeWk sig g mctx w0 w w' th th2 sl1 sl2 ww rest)
cpModeWk sig (ERet a : g) (st : mctx) w0 w w' th th2 (_ : sl1) (_ : sl2) ww (CPModeGroundRet decl eqD rest) =
    case groundDeclIdxIs decl of
        Is d -> case actTyThinWk th th2 Zero sl1 a of
            Refl -> case liftThinNZero th2 of
                Refl -> case eqD of
                    Refl -> case shiftConThinLocal th2 d of
                        Refl -> CPModeGroundRet decl Refl (cpModeWk sig g mctx w0 w w' th th2 sl1 sl2 ww rest)
cpModeWk sig (ETerm _ : g) (_ : mctx) w0 w w' th th2 (_ : sl1) (_ : sl2) ww (CPModeOtherTerm eqF rest) =
    CPModeOtherTerm eqF (cpModeWk sig g mctx w0 w w' th th2 sl1 sl2 ww rest)
cpModeWk sig (ECoer _ _ : g) (VSCoer : mctx) w0 w w' th th2 (_ : sl1) (_ : sl2) ww (CPModeCoer rest) =
    CPModeCoer (cpModeWk sig g mctx w0 w w' th th2 sl1 sl2 ww rest)

-- | Extract the datatype index from a 'GroundDecl' at runtime.
groundDeclIdxIs :: GroundDecl sig dom d -> Is d
groundDeclIdxIs (GroundEmptyDecl lk) = lookupIdxIsLocal lk
groundDeclIdxIs (GroundBoolDecl lk) = lookupIdxIsLocal lk
groundDeclIdxIs (GroundNatDecl lk) = lookupIdxIsLocal lk

-- | Recover the runtime index of a 'Lookup'.
lookupIdxIsLocal :: Lookup xs n x -> Is n
lookupIdxIsLocal LHere = Is Zero
lookupIdxIsLocal (LThere l) = case lookupIdxIsLocal l of Is n -> Is (Succ n)

-- | Left diagonal of 'CPModeOk'.
cpModeDiagLeft ::
    CPModeOk sig g mctx w0 w th sl1 sl2 ->
    CPModeOk sig g mctx w0 w th sl1 sl1
cpModeDiagLeft CPModeId = CPModeId
cpModeDiagLeft (CPModeGroundTerm decl eqD rest) = CPModeGroundTerm decl eqD (cpModeDiagLeft rest)
cpModeDiagLeft (CPModeGroundRet decl eqD rest) = CPModeGroundRet decl eqD (cpModeDiagLeft rest)
cpModeDiagLeft (CPModeOtherTerm eqF rest) = CPModeOtherTerm eqF (cpModeDiagLeft rest)
cpModeDiagLeft (CPModeCoer rest) = CPModeCoer (cpModeDiagLeft rest)

-- | Helper: if @TCon d@ is 'TyEq'-related to @a2@, then @a2 :~: TCon d@.
tyEqConRight :: TyEq sig w (TCon d) a2 -> a2 :~: TCon d
tyEqConRight (MkTyEq _ Refl _ TEqExact) = Refl

-- | Symmetry of 'CPModeOk' (using 'ClosingPair' to transport ground equalities).
cpModeSym ::
    foreach (sig :: Sig) (g :: List Entry) (mctx :: ModeCtx) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl1 :: List CloseItem) (sl2 :: List CloseItem) ->
    CPModeOk sig g mctx w0 w th sl1 sl2 ->
    ClosingPair sig g w0 w th sl1 sl2 ->
    CPModeOk sig g mctx w0 w th sl2 sl1
cpModeSym _ [] [] _ _ _ [] [] CPModeId (CPId _ _) = CPModeId
cpModeSym sig (ETerm a : g) (_ : mctx) w0 w th (_ : sl1) (_ : sl2) (CPModeGroundTerm decl eqD rest) (CPCons _ cp er) =
    case actEntryThinTermLocal th Zero sl1 a of
        Refl -> case actEntryThinTermLocal th Zero sl2 a of
            Refl -> case er of
                ERelTerm _ _ _ _ _ _ _ _ _ _ eq12 _ ->
                    case eqD of
                        Refl -> case tyEqConRight eq12 of
                            Refl -> CPModeGroundTerm decl Refl (cpModeSym sig g mctx w0 w th sl1 sl2 rest cp)
cpModeSym sig (ERet a : g) (_ : mctx) w0 w th (_ : sl1) (_ : sl2) (CPModeGroundRet decl eqD rest) (CPCons _ cp er) =
    case actEntryThinRet th Zero sl1 a of
        Refl -> case actEntryThinRet th Zero sl2 a of
            Refl -> case er of
                ERelRet _ _ _ _ _ _ _ _ _ _ eq12 _ ->
                    case eqD of
                        Refl -> case tyEqConRight eq12 of
                            Refl -> CPModeGroundRet decl Refl (cpModeSym sig g mctx w0 w th sl1 sl2 rest cp)
cpModeSym sig (ETerm _ : g) (_ : mctx) w0 w th (_ : sl1) (_ : sl2) (CPModeOtherTerm eqF rest) (CPCons _ cp _) =
    CPModeOtherTerm eqF (cpModeSym sig g mctx w0 w th sl1 sl2 rest cp)
cpModeSym sig (ECoer _ _ : g) (VSCoer : mctx) w0 w th (_ : sl1) (_ : sl2) (CPModeCoer rest) (CPCons _ cp _) =
    CPModeCoer (cpModeSym sig g mctx w0 w th sl1 sl2 rest cp)

-- | Right diagonal of 'CPModeOk'.
cpModeDiagRight ::
    foreach (sig :: Sig) (g :: List Entry) (mctx :: ModeCtx) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl1 :: List CloseItem) (sl2 :: List CloseItem) ->
    CPModeOk sig g mctx w0 w th sl1 sl2 ->
    ClosingPair sig g w0 w th sl1 sl2 ->
    CPModeOk sig g mctx w0 w th sl2 sl2
cpModeDiagRight sig g mctx w0 w th sl1 sl2 ok cp = cpModeDiagLeft (cpModeSym sig g mctx w0 w th sl1 sl2 ok cp)

-- | Helper: @actTyThin@ preserves @TMultOne@.
actTyThinMultOne :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) -> actTyThin th c sl TMultOne :~: TMultOne
actTyThinMultOne th c [] = go (liftThinN c th)
  where
    go :: foreach (th0 :: Thin) -> shiftTyThin th0 TMultOne :~: TMultOne
    go [] = Refl
    go (_ : cs) = go cs
actTyThinMultOne th c (_ : rest) = case actTyThinMultOne th (Succ c) rest of Refl -> Refl

-- | Helper: @actTyThin@ preserves @TMultMany@.
actTyThinMultMany :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) -> actTyThin th c sl TMultMany :~: TMultMany
actTyThinMultMany th c [] = go (liftThinN c th)
  where
    go :: foreach (th0 :: Thin) -> shiftTyThin th0 TMultMany :~: TMultMany
    go [] = Refl
    go (_ : cs) = go cs
actTyThinMultMany th c (_ : rest) = case actTyThinMultMany th (Succ c) rest of Refl -> Refl

-- | Helper: @actTyThin@ distributes over @TMultMul@.
actTyThinMultMul :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (p :: Ty) (q :: Ty) -> actTyThin th c sl (TMultMul p q) :~: TMultMul (actTyThin th c sl p) (actTyThin th c sl q)
actTyThinMultMul th c [] p q = go (liftThinN c th) p q
  where
    go :: foreach (th0 :: Thin) (p0 :: Ty) (q0 :: Ty) -> shiftTyThin th0 (TMultMul p0 q0) :~: TMultMul (shiftTyThin th0 p0) (shiftTyThin th0 q0)
    go [] _ _ = Refl
    go (c0 : cs) p0 q0 = go cs (shiftTy c0 p0) (shiftTy c0 q0)
actTyThinMultMul th c (_ : rest) p q = case actTyThinMultMul th (Succ c) rest p q of Refl -> Refl

-- | Helper: @actTyThin@ distributes over a zero-param promoted constructor @TPro d i [] []@.
actTyThinProNil :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (d :: Nat) (i :: Nat) -> actTyThin th c sl (TPro d i [] []) :~: TPro d i [] []
actTyThinProNil th c [] d i = go (liftThinN c th) d i
  where
    go :: foreach (th0 :: Thin) (d0 :: Nat) (i0 :: Nat) -> shiftTyThin th0 (TPro d0 i0 [] []) :~: TPro d0 i0 [] []
    go [] _ _ = Refl
    go (_ : cs) d0 i0 = go cs d0 i0
actTyThinProNil th c (_ : rest) d i = case actTyThinProNil th (Succ c) rest d i of Refl -> Refl

-- | Helper: @actTyThin@ distributes over a single-field promoted constructor @TPro d i [] [n]@.
actTyThinProOne :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (d :: Nat) (i :: Nat) (n :: Ty) -> actTyThin th c sl (TPro d i [] [n]) :~: TPro d i [] [actTyThin th c sl n]
actTyThinProOne th c [] d i n = go (liftThinN c th) d i n
  where
    go :: foreach (th0 :: Thin) (d0 :: Nat) (i0 :: Nat) (n0 :: Ty) -> shiftTyThin th0 (TPro d0 i0 [] [n0]) :~: TPro d0 i0 [] [shiftTyThin th0 n0]
    go [] _ _ _ = Refl
    go (c0 : cs) d0 i0 n0 = go cs d0 i0 (shiftTy c0 n0)
actTyThinProOne th c (_ : rest) d i n = case actTyThinProOne th (Succ c) rest d i n of Refl -> Refl

-- | Recover the target context of a 'CoerWk' at runtime.
targetOfLocal :: foreach (w :: List Entry) -> CoerWk th w w' -> Is w'
targetOfLocal w CWId = Is w
targetOfLocal _ (CWStep _ _ _ wm _ rest) = targetOfLocal wm rest

-- | Helper: @actTyThin@ preserves @TTm (EMatch m)@.
actTyThinMatchFlag :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (m :: MatchFlag) -> actTyThin th c sl (TTm (EMatch m)) :~: TTm (EMatch m)
actTyThinMatchFlag th c [] m = go (liftThinN c th) m
  where
    go :: foreach (th0 :: Thin) (m0 :: MatchFlag) -> shiftTyThin th0 (TTm (EMatch m0)) :~: TTm (EMatch m0)
    go [] _ = Refl
    go (_ : cs) m0 = go cs m0
actTyThinMatchFlag th c (_ : rest) m = case actTyThinMatchFlag th (Succ c) rest m of Refl -> Refl

-- | Helper: @actTyThin@ preserves 'TypeHeadLifted'.
actTyThinTypeHeadLifted :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) -> actTyThin th c sl TypeHeadLifted :~: TypeHeadLifted
actTyThinTypeHeadLifted th c [] = go (liftThinN c th)
  where
    go :: foreach (th0 :: Thin) -> shiftTyThin th0 TypeHeadLifted :~: TypeHeadLifted
    go [] = Refl
    go (_ : cs) = go cs
actTyThinTypeHeadLifted th c (_ : rest) = case actTyThinTypeHeadLifted th (Succ c) rest of Refl -> Refl

-- | Helper: 'actTyThin' distributes over a lifted 'TArr'.
actTyThinArrLifted ::
    foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (tm :: TermMode) (mf :: Ty) (mp :: Ty) (a :: Ty) (b :: Ty) ->
    actTyThin th c sl (TArr tm mf mp TypeHeadLifted TypeHeadLifted a b)
        :~: TArr tm (actTyThin th c sl mf) (actTyThin th c sl mp) TypeHeadLifted TypeHeadLifted (actTyThin th c sl a) (actTyThin th c sl b)
actTyThinArrLifted th c sl tm mf mp a b =
    case actTyThinArr th c sl tm mf mp (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) a b of
        Refl -> case actTyThinTypeHeadLifted th c sl of Refl -> Refl

-- | Helper: extract kernel 'HasKind' for a closed fragment-F index type in any context.
idxKindFHasKindLocal :: IdxKindF sig (KVal a) -> HasKind sig g a KType
idxKindFHasKindLocal (IKFData decl) = groundDeclKindLocal decl
idxKindFHasKindLocal (IKFFun decl1 decl2) =
    kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany (groundDeclKindLocal decl1) (groundDeclKindLocal decl2)
idxKindFHasKindLocal IKFMatch = KMatchability
idxKindFHasKindLocal IKFMult = KMultiplicity

-- | Every 'FHasKind' derivation at an index kind @KVal a@ has shape 'ShLeaf'.
fHasKindIdxIsLeaf :: FHasKind sig g mctx t (KVal a) -> tyShape t :~: ShLeaf
fHasKindIdxIsLeaf (FKMatch _) = Refl
fHasKindIdxIsLeaf FKMultOne = Refl
fHasKindIdxIsLeaf FKMultMany = Refl
fHasKindIdxIsLeaf (FKMultMul _ _) = Refl
fHasKindIdxIsLeaf (FKVarO _ _ _) = Refl
fHasKindIdxIsLeaf (FKVarR _ _ _) = Refl
fHasKindIdxIsLeaf (FKPro _ _ _) = Refl
fHasKindIdxIsLeaf (FKTm _ _ _ _ _) = Refl

-- | Helper: build 'KindAgree' from two unique kindings at the same kind.
kindAgreeSame :: HasKind sig w t1 k -> HasKind sig w t2 k -> KindAgree sig w t1 t2
kindAgreeSame h1 h2 =
    KindAgree
        (\h -> case kindUnique h h1 of Refl -> h2)
        (\h -> case kindUnique h h2 of Refl -> h1)

{- | Standalone R-Dep Lemma K for 'FHasKind': any two closing substitutions
whose @True@-masked entries join map every fragment-F kinding derivation to
'TyEq'-related closed types, without calling term or coercion semantics.
-}
lemmaKMasked ::
    foreach (sig :: Sig) (g :: List Entry) (mctx :: ModeCtx) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl1 :: List CloseItem) (sl2 :: List CloseItem) (t :: Ty) ->
    CoerCtx w ->
    CloseSub Irrel sig g w0 w th sl1 ->
    CloseSub Irrel sig g w0 w th sl2 ->
    JoinAtMask sig (rdepMask mctx) (eraseCloseSub sl1) (eraseCloseSub sl2) ->
    FHasKind sig (appendCtx g w0) (appendModeCtx mctx (coerModeCtx w0)) t k ->
    TyEq sig w (actTyThin th Zero sl1 t) (actTyThin th Zero sl2 t)
lemmaKMasked _ _ _ _ _ th sl1 sl2 TMatchability _ _ _ _ FKMatchability =
    case actTyThinMatch th Zero sl1 of
        Refl -> case actTyThinMatch th Zero sl2 of
            Refl -> MkTyEq ShMatchTy Refl Refl TEqExact
lemmaKMasked sig _ _ _ w th sl1 sl2 (TTm (EMatch m)) _ _ _ _ (FKMatch _) =
    case actTyThinMatchFlag th Zero sl1 m of
        Refl -> case actTyThinMatchFlag th Zero sl2 m of
            Refl -> tyEqRefl sig w (TTm (EMatch m))
lemmaKMasked _ _ _ _ _ th sl1 sl2 TMultiplicity _ _ _ _ FKMultiplicity =
    case actTyThinMult th Zero sl1 of
        Refl -> case actTyThinMult th Zero sl2 of
            Refl -> MkTyEq ShMultTy Refl Refl TEqExact
lemmaKMasked sig _ _ _ w th sl1 sl2 TMultOne _ _ _ _ FKMultOne =
    case actTyThinMultOne th Zero sl1 of
        Refl -> case actTyThinMultOne th Zero sl2 of
            Refl -> tyEqRefl sig w TMultOne
lemmaKMasked sig _ _ _ w th sl1 sl2 TMultMany _ _ _ _ FKMultMany =
    case actTyThinMultMany th Zero sl1 of
        Refl -> case actTyThinMultMany th Zero sl2 of
            Refl -> tyEqRefl sig w TMultMany
lemmaKMasked sig g mctx w0 w th sl1 sl2 (TMultMul p q) cc sub1 sub2 jmask (FKMultMul fp fq) =
    case actTyThinMultMul th Zero sl1 p q of
        Refl -> case actTyThinMultMul th Zero sl2 p q of
            Refl ->
                let hp1 = closeSubKind sig g w0 w th sl1 p sub1 (fHasKindToHasKind fp)
                    hp2 = closeSubKind sig g w0 w th sl2 p sub2 (fHasKindToHasKind fp)
                    hq1 = closeSubKind sig g w0 w th sl1 q sub1 (fHasKindToHasKind fq)
                    hq2 = closeSubKind sig g w0 w th sl2 q sub2 (fHasKindToHasKind fq)
                 in case closedKindActThin th Zero sl1 (CKTy CTMultTy) of
                        Refl -> case closedKindActThin th Zero sl2 (CKTy CTMultTy) of
                            Refl -> case fHasKindIdxIsLeaf fp of
                                Refl -> case fHasKindIdxIsLeaf fq of
                                    Refl -> case tyShapeActTyThin sig g w0 w th sl1 p sub1 (fHasKindToHasKind fp) of
                                        Refl -> case tyShapeActTyThin sig g w0 w th sl1 q sub1 (fHasKindToHasKind fq) of
                                            Refl ->
                                                case lemmaKMasked sig g mctx w0 w th sl1 sl2 p cc sub1 sub2 jmask fp of
                                                    MkTyEq ShLeaf _ _ (TEqLeaf _ _ lrp) ->
                                                        case lemmaKMasked sig g mctx w0 w th sl1 sl2 q cc sub1 sub2 jmask fq of
                                                            MkTyEq ShLeaf _ _ (TEqLeaf _ _ lrq) ->
                                                                case leafToIdxEq sig (actTyThin th Zero sl1 p) (actTyThin th Zero sl2 p) IKFMult hp1 lrp of
                                                                    IEMult jp -> case leafToIdxEq sig (actTyThin th Zero sl1 q) (actTyThin th Zero sl2 q) IKFMult hq1 lrq of
                                                                        IEMult jq ->
                                                                            let ka = kindAgreeSame (KMultMul hp1 hq1) (KMultMul hp2 hq2)
                                                                                up1 = eraseTy (actTyThin th Zero sl1 p)
                                                                                up2 = eraseTy (actTyThin th Zero sl2 p)
                                                                                uq1 = eraseTy (actTyThin th Zero sl1 q)
                                                                                uq2 = eraseTy (actTyThin th Zero sl2 q)
                                                                                tag13 = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))
                                                                                jm = joinNomNode tag13 Zero [UNom up1, UNom uq1] [UNom up2, UNom uq2] (ACons2 (joinNomNom jp) (ACons2 (joinNomNom jq) ANil2))
                                                                             in MkTyEq ShLeaf Refl Refl (TEqLeaf Refl Refl (LeafJoin ka jm))
                                                            MkTyEq ShMatchTy s1 _ _ -> case s1 of {}
                                                            MkTyEq ShMultTy s1 _ _ -> case s1 of {}
                                                            MkTyEq (ShCon _) s1 _ _ -> case s1 of {}
                                                            MkTyEq (ShApp _ _) s1 _ _ -> case s1 of {}
                                                            MkTyEq (ShArr _ _ _ _ _) s1 _ _ -> case s1 of {}
                                                            MkTyEq (ShPi _ _ _ _ _) s1 _ _ -> case s1 of {}
                                                            MkTyEq (ShCoArr _ _ _) s1 _ _ -> case s1 of {}
                                                            MkTyEq ShOther s1 _ _ -> case s1 of {}
                                                    MkTyEq ShMatchTy s1 _ _ -> case s1 of {}
                                                    MkTyEq ShMultTy s1 _ _ -> case s1 of {}
                                                    MkTyEq (ShCon _) s1 _ _ -> case s1 of {}
                                                    MkTyEq (ShApp _ _) s1 _ _ -> case s1 of {}
                                                    MkTyEq (ShArr _ _ _ _ _) s1 _ _ -> case s1 of {}
                                                    MkTyEq (ShPi _ _ _ _ _) s1 _ _ -> case s1 of {}
                                                    MkTyEq (ShCoArr _ _ _) s1 _ _ -> case s1 of {}
                                                    MkTyEq ShOther s1 _ _ -> case s1 of {}
lemmaKMasked _ _ _ _ _ th sl1 sl2 (TCon d) _ _ _ _ (FKGroundCon _ _) =
    case actTyThinCon th Zero sl1 d of
        Refl -> case actTyThinCon th Zero sl2 d of
            Refl -> MkTyEq (ShCon d) Refl Refl TEqExact
lemmaKMasked sig g mctx w0 w th sl1 sl2 t cc sub1 sub2 jmask (FKEq _ _ fk0 fl fr _) =
    case t of
        TApp (TApp (TApp (TCon d) k0) l) r ->
            case actTyThinConApp th Zero sl1 d [k0, l, r] of
                Refl -> case actTyThinConApp th Zero sl2 d [k0, l, r] of
                    Refl ->
                        case lemmaKMasked sig g mctx w0 w th sl1 sl2 k0 cc sub1 sub2 jmask fk0 of
                            MkTyEq shK sk1 sk2 eqK -> case lemmaKMasked sig g mctx w0 w th sl1 sl2 l cc sub1 sub2 jmask fl of
                                MkTyEq shL sl1Eq sl2Eq eqL -> case lemmaKMasked sig g mctx w0 w th sl1 sl2 r cc sub1 sub2 jmask fr of
                                    MkTyEq shR sr1Eq sr2Eq eqR ->
                                        MkTyEq
                                            (ShApp (ShApp (ShApp (ShCon d) shK) shL) shR)
                                            (case sk1 of Refl -> case sl1Eq of Refl -> case sr1Eq of Refl -> Refl)
                                            (case sk2 of Refl -> case sl2Eq of Refl -> case sr2Eq of Refl -> Refl)
                                            (TEqApp (TEqApp (TEqApp TEqExact eqK) eqL) eqR)
lemmaKMasked sig g mctx w0 w th sl1 sl2 (TArr tm mf mp _ _ a b) cc sub1 sub2 jmask (FKArr _ fmf fmp fa fb _ _) =
    case actTyThinArrLifted th Zero sl1 tm mf mp a b of
        Refl -> case actTyThinArrLifted th Zero sl2 tm mf mp a b of
            Refl -> case lemmaKMasked sig g mctx w0 w th sl1 sl2 mf cc sub1 sub2 jmask fmf of
                MkTyEq shMf smf1 smf2 emf -> case lemmaKMasked sig g mctx w0 w th sl1 sl2 mp cc sub1 sub2 jmask fmp of
                    MkTyEq shMp smp1 smp2 emp -> case lemmaKMasked sig g mctx w0 w th sl1 sl2 a cc sub1 sub2 jmask fa of
                        MkTyEq shA sa1 sa2 ea -> case lemmaKMasked sig g mctx w0 w th sl1 sl2 b cc sub1 sub2 jmask fb of
                            MkTyEq shB sb1 sb2 eb ->
                                MkTyEq
                                    (ShArr tm shMf shMp shA shB)
                                    (case smf1 of Refl -> case smp1 of Refl -> case sa1 of Refl -> case sb1 of Refl -> Refl)
                                    (case smf2 of Refl -> case smp2 of Refl -> case sa2 of Refl -> case sb2 of Refl -> Refl)
                                    (TEqArr emf emp ea eb)
lemmaKMasked sig g mctx w0 w th sl1 sl2 (TPi ModeL vis mp (TCon d) b) cc sub1 sub2 jmask (FKPi _ decl _ fmp fb) =
    case actTyThinPi th Zero sl1 ModeL vis mp (TCon d) b of
        Refl -> case actTyThinPi th Zero sl2 ModeL vis mp (TCon d) b of
            Refl -> case actTyThinCon th Zero sl1 d of
                Refl -> case actTyThinCon th Zero sl2 d of
                    Refl -> case lemmaKMasked sig g mctx w0 w th sl1 sl2 mp cc sub1 sub2 jmask fmp of
                        MkTyEq shMp smp1 smp2 emp ->
                            let hb = fHasKindToHasKind fb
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
                                                                        jmask' = JAMTrue (joinNomRefl @sig @(eraseE arg)) jmask
                                                                     in case lemmaKMasked sig (ERet (TCon d) : g) (VSFiniteGround : mctx) w0 w th (MkCloseItem (RANom (CoRefl unitBody)) arg : sl1) (MkCloseItem (RANom (CoRefl unitBody)) arg : sl2) b cc sub1' sub2' jmask' fb of
                                                                            MkTyEq _ s1' _ eqB ->
                                                                                case tyShapeInstTmGround (actTyThin th (Succ Zero) sl1 b) arg val of
                                                                                    Refl -> case s1' of Refl -> eqB
                                                    )
                                                )
lemmaKMasked sig g mctx w0 w th sl1 sl2 (TPi ModeP vis mp (TCon d) b) cc sub1 sub2 jmask (FKPi _ decl _ fmp fb) =
    case actTyThinPi th Zero sl1 ModeP vis mp (TCon d) b of
        Refl -> case actTyThinPi th Zero sl2 ModeP vis mp (TCon d) b of
            Refl -> case actTyThinCon th Zero sl1 d of
                Refl -> case actTyThinCon th Zero sl2 d of
                    Refl -> case lemmaKMasked sig g mctx w0 w th sl1 sl2 mp cc sub1 sub2 jmask fmp of
                        MkTyEq shMp smp1 smp2 emp ->
                            let hb = fHasKindToHasKind fb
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
                                                            Is th2 -> case targetOfLocal w wk2 of
                                                                Is w' ->
                                                                    let cc' = coerWkTarget cc wk2
                                                                        sub1W = closeSubWk sig g w0 w th sl1 sub1 wk2
                                                                        sub2W = closeSubWk sig g w0 w th sl2 sub2 wk2
                                                                        jmaskW = joinAtMaskShiftCloseSub th2 (rdepMask mctx) sl1 sl2 jmask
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
                                                                                                jmask' = JAMTrue (joinNomRefl @sig @(eraseE arg)) jmaskW
                                                                                             in case liftThinNSucc Zero th2 of
                                                                                                    Refl -> case liftThinNZero th2 of
                                                                                                        Refl -> case actTyThinWk th th2 (Succ Zero) sl1 b of
                                                                                                            Refl -> case actTyThinWk th th2 (Succ Zero) sl2 b of
                                                                                                                Refl ->
                                                                                                                    case lemmaKMasked sig (ERet (TCon d) : g) (VSProgGround : mctx) w0 w' th' (MkCloseItem (RANom (CoRefl unitBody)) arg : sl1W) (MkCloseItem (RANom (CoRefl unitBody)) arg : sl2W) b cc' sub1' sub2' jmask' fb of
                                                                                                                        MkTyEq _ s1' _ eqB ->
                                                                                                                            case tyShapeInstTmTyped (shiftTyThin (liftThin th2) (actTyThin th (Succ Zero) sl1 b)) arg dArg Refl of
                                                                                                                                Refl -> case tyShapeShiftThin (liftThin th2) (actTyThin th (Succ Zero) sl1 b) of
                                                                                                                                    Refl -> case s1' of Refl -> eqB
                                                    )
                                                )
lemmaKMasked sig g mctx w0 w th sl1 sl2 (TCoArr k1 k2 l r b) cc sub1 sub2 jmask (FKCoArr _ _ fl fr fb _) =
    case actTyThinCoArr th Zero sl1 k1 k2 l r b of
        Refl -> case actTyThinCoArr th Zero sl2 k1 k2 l r b of
            Refl -> case lemmaKMasked sig g mctx w0 w th sl1 sl2 l cc sub1 sub2 jmask fl of
                MkTyEq sh1 sl1Eq sl2Eq el -> case lemmaKMasked sig g mctx w0 w th sl1 sl2 r cc sub1 sub2 jmask fr of
                    MkTyEq sh2 sr1Eq sr2Eq er ->
                        case actEntryThinCoer th Zero sl1 l r of
                            Refl -> case actEntryThinCoer th Zero sl2 l r of
                                Refl ->
                                    let hb = fHasKindToHasKind fb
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
                                                                    Is th2 -> case targetOfLocal w wk2 of
                                                                        Is w' ->
                                                                            let cc' = coerWkTarget cc wk2
                                                                                sub1W = closeSubWk sig g w0 w th sl1 sub1 wk2
                                                                                sub2W = closeSubWk sig g w0 w th sl2 sub2 wk2
                                                                                jmaskW = joinAtMaskShiftCloseSub th2 (rdepMask mctx) sl1 sl2 jmask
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
                                                                                                                                jmask' = JAMTrue (joinNomRefl @sig @(eraseE (ETy unitBody))) jmaskW
                                                                                                                             in case lemmaKMasked sig (ECoer l r : g) (VSCoer : mctx) w0 w' th' (MkCloseItem (RANom c1) (ETy unitBody) : sl1W) (MkCloseItem (RANom c2) (ETy unitBody) : sl2W) b cc' sub1' sub2' jmask' fb of
                                                                                                                                    MkTyEq _ s1' _ eqB ->
                                                                                                                                        case tyShapeInstCo (shiftTyThin (liftThin th2) (actTyThin th (Succ Zero) sl1 b)) c1 (noVarZeroLiftThin th2 (actTyThin th (Succ Zero) sl1 b) nv1) of
                                                                                                                                            Refl -> case tyShapeShiftThin (liftThin th2) (actTyThin th (Succ Zero) sl1 b) of
                                                                                                                                                Refl -> case s1' of Refl -> eqB
                                                            )
                                                        )
lemmaKMasked sig g mctx w0 w th sl1 sl2 (TVar x) _ sub1 sub2 jmask (FKVarO lk ik mf) =
    lemmaKMaskedLeaf sig g mctx w0 w th sl1 sl2 (TVar x) sub1 sub2 jmask ik (KVarO lk (liftedResult (idxKindFHasKindLocal ik))) Refl mf
lemmaKMasked sig g mctx w0 w th sl1 sl2 (TVar x) _ sub1 sub2 jmask (FKVarR lk ik mf) =
    lemmaKMaskedLeaf sig g mctx w0 w th sl1 sl2 (TVar x) sub1 sub2 jmask ik (KVarR lk (liftedResult (idxKindFHasKindLocal ik))) Refl mf
lemmaKMasked sig _ _ _ w th sl1 sl2 (TPro d i [] []) _ _ _ _ (FKPro _ _ FProNil) =
    case actTyThinProNil th Zero sl1 d i of
        Refl -> case actTyThinProNil th Zero sl2 d i of
            Refl -> tyEqRefl sig w (TPro d i [] [])
lemmaKMasked sig g mctx w0 w th sl1 sl2 (TPro d i [] [n]) cc sub1 sub2 jmask (FKPro decl hk (FProNat declN fn)) =
    case actTyThinProOne th Zero sl1 d i n of
        Refl -> case actTyThinProOne th Zero sl2 d i n of
            Refl ->
                let hk1 = closeSubKind sig g w0 w th sl1 (TPro d i [] [n]) sub1 hk
                    hk2 = closeSubKind sig g w0 w th sl2 (TPro d i [] [n]) sub2 hk
                    hn1 = closeSubKind sig g w0 w th sl1 n sub1 (fHasKindToHasKind fn)
                 in case closedKindActThin th Zero sl1 (idxKindFToClosed (IKFData decl)) of
                        Refl -> case closedKindActThin th Zero sl2 (idxKindFToClosed (IKFData decl)) of
                            Refl -> case closedKindActThin th Zero sl1 (idxKindFToClosed (IKFData declN)) of
                                Refl -> case fHasKindIdxIsLeaf fn of
                                    Refl -> case tyShapeActTyThin sig g w0 w th sl1 n sub1 (fHasKindToHasKind fn) of
                                        Refl ->
                                            case lemmaKMasked sig g mctx w0 w th sl1 sl2 n cc sub1 sub2 jmask fn of
                                                MkTyEq ShLeaf _ _ (TEqLeaf _ _ lrn) ->
                                                    case leafToIdxEq sig (actTyThin th Zero sl1 n) (actTyThin th Zero sl2 n) (IKFData declN) hn1 lrn of
                                                        IEData _ obsN ->
                                                            let n1u = eraseTy (actTyThin th Zero sl1 n)
                                                                n2u = eraseTy (actTyThin th Zero sl2 n)
                                                                ka = kindAgreeSame hk1 hk2
                                                             in MkTyEq
                                                                    ShLeaf
                                                                    Refl
                                                                    Refl
                                                                    ( TEqLeaf
                                                                        Refl
                                                                        Refl
                                                                        ( LeafIdx
                                                                            (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon d))
                                                                            (IKFData decl)
                                                                            hk1
                                                                            hk2
                                                                            ka
                                                                            (IEData decl (allObsConCong sig (Succ d) i [n1u] [n2u] (AOLCons obsN AOLNil)))
                                                                        )
                                                                    )
                                                MkTyEq ShMatchTy s1 _ _ -> case s1 of {}
                                                MkTyEq ShMultTy s1 _ _ -> case s1 of {}
                                                MkTyEq (ShCon _) s1 _ _ -> case s1 of {}
                                                MkTyEq (ShApp _ _) s1 _ _ -> case s1 of {}
                                                MkTyEq (ShArr _ _ _ _ _) s1 _ _ -> case s1 of {}
                                                MkTyEq (ShPi _ _ _ _ _) s1 _ _ -> case s1 of {}
                                                MkTyEq (ShCoArr _ _ _) s1 _ _ -> case s1 of {}
                                                MkTyEq ShOther s1 _ _ -> case s1 of {}
lemmaKMasked _ _ _ _ _ _ _ _ (TPro _ _ [] (_ : _ : _)) _ _ _ _ (FKPro _ _ fargs) = case fargs of {}
lemmaKMasked sig g mctx w0 w th sl1 sl2 (TTm e) _ sub1 sub2 jmask (FKTm ik _ _ hk mf) =
    lemmaKMaskedLeaf sig g mctx w0 w th sl1 sl2 (TTm e) sub1 sub2 jmask ik hk Refl mf

-- | Shared leaf case for 'lemmaKMasked' ('FKVarO', 'FKVarR', 'FKTm').
lemmaKMaskedLeaf ::
    foreach (sig :: Sig) (g :: List Entry) (mctx :: ModeCtx) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl1 :: List CloseItem) (sl2 :: List CloseItem) (t :: Ty) ->
    CloseSub Irrel sig g w0 w th sl1 ->
    CloseSub Irrel sig g w0 w th sl2 ->
    JoinAtMask sig (rdepMask mctx) (eraseCloseSub sl1) (eraseCloseSub sl2) ->
    IdxKindF sig k ->
    HasKind sig (appendCtx g w0) t k ->
    tyShape t :~: ShLeaf ->
    MaskFree Zero (rdepMask (appendModeCtx mctx (coerModeCtx w0))) (eraseTy t) ->
    TyEq sig w (actTyThin th Zero sl1 t) (actTyThin th Zero sl2 t)
lemmaKMaskedLeaf sig g mctx w0 w th sl1 sl2 t sub1 sub2 jmask ik hk eqSh mf =
    let hk1 = closeSubKind sig g w0 w th sl1 t sub1 hk
        hk2 = closeSubKind sig g w0 w th sl2 t sub2 hk
        ck = idxKindFToClosed ik
     in case closedKindActThin th Zero sl1 ck of
            Refl -> case closedKindActThin th Zero sl2 ck of
                Refl -> case tyShapeActTyThin sig g w0 w th sl1 t sub1 hk of
                    Refl -> case tyShapeActTyThin sig g w0 w th sl2 t sub2 hk of
                        Refl -> case eqSh of
                            Refl -> case eraseActTyThin th Zero sl1 t of
                                Refl -> case eraseActTyThin th Zero sl2 t of
                                    Refl -> case rdepMaskAppend mctx (coerModeCtx w0) of
                                        Refl ->
                                            let mfLoc = maskFreePrefix Zero (rdepMask mctx) (rdepMask (coerModeCtx w0)) (eraseTy t) mf
                                                j = joinNomActUThinMasked th Zero (rdepMask mctx) (eraseCloseSub sl1) (eraseCloseSub sl2) (eraseTy t) jmask mfLoc
                                             in MkTyEq ShLeaf Refl Refl (TEqLeaf Refl Refl (LeafJoin (kindAgreeSame hk1 hk2) j))

--------------------------------------------------------------------------------
-- Part 2: Erased and syntax action helpers
--------------------------------------------------------------------------------

-- | The erased coercion token 'UBulletU' is closed.
uBulletClosed :: ClosedU UBulletU
uBulletClosed = SUNode SUsNil

-- | 'Apart' is invariant under thinning.
apartShiftThin :: foreach (th :: Thin) -> Apart t1 t2 -> Apart (shiftTyThin th t1) (shiftTyThin th t2)
apartShiftThin [] ap = ap
apartShiftThin (c : cs) ap = apartShiftThin cs (apartShift @c ap)

-- | 'Apart' is invariant under 'actTyThin'.
apartActTyThin :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) -> Apart t1 t2 -> Apart (actTyThin th c sl t1) (actTyThin th c sl t2)
apartActTyThin th c [] ap = apartShiftThin (liftThinN c th) ap
apartActTyThin th c (item : rest) ap = apartSubst @c @(shiftReplN c (closeItemRepl item)) (apartActTyThin th (Succ c) rest ap)

-- | Helper: shifting a type at @i <= c@ commutes with @actTyThin th c sl@.
actTyThinShiftCommLocal ::
    foreach (i :: Nat) (c :: Nat) (th :: Thin) (sl :: List CloseItem) (t :: Ty) ->
    LE i c ->
    actTyThin th (Succ c) sl (shiftTy i t) :~: shiftTy i (actTyThin th c sl t)
actTyThinShiftCommLocal i c th [] t le = go i c th t le
  where
    go :: foreach (i0 :: Nat) (c0 :: Nat) (th0 :: Thin) (t0 :: Ty) -> LE i0 c0 -> shiftTyThin (liftThinN (Succ c0) th0) (shiftTy i0 t0) :~: shiftTy i0 (shiftTyThin (liftThinN c0 th0) t0)
    go _ _ [] _ _ = Refl
    go i0 c0 (x : xs) t0 le0 =
        case liftThinNConsLocal (Succ c0) x xs of
            Refl -> case liftThinNConsLocal c0 x xs of
                Refl -> case shiftShiftTy @i0 @(addNat c0 x) (leTrans le0 (leAddNatRLocal c0 x)) t0 of
                    Refl -> go i0 c0 xs (shiftTy (addNat c0 x) t0) le0
    liftThinNConsLocal :: foreach (n :: Nat) (a :: Nat) (as :: Thin) -> liftThinN n (a : as) :~: addNat n a : liftThinN n as
    liftThinNConsLocal Zero _ _ = Refl
    liftThinNConsLocal (Succ n) a as = case liftThinNConsLocal n a as of Refl -> Refl
    leAddNatRLocal :: foreach (n :: Nat) (m :: Nat) -> LE n (addNat n m)
    leAddNatRLocal Zero _ = LEZero
    leAddNatRLocal (Succ n) m = LESucc (leAddNatRLocal n m)
actTyThinShiftCommLocal i c th (item : rest) t le =
    case actTyThinShiftCommLocal i (Succ c) th rest t (leSuccR le) of
        Refl -> case shiftReplAtLeLocal i c (closeItemRepl item) le of
            Refl -> shiftSubstTy i c le (shiftReplN c (closeItemRepl item)) (actTyThin th (Succ c) rest t)
  where
    shiftReplAtLeLocal :: foreach (i0 :: Nat) (c0 :: Nat) (r0 :: Repl) -> LE i0 c0 -> shiftRepl i0 (shiftReplN c0 r0) :~: shiftReplN (Succ c0) r0
    shiftReplAtLeLocal Zero _ _ LEZero = Refl
    shiftReplAtLeLocal (Succ i0) (Succ c0) r0 (LESucc le0) =
        case shiftShiftRepl @Zero @i0 LEZero (shiftReplN c0 r0) of
            Refl -> case shiftReplAtLeLocal i0 c0 r0 le0 of Refl -> Refl

-- | Cancelling a single top shift under a non-empty 'actTyThin'.
actTyThinConsShiftLocal ::
    foreach (th :: Thin) (ci :: CloseItem) (sl :: List CloseItem) (t :: Ty) ->
    actTyThin th Zero (ci : sl) (shiftTy Zero t) :~: actTyThin th Zero sl t
actTyThinConsShiftLocal th ci sl t =
    case actTyThinShiftCommLocal Zero Zero th sl t LEZero of
        Refl -> substShiftTy Zero (closeItemRepl ci) (actTyThin th Zero sl t)

-- | For a fresh type @r@, @actTyThin th Zero sl (lowerTy r)@ equals @actTyThin th Zero (ci : sl) r@.
actTyThinLower ::
    foreach (th :: Thin) (ci :: CloseItem) (sl :: List CloseItem) (r :: Ty) ->
    FreshTy Zero r ->
    actTyThin th Zero sl (lowerTy r) :~: actTyThin th Zero (ci : sl) r
actTyThinLower th ci sl r fr =
    case lowerFresh r fr of
        Refl -> symEqLocal (actTyThinConsShiftLocal th ci sl (lowerTy r))
  where
    symEqLocal :: a :~: b -> b :~: a
    symEqLocal Refl = Refl

-- | Helper: @actTyThin@ distributes over @applyTyArgs acc ts@.
actTyThinApplyTyArgs ::
    foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (acc :: Ty) (ts :: List Ty) ->
    actTyThin th c sl (applyTyArgs acc ts) :~: applyTyArgs (actTyThin th c sl acc) (actTysThin th c sl ts)
actTyThinApplyTyArgs _ _ _ _ [] = Refl
actTyThinApplyTyArgs th c sl acc (t : ts) =
    case actTyThinApplyTyArgs th c sl (TApp acc t) ts of
        Refl -> case actTyThinApp th c sl acc t of Refl -> Refl

-- | Helper: @actTyThin@ distributes over @tConApp d ts@.
actTyThinConApp ::
    foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (d :: Nat) (ts :: List Ty) ->
    actTyThin th c sl (tConApp d ts) :~: tConApp d (actTysThin th c sl ts)
actTyThinConApp th c sl d ts =
    case actTyThinApplyTyArgs th c sl (TCon d) ts of
        Refl -> case actTyThinCon th c sl d of Refl -> Refl

-- | Helper: @actTyThin@ commutes with 'reflect'.
actTyThinReflect ::
    foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (e :: Expr) ->
    actTyThin th c sl (reflect e) :~: reflect (actEThin th c sl e)
actTyThinReflect th c [] e = go (liftThinN c th) e
  where
    go :: foreach (th0 :: Thin) (e0 :: Expr) -> shiftTyThin th0 (reflect e0) :~: reflect (shiftEThin th0 e0)
    go [] _ = Refl
    go (c0 : cs) e0 = case shiftReflect c0 e0 of Refl -> go cs (shiftE c0 e0)
actTyThinReflect th c (MkCloseItem k0 e0 : rest) e =
    case actTyThinReflect th (Succ c) rest e of
        Refl -> case shiftReplNCoh c k0 e0 of
            Refl -> substReflect c (shiftEvidenceN c k0) (shiftEN c e0) (actEThin th (Succ c) rest e)

-- | Helper: @actTyThin@ at any cutoff @c@ commutes with 'instTm' at zero via @substInstTm@.
actTyThinInstTmAt ::
    foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (b :: Ty) (e :: Expr) ->
    actTyThin th c sl (instTm b e) :~: instTm (actTyThin th (Succ c) sl b) (actEThin th c sl e)
actTyThinInstTmAt th c [] b e =
    case liftThinNSucc c th of
        Refl -> go (liftThinN c th) b e
  where
    go :: foreach (th0 :: Thin) (b0 :: Ty) (e0 :: Expr) -> shiftTyThin th0 (instTm b0 e0) :~: instTm (shiftTyThin (liftThin th0) b0) (shiftEThin th0 e0)
    go = shiftTyThinInstTm
actTyThinInstTmAt th c (MkCloseItem k0 e0 : rest) b e =
    case actTyThinInstTmAt th (Succ c) rest b e of
        Refl -> case shiftReplNCoh c k0 e0 of
            Refl -> case shiftReplAtZeroC c (closeItemRepl (MkCloseItem k0 e0)) of
                Refl -> substInstTm c (shiftEvidenceN c k0) (shiftEN c e0) (actTyThin th (Succ (Succ c)) rest b) (actEThin th (Succ c) rest e)
  where
    shiftReplAtZeroC :: foreach (n :: Nat) (r0 :: Repl) -> shiftRepl Zero (shiftReplN n r0) :~: shiftReplN (Succ n) r0
    shiftReplAtZeroC _ _ = Refl

-- | Helper: @actTyThin@ commutes with 'instTm'.
actTyThinInstTm ::
    foreach (th :: Thin) (sl :: List CloseItem) (b :: Ty) (e :: Expr) ->
    actTyThin th Zero sl (instTm b e) :~: instTm (actTyThin th (Succ Zero) sl b) (actEThin th Zero sl e)
actTyThinInstTm th sl b e = actTyThinInstTmAt th Zero sl b e

-- | Helper: @actTyThin@ at any cutoff @c@ commutes with 'instCo' at zero via @substInstCo@.
actTyThinInstCoAt ::
    foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (b :: Ty) (co :: Co) ->
    actTyThin th c sl (instCo b co) :~: instCo (actTyThin th (Succ c) sl b) (actCoThin th c sl co)
actTyThinInstCoAt th c [] b co =
    case liftThinNSucc c th of
        Refl -> shiftTyThinInstCo (liftThinN c th) b co
actTyThinInstCoAt th c (ci : rest) b co =
    case actTyThinInstCoAt th (Succ c) rest b co of
        Refl -> substInstCo c (shiftReplN c (closeItemRepl ci)) (actTyThin th (Succ (Succ c)) rest b) (actCoThin th (Succ c) rest co)

-- | Helper: @actTyThin@ commutes with 'instCo'.
actTyThinInstCo ::
    foreach (th :: Thin) (sl :: List CloseItem) (b :: Ty) (co :: Co) ->
    actTyThin th Zero sl (instCo b co) :~: instCo (actTyThin th (Succ Zero) sl b) (actCoThin th Zero sl co)
actTyThinInstCo th sl b co = actTyThinInstCoAt th Zero sl b co

-- | Cancelling @n@ leading shifts against @n@ leading items of 'actTyThin'.
actTyThinShiftN ::
    foreach (th :: Thin) (n :: Nat) (pre :: List CloseItem) (sl :: List CloseItem) (t :: Ty) ->
    SameLenClose n pre ->
    actTyThin th Zero (appendClose pre sl) (shiftTyN n t) :~: actTyThin th Zero sl t
actTyThinShiftN _ Zero [] _ _ SLCZero = Refl
actTyThinShiftN th (Succ n) (ci : pre) sl t (SLCSucc rest) =
    case actTyThinConsShiftLocal th ci (appendClose pre sl) (shiftTyN n t) of
        Refl -> actTyThinShiftN th n pre sl t rest

-- | Length equality witness between a 'Nat' and a 'List CloseItem'.
type SameLenClose :: Nat -> List CloseItem -> Type
data SameLenClose n xs where
    SLCZero :: SameLenClose Zero []
    SLCSucc :: SameLenClose n xs -> SameLenClose (Succ n) (x : xs)

-- | Append two closing-item lists.
appendClose :: List CloseItem -> List CloseItem -> List CloseItem
appendClose [] ys = ys
appendClose (x : xs) ys = x : appendClose xs ys

--------------------------------------------------------------------------------
-- Part 3: Erased-term distribution, case/match reduction, and cast trick
--------------------------------------------------------------------------------

-- | Every mode-aligned fragment-F context is invariant under 'relCtx'.
cpModeRelCtx ::
    CPModeOk sig g mctx w0 w th sl1 sl2 ->
    CoerCtx w0 ->
    relCtx (appendCtx g w0) :~: appendCtx g w0
cpModeRelCtx CPModeId cc0 = coerCtxRel cc0
cpModeRelCtx (CPModeGroundTerm _ _ rest) cc0 = case cpModeRelCtx rest cc0 of Refl -> Refl
cpModeRelCtx (CPModeGroundRet _ _ rest) cc0 = case cpModeRelCtx rest cc0 of Refl -> Refl
cpModeRelCtx (CPModeOtherTerm _ rest) cc0 = case cpModeRelCtx rest cc0 of Refl -> Refl
cpModeRelCtx (CPModeCoer rest) cc0 = case cpModeRelCtx rest cc0 of Refl -> Refl

-- | Helper: @actUThin@ distributes over a list of erased terms.
actUsThin :: Thin -> Nat -> List U -> List U -> List U
actUsThin _ _ _ [] = []
actUsThin th c us (a : as) = actUThin th c us a : actUsThin th c us as

-- | Helper: thinning commutes with 'ULam'.
shiftUThinLam :: foreach (th :: Thin) (b :: U) -> shiftUThin th (ULam b) :~: ULam (shiftUThin (liftThin th) b)
shiftUThinLam [] _ = Refl
shiftUThinLam (c : cs) b = shiftUThinLam cs (shiftU (Succ c) b)

-- | Helper: @actUThin@ distributes over 'ULam'.
actUThinLam :: foreach (th :: Thin) (c :: Nat) (us :: List U) (b :: U) -> actUThin th c us (ULam b) :~: ULam (actUThin th (Succ c) us b)
actUThinLam th c [] b = case liftThinNSucc c th of Refl -> shiftUThinLam (liftThinN c th) b
actUThinLam th c (_ : rest) b = case actUThinLam th (Succ c) rest b of Refl -> Refl

-- | Helper: thinning commutes with 'UApp'.
shiftUThinApp :: foreach (th :: Thin) (f :: U) (a :: U) -> shiftUThin th (UApp f a) :~: UApp (shiftUThin th f) (shiftUThin th a)
shiftUThinApp [] _ _ = Refl
shiftUThinApp (c : cs) f a = shiftUThinApp cs (shiftU c f) (shiftU c a)

-- | Helper: @actUThin@ distributes over 'UApp'.
actUThinApp :: foreach (th :: Thin) (c :: Nat) (us :: List U) (f :: U) (a :: U) -> actUThin th c us (UApp f a) :~: UApp (actUThin th c us f) (actUThin th c us a)
actUThinApp th c [] f a = shiftUThinApp (liftThinN c th) f a
actUThinApp th c (_ : rest) f a = case actUThinApp th (Succ c) rest f a of Refl -> Refl

-- | Helper: thinning distributes over 'UCon'.
shiftUThinCon :: foreach (th :: Thin) (d :: Nat) (i :: Nat) (as :: List U) -> shiftUThin th (UCon d i as) :~: UCon d i (shiftUsThinLocal th as)
shiftUThinCon [] _ _ _ = Refl
shiftUThinCon (c : cs) d i as = shiftUThinCon cs d i (shiftUs c as)

-- | List thinning on erased terms.
shiftUsThinLocal :: Thin -> List U -> List U
shiftUsThinLocal [] as = as
shiftUsThinLocal (c : cs) as = shiftUsThinLocal cs (shiftUs c as)

-- | Elementwise thinning on a list of erased terms.
mapShiftUThin :: Thin -> List U -> List U
mapShiftUThin _ [] = []
mapShiftUThin th (x : xs) = shiftUThin th x : mapShiftUThin th xs

-- | Helper: @shiftUs@ commutes with 'mapShiftUThin'.
mapShiftUThinCons :: foreach (c :: Nat) (cs :: Thin) (xs :: List U) -> mapShiftUThin cs (shiftUs c xs) :~: mapShiftUThin (c : cs) xs
mapShiftUThinCons _ _ [] = Refl
mapShiftUThinCons c cs (_ : xs) = case mapShiftUThinCons c cs xs of Refl -> Refl

-- | Helper: 'shiftUsThinLocal' acts elementwise.
shiftUsThinMap :: foreach (th :: Thin) (as :: List U) -> shiftUsThinLocal th as :~: mapShiftUThin th as
shiftUsThinMap [] [] = Refl
shiftUsThinMap [] (_ : as) = case shiftUsThinMap [] as of Refl -> Refl
shiftUsThinMap (c : cs) as = case shiftUsThinMap cs (shiftUs c as) of
    Refl -> mapShiftUThinCons c cs as

-- | Helper: 'mapShiftUThin' at @liftThinN c th@ agrees with @actUsThin th c []@.
mapShiftUThinAct :: foreach (th :: Thin) (c :: Nat) (as :: List U) -> mapShiftUThin (liftThinN c th) as :~: actUsThin th c [] as
mapShiftUThinAct _ _ [] = Refl
mapShiftUThinAct th c (_ : as) = case mapShiftUThinAct th c as of Refl -> Refl

-- | Helper: @substUs@ distributes over @actUsThin@.
substUsActUs ::
    foreach (th :: Thin) (c :: Nat) (u0 :: U) (rest :: List U) (as :: List U) ->
    substUs c (shiftUN Zero c u0) (actUsThin th (Succ c) rest as) :~: actUsThin th c (u0 : rest) as
substUsActUs _ _ _ _ [] = Refl
substUsActUs th c u0 rest (_ : as) = case substUsActUs th c u0 rest as of Refl -> Refl

-- | Helper: @actUThin@ distributes over 'UCon'.
actUThinCon :: foreach (th :: Thin) (c :: Nat) (us :: List U) (d :: Nat) (i :: Nat) (as :: List U) -> actUThin th c us (UCon d i as) :~: UCon d i (actUsThin th c us as)
actUThinCon th c [] d i as =
    case shiftUThinCon (liftThinN c th) d i as of
        Refl -> case shiftUsThinMap (liftThinN c th) as of
            Refl -> case mapShiftUThinAct th c as of Refl -> Refl
actUThinCon th c (u0 : rest) d i as =
    case actUThinCon th (Succ c) rest d i as of
        Refl -> case substUsActUs th c u0 rest as of Refl -> Refl

-- | Helper: thinning distributes over 'UCase'.
shiftUThinCase :: foreach (th :: Thin) (s :: U) (alts :: List U) -> shiftUThin th (UCase s alts) :~: UCase (shiftUThin th s) (shiftUsThinLocal th alts)
shiftUThinCase [] _ _ = Refl
shiftUThinCase (c : cs) s alts = shiftUThinCase cs (shiftU c s) (shiftUs c alts)

-- | Helper: @actUThin@ distributes over 'UCase'.
actUThinCase :: foreach (th :: Thin) (c :: Nat) (us :: List U) (s :: U) (alts :: List U) -> actUThin th c us (UCase s alts) :~: UCase (actUThin th c us s) (actUsThin th c us alts)
actUThinCase th c [] s alts =
    case shiftUThinCase (liftThinN c th) s alts of
        Refl -> case shiftUsThinMap (liftThinN c th) alts of
            Refl -> case mapShiftUThinAct th c alts of Refl -> Refl
actUThinCase th c (u0 : rest) s alts =
    case actUThinCase th (Succ c) rest s alts of
        Refl -> case substUsActUs th c u0 rest alts of Refl -> Refl

-- | Helper: thinning distributes over 'UCaseR'.
shiftUThinCaseR :: foreach (th :: Thin) (s :: U) (alts :: List U) -> shiftUThin th (UCaseR s alts) :~: UCaseR (shiftUThin th s) (shiftUsThinLocal th alts)
shiftUThinCaseR [] _ _ = Refl
shiftUThinCaseR (c : cs) s alts = shiftUThinCaseR cs (shiftU c s) (shiftUs c alts)

-- | Helper: @actUThin@ distributes over 'UCaseR'.
actUThinCaseR :: foreach (th :: Thin) (c :: Nat) (us :: List U) (s :: U) (alts :: List U) -> actUThin th c us (UCaseR s alts) :~: UCaseR (actUThin th c us s) (actUsThin th c us alts)
actUThinCaseR th c [] s alts =
    case shiftUThinCaseR (liftThinN c th) s alts of
        Refl -> case shiftUsThinMap (liftThinN c th) alts of
            Refl -> case mapShiftUThinAct th c alts of Refl -> Refl
actUThinCaseR th c (u0 : rest) s alts =
    case actUThinCaseR th (Succ c) rest s alts of
        Refl -> case substUsActUs th c u0 rest alts of Refl -> Refl

-- | Helper: thinning commutes with 'UFix'.
shiftUThinFix :: foreach (th :: Thin) (b :: U) -> shiftUThin th (UFix b) :~: UFix (shiftUThin (liftThin th) b)
shiftUThinFix [] _ = Refl
shiftUThinFix (c : cs) b = shiftUThinFix cs (shiftU (Succ c) b)

-- | Helper: @actUThin@ distributes over 'UFix'.
actUThinFix :: foreach (th :: Thin) (c :: Nat) (us :: List U) (b :: U) -> actUThin th c us (UFix b) :~: UFix (actUThin th (Succ c) us b)
actUThinFix th c [] b = case liftThinNSucc c th of Refl -> shiftUThinFix (liftThinN c th) b
actUThinFix th c (_ : rest) b = case actUThinFix th (Succ c) rest b of Refl -> Refl

-- | Thinning leaves a closed erased term unchanged.
shiftUThinClosed :: foreach (th :: Thin) (u :: U) -> ClosedU u -> shiftUThin th u :~: u
shiftUThinClosed [] _ _ = Refl
shiftUThinClosed (c : cs) u cu = case shiftUClosed c u cu of Refl -> shiftUThinClosed cs u cu

-- | Closing substitution leaves a closed erased term unchanged.
actUThinClosed :: foreach (th :: Thin) (c :: Nat) (us :: List U) (u :: U) -> ClosedU u -> actUThin th c us u :~: u
actUThinClosed th c [] u cu = shiftUThinClosed (liftThinN c th) u cu
actUThinClosed th c (u0 : rest) u cu =
    case actUThinClosed th (Succ c) rest u cu of
        Refl -> substUClosed c (shiftUN Zero c u0) u cu

-- | Helper: shifting at @i <= c@ commutes with @actUThin th c us@.
actUThinShiftComm ::
    foreach (i :: Nat) (c :: Nat) (th :: Thin) (us :: List U) (u :: U) ->
    LE i c ->
    actUThin th (Succ c) us (shiftU i u) :~: shiftU i (actUThin th c us u)
actUThinShiftComm i c th [] u le = go i c th u le
  where
    go :: foreach (i0 :: Nat) (c0 :: Nat) (th0 :: Thin) (u0 :: U) -> LE i0 c0 -> shiftUThin (liftThinN (Succ c0) th0) (shiftU i0 u0) :~: shiftU i0 (shiftUThin (liftThinN c0 th0) u0)
    go _ _ [] _ _ = Refl
    go i0 c0 (x : xs) u0 le0 =
        case liftThinNConsLocal (Succ c0) x xs of
            Refl -> case liftThinNConsLocal c0 x xs of
                Refl -> case shiftShiftU @i0 @(addNat c0 x) (leTrans le0 (leAddNatRLocal c0 x)) u0 of
                    Refl -> go i0 c0 xs (shiftU (addNat c0 x) u0) le0
    liftThinNConsLocal :: foreach (n :: Nat) (a :: Nat) (as :: Thin) -> liftThinN n (a : as) :~: addNat n a : liftThinN n as
    liftThinNConsLocal Zero _ _ = Refl
    liftThinNConsLocal (Succ n) a as = case liftThinNConsLocal n a as of Refl -> Refl
    leAddNatRLocal :: foreach (n :: Nat) (m :: Nat) -> LE n (addNat n m)
    leAddNatRLocal Zero _ = LEZero
    leAddNatRLocal (Succ n) m = LESucc (leAddNatRLocal n m)
actUThinShiftComm i c th (u0 : rest) u le =
    case actUThinShiftComm i (Succ c) th rest u (leSuccR le) of
        Refl -> case shiftUShiftUN i c u0 le of
            Refl -> shiftSubstU i c le (shiftUN Zero c u0) (actUThin th (Succ c) rest u)
  where
    shiftUShiftUN :: foreach (i0 :: Nat) (c0 :: Nat) (v0 :: U) -> LE i0 c0 -> shiftU i0 (shiftUN Zero c0 v0) :~: shiftUN Zero (Succ c0) v0
    shiftUShiftUN Zero _ _ LEZero = Refl
    shiftUShiftUN (Succ i0) (Succ c0) v0 (LESucc le0) =
        case shiftShiftU @Zero @i0 LEZero (shiftUN Zero c0 v0) of
            Refl -> case shiftUShiftUN i0 c0 v0 le0 of Refl -> Refl

-- | Cancelling a single top shift under a non-empty 'actUThin'.
actUThinConsShift :: foreach (th :: Thin) (u0 :: U) (us :: List U) (u :: U) -> actUThin th Zero (u0 : us) (shiftU Zero u) :~: actUThin th Zero us u
actUThinConsShift th u0 us u =
    case actUThinShiftComm Zero Zero th us u LEZero of
        Refl -> substShiftU Zero u0 (actUThin th Zero us u)

-- | @actUThin@ commutes with substitution at zero.
actUThinSubstZero ::
    foreach (th :: Thin) (c :: Nat) (us :: List U) (s :: U) (b :: U) ->
    actUThin th c us (substU Zero s b) :~: substU Zero (actUThin th c us s) (actUThin th (Succ c) us b)
actUThinSubstZero th c [] s b =
    case liftThinNSucc c th of
        Refl -> go (liftThinN c th) s b
  where
    go :: foreach (th0 :: Thin) (s0 :: U) (b0 :: U) -> shiftUThin th0 (substU Zero s0 b0) :~: substU Zero (shiftUThin th0 s0) (shiftUThin (liftThin th0) b0)
    go [] _ _ = Refl
    go (c0 : cs) s0 b0 = case shiftInstU Zero c0 LEZero s0 b0 of
        Refl -> go cs (shiftU c0 s0) (shiftU (Succ c0) b0)
actUThinSubstZero th c (u0 : rest) s b =
    case actUThinSubstZero th (Succ c) rest s b of
        Refl -> substSubstU Zero c LEZero (shiftUN Zero c u0) (actUThin th (Succ c) rest s) (actUThin th (Succ (Succ c)) rest b)

-- | Inversion of 'tConSpineAcc' to recover 'applyTyArgs'.
tConSpineAccEq :: foreach (u :: Ty) (acc :: List Ty) -> tConSpineAcc u acc :~: IsConSpine d ts -> applyTyArgs u acc :~: tConApp d ts
tConSpineAccEq (TCon _) _ Refl = Refl
tConSpineAccEq (TApp f a) acc eq = tConSpineAccEq f (a : acc) eq
tConSpineAccEq (THidden _) _ eq = case eq of {}
tConSpineAccEq (TFam _ _) _ eq = case eq of {}
tConSpineAccEq (TPrim _) _ eq = case eq of {}
tConSpineAccEq (TSolo _) _ eq = case eq of {}
tConSpineAccEq TMatchability _ eq = case eq of {}
tConSpineAccEq TMultiplicity _ eq = case eq of {}
tConSpineAccEq TMultOne _ eq = case eq of {}
tConSpineAccEq TMultMany _ eq = case eq of {}
tConSpineAccEq (TMultMul _ _) _ eq = case eq of {}
tConSpineAccEq (TVar _) _ eq = case eq of {}
tConSpineAccEq (TArr _ _ _ _ _ _ _) _ eq = case eq of {}
tConSpineAccEq (TAll _ _ _ _) _ eq = case eq of {}
tConSpineAccEq (TExists _ _ _) _ eq = case eq of {}
tConSpineAccEq (TPi _ _ _ _ _) _ eq = case eq of {}
tConSpineAccEq (TCoArr _ _ _ _ _) _ eq = case eq of {}
tConSpineAccEq (TCoArrR _ _ _) _ eq = case eq of {}
tConSpineAccEq (TCast _ _) _ eq = case eq of {}
tConSpineAccEq (TCApp _ _) _ eq = case eq of {}
tConSpineAccEq (TPro _ _ _ _) _ eq = case eq of {}
tConSpineAccEq (TTm _) _ eq = case eq of {}
tConSpineAccEq TSize _ eq = case eq of {}
tConSpineAccEq TExtSize _ eq = case eq of {}
tConSpineAccEq TSize0 _ eq = case eq of {}
tConSpineAccEq (TSizeUp _) _ eq = case eq of {}
tConSpineAccEq (TSizeMax _ _) _ eq = case eq of {}
tConSpineAccEq (TSizeFin _) _ eq = case eq of {}
tConSpineAccEq TSizeInfty _ eq = case eq of {}
tConSpineAccEq (TSizeLt _ _ _) _ eq = case eq of {}
tConSpineAccEq (TSizeLe _ _ _) _ eq = case eq of {}
tConSpineAccEq (TSizeSub _ _) _ eq = case eq of {}
tConSpineAccEq (TDelayed _ _ _ _) _ eq = case eq of {}
tConSpineAccEq (TSizeArr _ _) _ eq = case eq of {}
tConSpineAccEq TSort _ eq = case eq of {}
tConSpineAccEq (TTypeHead _ _) _ eq = case eq of {}
tConSpineAccEq TLevity _ eq = case eq of {}
tConSpineAccEq (TLevVal _) _ eq = case eq of {}
tConSpineAccEq TRuntimeRep _ eq = case eq of {}
tConSpineAccEq (TRepBoxed _) _ eq = case eq of {}
tConSpineAccEq (TRepScalar _) _ eq = case eq of {}
tConSpineAccEq (TRepTuple _) _ eq = case eq of {}
tConSpineAccEq (TRepSum _) _ eq = case eq of {}
tConSpineAccEq (TStatePrim _) _ eq = case eq of {}
tConSpineAccEq (TUnboxedTuple _ _) _ eq = case eq of {}
tConSpineAccEq (TUnboxedSum _ _) _ eq = case eq of {}

-- | Inversion of 'tConSpine' to recover @u :~: tConApp d ts@.
tConSpineEq :: foreach (u :: Ty) -> tConSpine u :~: IsConSpine d ts -> u :~: tConApp d ts
tConSpineEq u eq = tConSpineAccEq u [] eq

-- | Helper: @actEThin@ distributes over 'applyArgs'.
actEThinApplyArgs ::
    foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (f :: Expr) (es :: List Expr) ->
    actEThin th c sl (applyArgs f es) :~: applyArgs (actEThin th c sl f) (actEsThin th c sl es)
actEThinApplyArgs _ _ _ _ [] = Refl
actEThinApplyArgs th c sl f (e : es) =
    case actEThinApplyArgs th c sl (EApp f e) es of
        Refl -> case actEThinAppLocal th c sl f e of Refl -> Refl
  where
    actEThinAppLocal :: foreach (th0 :: Thin) (c0 :: Nat) (sl0 :: List CloseItem) (f0 :: Expr) (e0 :: Expr) -> actEThin th0 c0 sl0 (EApp f0 e0) :~: EApp (actEThin th0 c0 sl0 f0) (actEThin th0 c0 sl0 e0)
    actEThinAppLocal th0 c0 [] f0 e0 = go (liftThinN c0 th0) f0 e0
      where
        go :: foreach (th1 :: Thin) (f1 :: Expr) (e1 :: Expr) -> shiftEThin th1 (EApp f1 e1) :~: EApp (shiftEThin th1 f1) (shiftEThin th1 e1)
        go [] _ _ = Refl
        go (k : ks) f1 e1 = go ks (shiftE k f1) (shiftE k e1)
    actEThinAppLocal th0 c0 (_ : rest) f0 e0 = case actEThinAppLocal th0 (Succ c0) rest f0 e0 of Refl -> Refl

-- | Erasing 'applyArgs' gives 'applyU'.
eraseApplyArgs :: foreach (f :: Expr) (es :: List Expr) -> eraseE (applyArgs f es) :~: applyU (eraseE f) (eraseEs es)
eraseApplyArgs _ [] = Refl
eraseApplyArgs f (e : es) = eraseApplyArgs (EApp f e) es

-- | Cancelling @shiftIhTy n t@ under @actTyThin th (Succ Zero) (appendClose pre sl)@.
actTyThinShiftIhTy ::
    foreach (th :: Thin) (n :: Nat) (pre :: List CloseItem) (sl :: List CloseItem) (t :: Ty) ->
    SameLenClose n pre ->
    actTyThin th (Succ Zero) (appendClose pre sl) (shiftIhTy n t) :~: actTyThin th (Succ Zero) sl t
actTyThinShiftIhTy _ Zero [] _ _ SLCZero = Refl
actTyThinShiftIhTy th (Succ n) (ci : pre) sl t (SLCSucc rest) =
    case actTyThinShiftCommLocal (Succ Zero) (Succ Zero) th (appendClose pre sl) (shiftIhTy n t) (leRefl (Succ Zero)) of
        Refl -> case substShiftTy (Succ Zero) (shiftRepl Zero (closeItemRepl ci)) (actTyThin th (Succ Zero) (appendClose pre sl) (shiftIhTy n t)) of
            Refl -> actTyThinShiftIhTy th n pre sl t rest

-- | Helper: any type of shape 'ShLeaf' has @isSizeTy t :~: False@.
shLeafIsSizeFalse :: foreach (t :: Ty) -> tyShape t :~: ShLeaf -> isSizeTy t :~: False
shLeafIsSizeFalse (TVar _) _ = Refl
shLeafIsSizeFalse (TCon _) _ = Refl
shLeafIsSizeFalse (TApp _ _) _ = Refl
shLeafIsSizeFalse (TPro _ _ _ _) _ = Refl
shLeafIsSizeFalse (TTm _) _ = Refl
shLeafIsSizeFalse TMultOne _ = Refl
shLeafIsSizeFalse TMultMany _ = Refl
shLeafIsSizeFalse (TMultMul _ _) _ = Refl
shLeafIsSizeFalse TMatchability _ = Refl
shLeafIsSizeFalse TMultiplicity _ = Refl
shLeafIsSizeFalse (TArr _ _ _ _ _ _ _) _ = Refl
shLeafIsSizeFalse (TPi _ _ _ _ _) _ = Refl
shLeafIsSizeFalse (TCoArr _ _ _ _ _) _ = Refl
shLeafIsSizeFalse (TSolo _) _ = Refl
shLeafIsSizeFalse (TPrim _) _ = Refl
shLeafIsSizeFalse (TAll _ _ _ _) _ = Refl
shLeafIsSizeFalse (TExists _ _ _) _ = Refl
shLeafIsSizeFalse (TCoArrR _ _ _) _ = Refl
shLeafIsSizeFalse (TCApp _ _) _ = Refl
shLeafIsSizeFalse (TCast _ _) _ = Refl
shLeafIsSizeFalse (THidden _) _ = Refl
shLeafIsSizeFalse (TFam _ _) _ = Refl
shLeafIsSizeFalse TSize eq = case eq of {}
shLeafIsSizeFalse TExtSize eq = case eq of {}
shLeafIsSizeFalse TSize0 _ = Refl
shLeafIsSizeFalse (TSizeUp _) _ = Refl
shLeafIsSizeFalse (TSizeMax _ _) _ = Refl
shLeafIsSizeFalse (TSizeFin _) _ = Refl
shLeafIsSizeFalse TSizeInfty _ = Refl
shLeafIsSizeFalse (TSizeLt _ _ _) _ = Refl
shLeafIsSizeFalse (TSizeLe _ _ _) _ = Refl
shLeafIsSizeFalse (TSizeSub _ _) _ = Refl
shLeafIsSizeFalse (TDelayed _ _ _ _) _ = Refl
shLeafIsSizeFalse (TSizeArr _ _) _ = Refl
shLeafIsSizeFalse TSort _ = Refl
shLeafIsSizeFalse (TTypeHead _ _) _ = Refl
shLeafIsSizeFalse TLevity eq = case eq of {}
shLeafIsSizeFalse (TLevVal _) _ = Refl
shLeafIsSizeFalse TRuntimeRep eq = case eq of {}
shLeafIsSizeFalse (TRepBoxed _) _ = Refl
shLeafIsSizeFalse (TRepScalar _) _ = Refl
shLeafIsSizeFalse (TRepTuple _) _ = Refl
shLeafIsSizeFalse (TRepSum _) _ = Refl
shLeafIsSizeFalse (TStatePrim _) _ = Refl
shLeafIsSizeFalse (TUnboxedTuple _ _) _ = Refl
shLeafIsSizeFalse (TUnboxedSum _ _) _ = Refl

-- | Helper: @shiftEN n@ preserves @isSizeTy (reflect e) :~: False@.
isSizeTyReflectShiftEN ::
    foreach (n :: Nat) (e :: Expr) ->
    isSizeTy (reflect e) :~: False ->
    isSizeTy (reflect (shiftEN n e)) :~: False
isSizeTyReflectShiftEN Zero _ ns = ns
isSizeTyReflectShiftEN (Succ n) e ns =
    case shiftReflect Zero (shiftEN n e) of
        Refl -> case isSizeTyShift Zero (reflect (shiftEN n e)) of
            Refl -> isSizeTyReflectShiftEN n e ns

-- | Helper: @shiftReplN n (coerRepl co) :~: coerRepl (shiftCoN n co)@.
shiftReplNCoerLocal :: foreach (n :: Nat) (co :: Co) -> shiftReplN n (coerRepl co) :~: coerRepl (shiftCoN n co)
shiftReplNCoerLocal Zero _ = Refl
shiftReplNCoerLocal (Succ n) co = case shiftReplNCoerLocal n co of Refl -> Refl

-- | Project the type component of a 'Repl'.
replTyLocal :: Repl -> Ty
replTyLocal (Repl t0 _ _) = t0

-- | Helper: @actTyThin@ under a valid 'CloseSub' preserves @isSizeTy t :~: False@.
isSizeTyActThin ::
    foreach (sig :: Sig) (g :: List Entry) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (c :: Nat) (sl :: List CloseItem) (t :: Ty) ->
    CloseSub m sig g w0 w th sl ->
    isSizeTy t :~: False ->
    isSizeTy (actTyThin th c sl t) :~: False
isSizeTyActThin _ _ _ _ th c [] t (CSId _) ns = case isSizeTyShiftThin (liftThinN c th) t of Refl -> ns
isSizeTyActThin sig (_ : g') w0 w th c (MkCloseItem _ _ : rest) t (CSCons _ sub hit) ns =
    let nsInner = isSizeTyActThin sig g' w0 w th (Succ c) rest t sub ns
     in case hit of
            CHTerm (Is e) nsE de ->
                case shiftReplNCoh c (RANom (CoRefl unitBody)) e of
                    Refl ->
                        let nsLeaf = isSizeTyReflectShiftEN c e (shLeafIsSizeFalse (reflect e) (tyShapeReflectTyped e de nsE))
                         in isSizeTySubstLocal c (Repl (reflect (shiftEN c e)) (shiftEvidenceN c (RANom (CoRefl unitBody))) (shiftEN c e)) (actTyThin th (Succ c) rest t) nsLeaf nsInner
            CHRet (Is e) nsE de ->
                case shiftReplNCoh c (RANom (CoRefl unitBody)) e of
                    Refl ->
                        let nsLeaf = isSizeTyReflectShiftEN c e (shLeafIsSizeFalse (reflect e) (tyShapeReflectTyped e de nsE))
                         in isSizeTySubstLocal c (Repl (reflect (shiftEN c e)) (shiftEvidenceN c (RANom (CoRefl unitBody))) (shiftEN c e)) (actTyThin th (Succ c) rest t) nsLeaf nsInner
            CHCoer (Is co) _ ->
                case shiftReplNCoerLocal c co of
                    Refl ->
                        isSizeTySubstLocal c (coerRepl (shiftCoN c co)) (actTyThin th (Succ c) rest t) Refl nsInner
  where
    isSizeTySubstLocal ::
        foreach (c0 :: Nat) (s0 :: Repl) (a0 :: Ty) ->
        isSizeTy (replTyLocal s0) :~: False ->
        isSizeTy a0 :~: False ->
        isSizeTy (substTy c0 s0 a0) :~: False
    isSizeTySubstLocal _ _ (TTm _) _ _ = Refl
    isSizeTySubstLocal _ _ (TPro _ _ _ _) _ _ = Refl
    isSizeTySubstLocal c0 s0 (TVar x) nsRepl _ = case thick c0 x of
        Just _ -> Refl
        Nothing -> case s0 of
            Repl _ _ _ -> nsRepl
    isSizeTySubstLocal _ _ TMultOne _ _ = Refl
    isSizeTySubstLocal _ _ TMultMany _ _ = Refl
    isSizeTySubstLocal _ _ (TMultMul _ _) _ _ = Refl
    isSizeTySubstLocal _ _ TMatchability _ _ = Refl
    isSizeTySubstLocal _ _ TMultiplicity _ _ = Refl
    isSizeTySubstLocal _ _ (TCon _) _ _ = Refl
    isSizeTySubstLocal _ _ (TApp _ _) _ _ = Refl
    isSizeTySubstLocal _ _ (TArr _ _ _ _ _ _ _) _ _ = Refl
    isSizeTySubstLocal _ _ (TPi _ _ _ _ _) _ _ = Refl
    isSizeTySubstLocal _ _ (TCoArr _ _ _ _ _) _ _ = Refl
    isSizeTySubstLocal _ _ (TSolo _) _ _ = Refl
    isSizeTySubstLocal _ _ (TPrim _) _ _ = Refl
    isSizeTySubstLocal _ _ (TAll _ _ _ _) _ _ = Refl
    isSizeTySubstLocal _ _ (TExists _ _ _) _ _ = Refl
    isSizeTySubstLocal _ _ (TCoArrR _ _ _) _ _ = Refl
    isSizeTySubstLocal _ _ (TCApp _ _) _ _ = Refl
    isSizeTySubstLocal _ _ (TCast _ _) _ _ = Refl
    isSizeTySubstLocal _ _ (THidden _) _ _ = Refl
    isSizeTySubstLocal _ _ (TFam _ _) _ _ = Refl
    isSizeTySubstLocal _ _ TSize _ ns0 = case ns0 of {}
    isSizeTySubstLocal _ _ TExtSize _ ns0 = case ns0 of {}
    isSizeTySubstLocal _ _ TSize0 _ _ = Refl
    isSizeTySubstLocal _ _ (TSizeUp _) _ _ = Refl
    isSizeTySubstLocal _ _ (TSizeMax _ _) _ _ = Refl
    isSizeTySubstLocal _ _ (TSizeFin _) _ _ = Refl
    isSizeTySubstLocal _ _ TSizeInfty _ _ = Refl
    isSizeTySubstLocal _ _ (TSizeLt _ _ _) _ _ = Refl
    isSizeTySubstLocal _ _ (TSizeLe _ _ _) _ _ = Refl
    isSizeTySubstLocal _ _ (TSizeSub _ _) _ _ = Refl
    isSizeTySubstLocal _ _ (TDelayed _ _ _ _) _ _ = Refl
    isSizeTySubstLocal _ _ (TSizeArr _ _) _ _ = Refl
    isSizeTySubstLocal _ _ TSort _ _ = Refl
    isSizeTySubstLocal _ _ (TTypeHead _ _) _ _ = Refl
    isSizeTySubstLocal _ _ TLevity _ ns0 = case ns0 of {}
    isSizeTySubstLocal _ _ (TLevVal _) _ _ = Refl
    isSizeTySubstLocal _ _ TRuntimeRep _ ns0 = case ns0 of {}
    isSizeTySubstLocal _ _ (TRepBoxed _) _ _ = Refl
    isSizeTySubstLocal _ _ (TRepScalar _) _ _ = Refl
    isSizeTySubstLocal _ _ (TRepTuple _) _ _ = Refl
    isSizeTySubstLocal _ _ (TRepSum _) _ _ = Refl
    isSizeTySubstLocal _ _ (TStatePrim _) _ _ = Refl
    isSizeTySubstLocal _ _ (TUnboxedTuple _ _) _ _ = Refl
    isSizeTySubstLocal _ _ (TUnboxedSum _ _) _ _ = Refl

-- | Helper: @arrsTy cbs rB@ is never a size sort when @rB@ is not.
arrsTyIsSizeFalse :: foreach (cbs :: List LamB) (rB :: Ty) -> isSizeTy rB :~: False -> isSizeTy (arrsTy cbs rB) :~: False
arrsTyIsSizeFalse [] _ ns = ns
arrsTyIsSizeFalse (MkLamB _ _ _ : _) _ _ = Refl

-- | Helper: @shiftTyN n r@ preserves @isSizeTy r :~: False@.
shiftTyNIsSizeFalse :: foreach (n :: Nat) (r :: Ty) -> isSizeTy r :~: False -> isSizeTy (shiftTyN n r) :~: False
shiftTyNIsSizeFalse Zero _ ns = ns
shiftTyNIsSizeFalse (Succ n) r ns = case isSizeTyShift Zero (shiftTyN n r) of
    Refl -> shiftTyNIsSizeFalse n r ns

-- | One-argument constructor congruence under 'ParNomStar'.
parNomStarCon1 :: foreach (d :: Nat) (i :: Nat) -> ParNomStar sig a b -> ParNomStar sig (UCon d i [a]) (UCon d i [b])
parNomStarCon1 _ _ StarRefl = StarRefl
parNomStarCon1 d i (StarStep p rest) = StarStep (PNCon (PNCons p PNNil)) (parNomStarCon1 d i rest)

-- | Case match reduction for nullary constructors (@Bool@ / @Nat@ Zero).
parNomStarCaseNullary ::
    foreach (d :: Nat) (i :: Nat) (alts :: List U) ->
    ParNomStar sig s (UCon d i []) ->
    ParNomStar sig (UCase s alts) (nthU alts i)
parNomStarCaseNullary _ _ alts rs =
    starTrans (parNomStarCaseScrut alts rs) (StarStep (PNMatch PNNil (parNomRefls alts)) StarRefl)

-- | Case match reduction for a single-argument constructor (@Nat@ Succ / @Refl@).
parNomStarCaseUnary ::
    foreach (d :: Nat) (i :: Nat) (a :: U) (alts :: List U) ->
    ParNomStar sig s (UCon d i [a]) ->
    ParNomStar sig (UCase s alts) (UApp (nthU alts i) a)
parNomStarCaseUnary _ _ a alts rs =
    starTrans (parNomStarCaseScrut alts rs) (StarStep (PNMatch (PNCons (parNomRefl a) PNNil) (parNomRefls alts)) StarRefl)

-- | Retained-case match reduction for nullary constructors (@Bool@ / @Nat@ Zero).
parNomStarCaseRNullary ::
    foreach (d :: Nat) (i :: Nat) (alts :: List U) ->
    ParNomStar sig s (UCon d i []) ->
    ParNomStar sig (UCaseR s alts) (UApp (nthU alts i) UBulletU)
parNomStarCaseRNullary _ _ alts rs =
    starTrans (parNomStarCaseRScrut alts rs) (StarStep (PNMatchR PNNil (parNomRefls alts)) StarRefl)

-- | Retained-case match reduction for a single-argument constructor (@Nat@ Succ).
parNomStarCaseRUnary ::
    foreach (d :: Nat) (i :: Nat) (a :: U) (alts :: List U) ->
    ParNomStar sig s (UCon d i [a]) ->
    ParNomStar sig (UCaseR s alts) (UApp (UApp (nthU alts i) a) UBulletU)
parNomStarCaseRUnary _ _ a alts rs =
    starTrans (parNomStarCaseRScrut alts rs) (StarStep (PNMatchR (PNCons (parNomRefl a) PNNil) (parNomRefls alts)) StarRefl)

-- | Result of the two-world cast trick lifting an 'Ent' into a single 'EntryRel'.
type CastTrickRes :: Sig -> List Entry -> Ty -> Ty -> U -> U -> Type
data CastTrickRes sig w a1 a2 w1 w2 where
    MkCastTrickRes ::
        forall sig w a1 a2 w1 w2.
        foreach (wExt :: List Entry) (thExt :: Thin) (e1 :: Expr) (e2 :: Expr) ->
        WorldWk sig thExt w wExt ->
        eraseE e1 :~: w1 ->
        eraseE e2 :~: w2 ->
        EntryRel
            sig
            wExt
            (ETerm (shiftTyThin thExt a1))
            (ETerm (shiftTyThin thExt a2))
            (MkCloseItem (RANom (CoRefl unitBody)) e1)
            (MkCloseItem (RANom (CoRefl unitBody)) e2) ->
        CastTrickRes sig w a1 a2 w1 w2

-- | Helper: @shiftKindThin th KType :~: KType@.
shiftKindThinTypeLocal :: foreach (th :: Thin) -> shiftKindThin th KType :~: KType
shiftKindThinTypeLocal [] = Refl
shiftKindThinTypeLocal (_ : cs) = shiftKindThinTypeLocal cs

-- | Helper: weaken a @KType@ kinding across a coercion-only weakening.
coerWkKindType ::
    foreach (sig :: Sig) (w :: List Entry) (a :: Ty) (th :: Thin) ->
    CoerWk th w w' ->
    HasKind sig w a KType ->
    HasKind sig w' (shiftTyThin th a) KType
coerWkKindType sig w a th wk hk =
    case shiftKindThinTypeLocal th of
        Refl -> coerWkKind sig w a wk hk

-- | Shared two-world cast trick for 'FTyLam' and Peano telescope stripping.
castTrick2 ::
    foreach (sig :: Sig) (shA :: TyShape) (w :: List Entry) (a1 :: Ty) (a2 :: Ty) (w1 :: U) (w2 :: U) ->
    FunExtWorld sig w ->
    tyShape a1 :~: shA ->
    isSizeTy a1 :~: False ->
    isSizeTy a2 :~: False ->
    HasKind sig w a1 KType ->
    HasKind sig w a2 KType ->
    TyEq sig w a1 a2 ->
    Ent sig (SemRelAt sig shA) w a1 w1 w2 ->
    CastTrickRes sig w a1 a2 w1 w2
castTrick2 sig shA w a1 a2 w1 w2 fw eqSh ns1 ns2 hk1 hk2 eqA12 (MkEnt (MkEntWitness wa1 tha1 ea1 ta1 wwa1 hka1 dea1 _ eqa1 era1) (MkEntWitness wa2 tha2 ea2 ta2 wwa2 hka2 dea2 _ eqa2 era2) srA) =
    case worldWkPushout sig tha1 tha2 w wa1 wa2 fw wwa1 wwa2 of
        MkWorldPushout w3 th13 th23 ww13 ww23 shEq ->
            case shiftTyThinAppend tha1 th13 a1 of
                Refl -> case liftThinNZero (appendThin tha1 th13) of
                    Refl -> case liftThinNZero (appendThin tha2 th23) of
                        Refl -> case shEq Zero a1 of
                            Refl -> case shiftTyThinAppend tha2 th23 a1 of
                                Refl ->
                                    let fwa1 = worldWkTarget sig w fw wwa1
                                        fwa2 = worldWkTarget sig w fw wwa2
                                        fw3 = worldWkTarget sig wa1 fwa1 ww13
                                        cc = worldCoerCtx fw
                                        cca1 = worldCoerCtx fwa1
                                        cca2 = worldCoerCtx fwa2
                                        cc3 = worldCoerCtx fw3
                                        ww03 = worldWkComp wwa1 ww13
                                        wk13 = worldWkToCoerWk ww13
                                        wk23 = worldWkToCoerWk ww23
                                        wk03 = worldWkToCoerWk ww03
                                        th03 = appendThin tha1 th13
                                        t1_3 = shiftTyThin th13 ta1
                                        t2_3 = shiftTyThin th23 ta2
                                        a1_3 = shiftTyThin th03 a1
                                        a2_3 = shiftTyThin th03 a2
                                        e1_3 = shiftEThin th13 ea1
                                        e2_3 = shiftEThin th23 ea2
                                        hkt1_3 = coerWkKindType sig wa1 ta1 th13 wk13 hka1
                                        hkt2_3 = coerWkKindType sig wa2 ta2 th23 wk23 hka2
                                        hka1_3 = coerWkKindType sig w a1 th03 wk03 hk1
                                        hka2_3 = coerWkKindType sig w a2 th03 wk03 hk2
                                        de1_3 = coerWkTy sig wa1 ea1 wk13 dea1
                                        de2_3 = coerWkTy sig wa2 ea2 wk23 dea2
                                        eq1_3 = tyEqWk sig wa1 w3 th13 ta1 (shiftTyThin tha1 a1) cca1 wk13 eqa1
                                        eqA12_3 = tyEqWk sig w w3 th03 a1 a2 cc wk03 eqA12
                                        eqa2' = tyEqWk sig wa2 w3 th23 ta2 (shiftTyThin tha2 a1) cca2 wk23 eqa2
                                        eq2_3 = tyEqTrans sig w3 t2_3 a1_3 a2_3 cc3 eqa2' eqA12_3
                                        -- Step 1: extend w3 with c1 : t1_3 ~ a1_3
                                        we1 = NomEntry hkt1_3 hka1_3
                                        w4 = ECoer t1_3 a1_3 : w3
                                        ww34 = worldWkTop t1_3 a1_3 w3 we1 eq1_3
                                        wk34 = worldWkToCoerWk ww34
                                        -- Step 2: extend w4 with c2 : shift t2_3 ~ shift a2_3
                                        hkt2_4 = coerWkKindType sig w3 t2_3 [Zero] wk34 hkt2_3
                                        hka2_4 = coerWkKindType sig w3 a2_3 [Zero] wk34 hka2_3
                                        we2 = NomEntry hkt2_4 hka2_4
                                        eq2_4 = tyEqWk sig w3 w4 [Zero] t2_3 a2_3 cc3 wk34 eq2_3
                                        w5 = ECoer (shiftTy Zero t2_3) (shiftTy Zero a2_3) : w4
                                        ww45 = worldWkTop (shiftTy Zero t2_3) (shiftTy Zero a2_3) w4 we2 eq2_4
                                        ww35 = worldWkComp ww34 ww45
                                        ww05 = worldWkComp ww03 ww35
                                        wk35 = worldWkToCoerWk ww35
                                        wk05 = worldWkToCoerWk ww05
                                        th05 = appendThin th03 [Zero, Zero]
                                        e1Cast = ECast (shiftE Zero (shiftE Zero e1_3)) (CoVar (Succ Zero))
                                        e2Cast = ECast (shiftE Zero (shiftE Zero e2_3)) (CoVar Zero)
                                        de1_5 = coerWkTy sig w3 e1_3 wk35 de1_3
                                        de2_5 = coerWkTy sig w3 e2_3 wk35 de2_3
                                        hka1_5 = coerWkKindType sig w3 a1_3 [Zero, Zero] wk35 hka1_3
                                        hka2_5 = coerWkKindType sig w3 a2_3 [Zero, Zero] wk35 hka2_3
                                        dCast1 = TyCast de1_5 (CVar (EThere EHere)) (liftedResult hka1_5)
                                        dCast2 = TyCast de2_5 (CVar EHere) (liftedResult hka2_5)
                                        eqA12_5 = tyEqWk sig w w5 th05 a1 a2 cc wk05 eqA12
                                        srA5 = semRelWkAt sig shA w w5 th05 a1 w1 w2 fw ww05 srA
                                        cu1 = coerCtxClosedTy sig wa1 ea1 cca1 dea1
                                        cu2 = coerCtxClosedTy sig wa2 ea2 cca2 dea2
                                     in case shiftTyThinAppend th03 [Zero, Zero] a1 of
                                            Refl -> case shiftTyThinAppend th03 [Zero, Zero] a2 of
                                                Refl -> case isSizeTyShiftThin th05 a1 of
                                                    Refl -> case isSizeTyShiftThin th05 a2 of
                                                        Refl -> case eraseShiftEThinClosed th13 ea1 cu1 of
                                                            Refl -> case eraseShiftEThinClosed th23 ea2 cu2 of
                                                                Refl -> case eraseShiftEThinClosed [Zero, Zero] e1_3 (coerCtxClosedTy sig w3 e1_3 cc3 de1_3) of
                                                                    Refl -> case eraseShiftEThinClosed [Zero, Zero] e2_3 (coerCtxClosedTy sig w3 e2_3 cc3 de2_3) of
                                                                        Refl -> case era1 of
                                                                            Refl -> case era2 of
                                                                                Refl -> case tyShapeShiftThin th05 a1 of
                                                                                    Refl -> case eqSh of
                                                                                        Refl ->
                                                                                            MkCastTrickRes
                                                                                                w5
                                                                                                th05
                                                                                                e1Cast
                                                                                                e2Cast
                                                                                                ww05
                                                                                                Refl
                                                                                                Refl
                                                                                                (ERelTerm (shiftTyThin th05 a1) (shiftTyThin th05 a2) e1Cast e2Cast ns1 ns2 hka1_5 hka2_5 dCast1 dCast2 eqA12_5 (MkSemRel shA Refl srA5))

--------------------------------------------------------------------------------
-- Part 4a: Result bundle and small helpers for T-sem
--------------------------------------------------------------------------------

{- | Result of the Fundamental Lemma 'fundTerm' on a fragment-F typing
derivation: closed kinding of both endpoints, semantic type equality between
them, and semantic relatedness of the closed erased terms.
-}
type FundTermRes :: Sig -> List Entry -> Ty -> Ty -> U -> U -> Type
data FundTermRes sig w a1 a2 u1 u2 where
    MkFundTermRes ::
        HasKind sig w a1 KType ->
        HasKind sig w a2 KType ->
        TyEq sig w a1 a2 ->
        SemRel sig w a1 u1 u2 ->
        FundTermRes sig w a1 a2 u1 u2

-- | Any type inhabiting 'SemRel' is not a size sort.
semRelNotSize :: foreach (t :: Ty) -> SemRel sig w t u1 u2 -> isSizeTy t :~: False
semRelNotSize TSize (MkSemRel _ Refl sr) = case sr of {}
semRelNotSize TExtSize (MkSemRel _ Refl sr) = case sr of {}
semRelNotSize (TCon _) _ = Refl
semRelNotSize (TApp _ _) _ = Refl
semRelNotSize (TArr _ _ _ _ _ _ _) _ = Refl
semRelNotSize (TPi _ _ _ _ _) _ = Refl
semRelNotSize (TCoArr _ _ _ _ _) _ = Refl
semRelNotSize (TCoArrR _ _ _) _ = Refl
semRelNotSize (TVar _) _ = Refl
semRelNotSize (TAll _ _ _ _) _ = Refl
semRelNotSize (TExists _ _ _) _ = Refl
semRelNotSize (TPro _ _ _ _) _ = Refl
semRelNotSize (TTm _) _ = Refl
semRelNotSize (THidden _) _ = Refl
semRelNotSize (TFam _ _) _ = Refl
semRelNotSize (TPrim _) _ = Refl
semRelNotSize (TSolo _) _ = Refl
semRelNotSize TMatchability _ = Refl
semRelNotSize TMultiplicity _ = Refl
semRelNotSize TMultOne _ = Refl
semRelNotSize TMultMany _ = Refl
semRelNotSize (TMultMul _ _) _ = Refl
semRelNotSize (TCast _ _) _ = Refl
semRelNotSize (TCApp _ _) _ = Refl
semRelNotSize TSize0 _ = Refl
semRelNotSize (TSizeUp _) _ = Refl
semRelNotSize (TSizeMax _ _) _ = Refl
semRelNotSize (TSizeFin _) _ = Refl
semRelNotSize TSizeInfty _ = Refl
semRelNotSize (TSizeLt _ _ _) _ = Refl
semRelNotSize (TSizeLe _ _ _) _ = Refl
semRelNotSize (TSizeSub _ _) _ = Refl
semRelNotSize (TDelayed _ _ _ _) _ = Refl
semRelNotSize (TSizeArr _ _) _ = Refl
semRelNotSize TSort _ = Refl
semRelNotSize (TTypeHead _ _) _ = Refl
semRelNotSize TLevity (MkSemRel _ Refl sr) = case sr of {}
semRelNotSize (TLevVal _) _ = Refl
semRelNotSize TRuntimeRep (MkSemRel _ Refl sr) = case sr of {}
semRelNotSize (TRepBoxed _) _ = Refl
semRelNotSize (TRepScalar _) _ = Refl
semRelNotSize (TRepTuple _) _ = Refl
semRelNotSize (TRepSum _) _ = Refl
semRelNotSize (TStatePrim _) _ = Refl
semRelNotSize (TUnboxedTuple _ _) _ = Refl
semRelNotSize (TUnboxedSum _ _) _ = Refl

-- | Any type equal in 'TyEq' to a type inhabiting 'SemRel' is not a size sort.
tyEqNotSize :: foreach (t1 :: Ty) (t2 :: Ty) -> TyEq sig w t1 t2 -> SemRel sig w t1 u1 u2 -> isSizeTy t2 :~: False
tyEqNotSize _ TSize (MkTyEq _ Refl Refl _) (MkSemRel _ Refl sr) = case sr of {}
tyEqNotSize _ TExtSize (MkTyEq _ Refl Refl _) (MkSemRel _ Refl sr) = case sr of {}
tyEqNotSize _ (TCon _) _ _ = Refl
tyEqNotSize _ (TApp _ _) _ _ = Refl
tyEqNotSize _ (TArr _ _ _ _ _ _ _) _ _ = Refl
tyEqNotSize _ (TPi _ _ _ _ _) _ _ = Refl
tyEqNotSize _ (TCoArr _ _ _ _ _) _ _ = Refl
tyEqNotSize _ (TCoArrR _ _ _) _ _ = Refl
tyEqNotSize _ (TVar _) _ _ = Refl
tyEqNotSize _ (TAll _ _ _ _) _ _ = Refl
tyEqNotSize _ (TExists _ _ _) _ _ = Refl
tyEqNotSize _ (TPro _ _ _ _) _ _ = Refl
tyEqNotSize _ (TTm _) _ _ = Refl
tyEqNotSize _ (THidden _) _ _ = Refl
tyEqNotSize _ (TFam _ _) _ _ = Refl
tyEqNotSize _ (TPrim _) _ _ = Refl
tyEqNotSize _ (TSolo _) _ _ = Refl
tyEqNotSize _ TMatchability _ _ = Refl
tyEqNotSize _ TMultiplicity _ _ = Refl
tyEqNotSize _ TMultOne _ _ = Refl
tyEqNotSize _ TMultMany _ _ = Refl
tyEqNotSize _ (TMultMul _ _) _ _ = Refl
tyEqNotSize _ (TCast _ _) _ _ = Refl
tyEqNotSize _ (TCApp _ _) _ _ = Refl
tyEqNotSize _ TSize0 _ _ = Refl
tyEqNotSize _ (TSizeUp _) _ _ = Refl
tyEqNotSize _ (TSizeMax _ _) _ _ = Refl
tyEqNotSize _ (TSizeFin _) _ _ = Refl
tyEqNotSize _ TSizeInfty _ _ = Refl
tyEqNotSize _ (TSizeLt _ _ _) _ _ = Refl
tyEqNotSize _ (TSizeLe _ _ _) _ _ = Refl
tyEqNotSize _ (TSizeSub _ _) _ _ = Refl
tyEqNotSize _ (TDelayed _ _ _ _) _ _ = Refl
tyEqNotSize _ (TSizeArr _ _) _ _ = Refl
tyEqNotSize _ TSort _ _ = Refl
tyEqNotSize _ (TTypeHead _ _) _ _ = Refl
tyEqNotSize _ TLevity (MkTyEq _ Refl Refl _) (MkSemRel _ Refl sr) = case sr of {}
tyEqNotSize _ (TLevVal _) _ _ = Refl
tyEqNotSize _ TRuntimeRep (MkTyEq _ Refl Refl _) (MkSemRel _ Refl sr) = case sr of {}
tyEqNotSize _ (TRepBoxed _) _ _ = Refl
tyEqNotSize _ (TRepScalar _) _ _ = Refl
tyEqNotSize _ (TRepTuple _) _ _ = Refl
tyEqNotSize _ (TRepSum _) _ _ = Refl
tyEqNotSize _ (TStatePrim _) _ _ = Refl
tyEqNotSize _ (TUnboxedTuple _ _) _ _ = Refl
tyEqNotSize _ (TUnboxedSum _ _) _ _ = Refl

-- | Extract 'ModeLRestriction' from a 'TermBinderKind'.
tbkToModeLRestriction :: TermBinderKind sig tm a st -> ModeLRestriction sig tm a
tbkToModeLRestriction (TBKLogGround decl) = MLRLog decl
tbkToModeLRestriction (TBKProgGround _) = MLRProg
tbkToModeLRestriction TBKProgOther = MLRProg

-- | Local symmetry of propositional equality.
symEqLocal :: a :~: b -> b :~: a
symEqLocal Refl = Refl

-- | Close a @KType@-kinded type along an irrelevant 'CloseSub' without leaving @actKindThin ... KType@.
closeSubKindType ::
    foreach
        (sig :: Sig)
        (g :: List Entry)
        (w0 :: List Entry)
        (w :: List Entry)
        (th :: Thin)
        (sl :: List CloseItem)
        (t :: Ty) ->
    CloseSub Irrel sig g w0 w th sl ->
    HasKind sig (appendCtx g w0) t KType ->
    HasKind sig w (actTyThin th Zero sl t) KType
closeSubKindType sig g w0 w th sl t sub hk =
    case closedKindActThin th Zero sl CKType of
        Refl -> closeSubKind sig g w0 w th sl t sub hk

-- | Close a @KType@-kinded type under a local prefix @gExtra@ without leaving @actKindThin ... KType@.
closeSubKindTypeLoc ::
    foreach
        (sig :: Sig)
        (g :: List Entry)
        (w0 :: List Entry)
        (w :: List Entry)
        (th :: Thin)
        (sl :: List CloseItem)
        (gExtra :: List Entry)
        (t :: Ty) ->
    CloseSub Irrel sig g w0 w th sl ->
    HasKind sig (appendCtx gExtra (appendCtx g w0)) t KType ->
    HasKind sig (appendCtx (actLocThin th sl gExtra) w) (actTyThin th (lenCtx gExtra) sl t) KType
closeSubKindTypeLoc sig g w0 w th sl gExtra t sub hk =
    case closedKindActThin th (lenCtx gExtra) sl CKType of
        Refl -> closeSubKindLoc sig g w0 w th sl gExtra t sub hk

-- | Close a @KType@-kinded type under a single binder @en@ without leaving @actKindThin ... KType@.
closeSubKindTypeAt1 ::
    foreach
        (sig :: Sig)
        (g :: List Entry)
        (w0 :: List Entry)
        (w :: List Entry)
        (th :: Thin)
        (sl :: List CloseItem)
        (en :: Entry)
        (t :: Ty) ->
    CloseSub Irrel sig g w0 w th sl ->
    HasKind sig (en : appendCtx g w0) t KType ->
    HasKind sig (actEntryThin th Zero sl en : w) (actTyThin th (Succ Zero) sl t) KType
closeSubKindTypeAt1 sig g w0 w th sl en t sub hk =
    case closedKindActThin th (Succ Zero) sl CKType of
        Refl -> closeSubKindAt1 sig g w0 w th sl en t sub hk

-- | Close an index-kinded type at a closed fragment-F index kind.
closeSubKindIdx ::
    foreach
        (sig :: Sig)
        (g :: List Entry)
        (w0 :: List Entry)
        (w :: List Entry)
        (th :: Thin)
        (sl :: List CloseItem)
        (t :: Ty)
        (k :: Kind) ->
    IdxKindF sig k ->
    CloseSub Irrel sig g w0 w th sl ->
    HasKind sig (appendCtx g w0) t k ->
    HasKind sig w (actTyThin th Zero sl t) k
closeSubKindIdx sig g w0 w th sl t _ ik sub hk =
    case closedKindActThin th Zero sl (idxKindFToClosed ik) of
        Refl -> closeSubKind sig g w0 w th sl t sub hk

-- | Thinning-based closing substitutions leave the index type of a closed fragment-F 'IdxKindF' unchanged.
idxKindFActThinTy ::
    foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (t :: Ty) ->
    IdxKindF sig (KVal t) ->
    actTyThin th c sl t :~: t
idxKindFActThinTy th c sl (TCon d) (IKFData _) = actTyThinCon th c sl d
idxKindFActThinTy th c sl (TArr ModeL (TTm (EMatch Unmatchable)) TMultMany _ _ (TCon d1) (TCon d2)) (IKFFun _ _) =
    case actTyThinArrLifted th c sl ModeL (TTm (EMatch Unmatchable)) TMultMany (TCon d1) (TCon d2) of
        Refl -> case actTyThinMatchFlag th c sl Unmatchable of
            Refl -> case actTyThinMultMany th c sl of
                Refl -> case actTyThinCon th c sl d1 of
                    Refl -> case actTyThinCon th c sl d2 of Refl -> Refl
idxKindFActThinTy th c sl TMatchability IKFMatch = actTyThinMatchTy th c sl
idxKindFActThinTy th c sl TMultiplicity IKFMult = actTyThinMultTy th c sl

-- | Reflexivity of 'JoinAtMask' on any list of erased terms.
joinAtMaskRefl :: foreach (bs :: List Bool) (us :: List U) -> JoinAtMask sig bs us us -> JoinAtMask sig bs us us
joinAtMaskRefl _ _ j = j

-- | Build a reflexive 'JoinAtMask' from any existing 'JoinAtMask' by taking the left side.
joinAtMaskDiagLeft :: JoinAtMask sig bs us1 us2 -> JoinAtMask sig bs us1 us1
joinAtMaskDiagLeft JAMNil = JAMNil
joinAtMaskDiagLeft (JAMTrue _ rest) = JAMTrue joinNomRefl (joinAtMaskDiagLeft rest)
joinAtMaskDiagLeft (JAMFalse rest) = JAMFalse (joinAtMaskDiagLeft rest)

-- | Shift a 'JoinAtMask' into a left-diagonal mask across any thinning.
joinAtMaskDiagShift ::
    foreach (th2 :: Thin) (sl1 :: List CloseItem) ->
    JoinAtMask sig bs (eraseCloseSub sl1) us2 ->
    JoinAtMask sig bs (eraseCloseSub (shiftCloseSubThin th2 sl1)) (eraseCloseSub (shiftCloseSubThin th2 sl1))
joinAtMaskDiagShift _ [] JAMNil = JAMNil
joinAtMaskDiagShift th2 (MkCloseItem _ _ : rest) (JAMTrue _ j) = JAMTrue joinNomRefl (joinAtMaskDiagShift th2 rest j)
joinAtMaskDiagShift th2 (MkCloseItem _ _ : rest) (JAMFalse j) = JAMFalse (joinAtMaskDiagShift th2 rest j)

-- | Expand both erased sides of a packaged 'SemRel' along 'ParNomStar'.
semRelExpandBoth ::
    foreach (sig :: Sig) (w :: List Entry) (t :: Ty) (u0 :: U) (u1 :: U) (v0 :: U) (v1 :: U) ->
    ParNomStar sig u0 u1 ->
    ParNomStar sig v0 v1 ->
    SemRel sig w t u1 v1 ->
    SemRel sig w t u0 v0
semRelExpandBoth sig w t u0 u1 v0 v1 r1 r2 sr =
    semRelExpandLeft sig w t u0 u1 v0 r1 (semRelExpandRight sig w t u1 v0 v1 r2 sr)

-- | Recover the two argument lists from 'FCallArgs' at runtime using 'coEnds'.
fCallArgsTs ::
    foreach (sig :: Sig) (g :: List Entry) (kos :: List Co) ->
    FCallArgs sig g mctx fTy kos ts1 ts2 resTy ->
    Is2 ts1 ts2
fCallArgsTs _ _ [] (FCANil _) = Is2 [] []
fCallArgsTs sig g (co : kos) (FCAConsArr _ fc _ _ _ _ rest) =
    case coEnds sig g co (fCoHasToCoHas fc) of
        Is2 t1 t2 -> case fCallArgsTs sig g kos rest of
            Is2 ts1 ts2 -> Is2 (t1 : ts1) (t2 : ts2)

-- | Build a reflexive 'JoinAtMask' on a list of erased terms for a given 'CPModeOk' (left diagonal).
cpModeLeftJoinMask ::
    foreach (sig :: Sig) (g :: List Entry) (mctx :: ModeCtx) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl1 :: List CloseItem) (sl2 :: List CloseItem) ->
    CPModeOk sig g mctx w0 w th sl1 sl2 ->
    ClosingPair sig g w0 w th sl1 sl2 ->
    JoinAtMask sig (rdepMask mctx) (eraseCloseSub sl1) (eraseCloseSub sl1)
cpModeLeftJoinMask sig g mctx w0 w th sl1 sl2 ok cp = joinAtMaskDiagLeft (cpModeToJoinMask sig g mctx w0 w th sl1 sl2 ok cp)

-- | Closedness of erased Peano numerals.
natValueClosed :: foreach (d :: Nat) (n :: Nat) -> ClosedU (eraseE (natValue d n))
natValueClosed _ Zero = SUCon SUsNil
natValueClosed d (Succ n) = SUCon (SUsCons (natValueClosed d n) SUsNil)

-- | Shifting a Peano numeral is the identity.
shiftENatValue :: foreach (c :: Nat) (d :: Nat) (n :: Nat) -> shiftE c (natValue d n) :~: natValue d n
shiftENatValue _ _ Zero = Refl
shiftENatValue c d (Succ n) = case shiftENatValue c d n of Refl -> Refl

-- | Thinning a Peano numeral is the identity.
shiftEThinNatValue :: foreach (th :: Thin) (d :: Nat) (n :: Nat) -> shiftEThin th (natValue d n) :~: natValue d n
shiftEThinNatValue [] _ _ = Refl
shiftEThinNatValue (c : cs) d n = case shiftENatValue c d n of Refl -> shiftEThinNatValue cs d n

-- | Shifting a reflected Peano numeral is the identity.
shiftTyReflectNatValue :: foreach (c :: Nat) (d :: Nat) (n :: Nat) -> shiftTy c (reflect (natValue d n)) :~: reflect (natValue d n)
shiftTyReflectNatValue c d n = case shiftReflect c (natValue d n) of Refl -> case shiftENatValue c d n of Refl -> Refl

-- | Thinning a reflected Peano numeral is the identity.
shiftTyThinReflectNatValue :: foreach (th :: Thin) (d :: Nat) (n :: Nat) -> shiftTyThin th (reflect (natValue d n)) :~: reflect (natValue d n)
shiftTyThinReflectNatValue [] _ _ = Refl
shiftTyThinReflectNatValue (c : cs) d n = case shiftTyReflectNatValue c d n of Refl -> shiftTyThinReflectNatValue cs d n

-- | Shifting a canonical ground value is the identity.
shiftEGroundValue :: foreach (c :: Nat) (d :: Nat) (arg :: Expr) -> GroundValue dom d arg -> shiftE c arg :~: arg
shiftEGroundValue c d _ (NatValue n) = shiftENatValue c d n
shiftEGroundValue _ _ _ BoolFalse = Refl
shiftEGroundValue _ _ _ BoolTrue = Refl

-- | Thinning a canonical ground value is the identity.
shiftEThinGroundValue :: foreach (th :: Thin) (d :: Nat) (arg :: Expr) -> GroundValue dom d arg -> shiftEThin th arg :~: arg
shiftEThinGroundValue [] _ _ _ = Refl
shiftEThinGroundValue (c : cs) d arg val = case shiftEGroundValue c d arg val of Refl -> shiftEThinGroundValue cs d arg val

-- | Erasing @shiftEN n e@ equals @shiftUN Zero n (eraseE e)@.
eraseShiftEN :: foreach (n :: Nat) (e :: Expr) -> eraseE (shiftEN n e) :~: shiftUN Zero n (eraseE e)
eraseShiftEN Zero _ = Refl
eraseShiftEN (Succ n) e = case eraseShiftE Zero (shiftEN n e) of Refl -> case eraseShiftEN n e of Refl -> Refl

-- | Append two lists of erased terms.
appendUs :: List U -> List U -> List U
appendUs [] ys = ys
appendUs (x : xs) ys = x : appendUs xs ys

-- | Length witness between a 'Nat' and a 'List U'.
type SameLenU :: Nat -> List U -> Type
data SameLenU n xs where
    SLUZero :: SameLenU Zero []
    SLUSucc :: SameLenU n xs -> SameLenU (Succ n) (x : xs)

-- | Erasure of 'appendClose' is 'appendUs'.
eraseCloseSubAppend :: foreach (pre :: List CloseItem) (sl :: List CloseItem) -> eraseCloseSub (appendClose pre sl) :~: appendUs (eraseCloseSub pre) (eraseCloseSub sl)
eraseCloseSubAppend [] _ = Refl
eraseCloseSubAppend (MkCloseItem _ _ : pre) sl = case eraseCloseSubAppend pre sl of Refl -> Refl

-- | Length of 'eraseCloseSub' matches 'SameLenClose'.
sameLenCloseErase :: SameLenClose n pre -> SameLenU n (eraseCloseSub pre)
sameLenCloseErase SLCZero = SLUZero
sameLenCloseErase (SLCSucc rest) = SLUSucc (sameLenCloseErase rest)

-- | Cancelling @n@ leading shifts against @n@ leading erased items in 'actUThin'.
actUThinShiftUN ::
    foreach (th :: Thin) (n :: Nat) (pre :: List U) (us :: List U) (u :: U) ->
    SameLenU n pre ->
    actUThin th Zero (appendUs pre us) (shiftUN Zero n u) :~: actUThin th Zero us u
actUThinShiftUN _ Zero [] _ _ SLUZero = Refl
actUThinShiftUN th (Succ n) (v : pre) us u (SLUSucc rest) =
    case actUThinConsShift th v (appendUs pre us) (shiftUN Zero n u) of
        Refl -> actUThinShiftUN th n pre us u rest

-- | Helper: @liftThinN n (a : as) :~: addNat n a : liftThinN n as@.
liftThinNConsTop :: foreach (n :: Nat) (a :: Nat) (as :: Thin) -> liftThinN n (a : as) :~: addNat n a : liftThinN n as
liftThinNConsTop Zero _ _ = Refl
liftThinNConsTop (Succ n) a as = case liftThinNConsTop n a as of Refl -> Refl

-- | Helper: @actUThin@ above zero leaves @UVar Zero@ unchanged.
actUThinShiftVarZero :: foreach (th :: Thin) (c :: Nat) (us :: List U) -> actUThin th (Succ c) us (UVar Zero) :~: UVar Zero
actUThinShiftVarZero th c [] = go c th
  where
    go :: foreach (c0 :: Nat) (th0 :: Thin) -> shiftUThin (liftThinN (Succ c0) th0) (UVar Zero) :~: UVar Zero
    go _ [] = Refl
    go c0 (k : ks) = case liftThinNConsTop (Succ c0) k ks of
        Refl -> go c0 ks
actUThinShiftVarZero th c (_ : rest) = case actUThinShiftVarZero th (Succ c) rest of Refl -> Refl

-- | Looking up @UVar n@ after @n@ leading items returns the next closed erased term.
actUThinLookupClosed ::
    foreach (th :: Thin) (n :: Nat) (pre :: List U) (x :: U) (us :: List U) ->
    SameLenU n pre ->
    ClosedU x ->
    actUThin th Zero (appendUs pre (x : us)) (UVar n) :~: x
actUThinLookupClosed th Zero [] x us SLUZero _ =
    case actUThinShiftVarZero th Zero us of
        Refl -> Refl
actUThinLookupClosed th (Succ n) (v : pre) x us (SLUSucc rest) cx =
    case actUThinConsShift th v (appendUs pre (x : us)) (UVar n) of
        Refl -> actUThinLookupClosed th n pre x us rest cx

-- | Helper: @lamsLen n (telLift k cbs) :~: lamsLen n cbs@.
lamsLenTelLift :: foreach (n :: Nat) (k :: Nat) (cbs :: List LamB) -> lamsLen n (telLift k cbs) :~: lamsLen n cbs
lamsLenTelLift _ _ [] = Refl
lamsLenTelLift n k (MkLamB _ _ _ : bs) = lamsLenTelLift (Succ n) (Succ k) bs

-- | Helper: @actTyThin@ distributes over @arrsTy cbs rB@.
actTyThinArrsTy ::
    foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (cbs :: List LamB) (rB :: Ty) ->
    actTyThin th c sl (arrsTy cbs rB) :~: arrsTy (actLamBsThin th c sl cbs) (actTyThin th c sl rB)
actTyThinArrsTy _ _ _ [] _ = Refl
actTyThinArrsTy th c sl (MkLamB tm mp a : bs) rB =
    case actTyThinArrLifted th c sl tm (TTm (EMatch Unmatchable)) mp a (arrsTy bs rB) of
        Refl -> case actTyThinMatchFlag th c sl Unmatchable of
            Refl -> case actTyThinArrsTy th c sl bs rB of Refl -> Refl

-- | Action of @actTyThin@ on a list of 'LamB' annotations.
actLamBsThin :: Thin -> Nat -> List CloseItem -> List LamB -> List LamB
actLamBsThin _ _ _ [] = []
actLamBsThin th c sl (MkLamB tm mp a : bs) = MkLamB tm (actTyThin th c sl mp) (actTyThin th c sl a) : actLamBsThin th c sl bs

-- | Helper: @shiftTyThin@ distributes over @arrsTy cbs rB@.
shiftTyThinArrsTy ::
    foreach (th :: Thin) (cbs :: List LamB) (rB :: Ty) ->
    shiftTyThin th (arrsTy cbs rB) :~: arrsTy (shiftLamBsThin th cbs) (shiftTyThin th rB)
shiftTyThinArrsTy th cbs rB =
    case liftThinNZero th of
        Refl -> case actTyThinArrsTy th Zero [] cbs rB of
            Refl -> case actLamBsThinNil th cbs of Refl -> Refl
  where
    actLamBsThinNil :: foreach (th0 :: Thin) (bs0 :: List LamB) -> actLamBsThin th0 Zero [] bs0 :~: shiftLamBsThin th0 bs0
    actLamBsThinNil _ [] = Refl
    actLamBsThinNil th0 (MkLamB _ _ _ : bs) = case liftThinNZero th0 of Refl -> case actLamBsThinNil th0 bs of Refl -> Refl

-- | Thinning on a list of 'LamB' annotations.
shiftLamBsThin :: Thin -> List LamB -> List LamB
shiftLamBsThin _ [] = []
shiftLamBsThin th (MkLamB tm mp a : bs) = MkLamB tm (shiftTyThin th mp) (shiftTyThin th a) : shiftLamBsThin th bs

-- | Helper: @instTm@ distributes over @arrsTy cbs rB@.
instTmArrsTy ::
    foreach (cbs :: List LamB) (rB :: Ty) (e :: Expr) ->
    instTm (arrsTy cbs rB) e :~: arrsTy (instTmLamBs cbs e) (instTm rB e)
instTmArrsTy [] _ _ = Refl
instTmArrsTy (MkLamB _ _ _ : bs) rB e = case instTmArrsTy bs rB e of Refl -> Refl

-- | Term instantiation on a list of 'LamB' annotations.
instTmLamBs :: List LamB -> Expr -> List LamB
instTmLamBs [] _ = []
instTmLamBs (MkLamB tm mp a : bs) e = MkLamB tm (instTm mp e) (instTm a e) : instTmLamBs bs e

-- | Helper: @actTyThin@ at index @Zero@ cancels @TVar n@ past @n@ items to a closed reflected numeral.
actTyThinLookupNat ::
    foreach (th :: Thin) (n :: Nat) (pre :: List CloseItem) (d :: Nat) (valN :: Nat) (sl :: List CloseItem) ->
    SameLenClose n pre ->
    actTyThin th Zero (appendClose pre (MkCloseItem (RANom (CoRefl unitBody)) (natValue d valN) : sl)) (TVar n) :~: reflect (natValue d valN)
actTyThinLookupNat th Zero [] d valN sl SLCZero =
    case actTyThinVarZeroLocal th Zero sl of
        Refl -> Refl
  where
    actTyThinVarZeroLocal :: foreach (th0 :: Thin) (c0 :: Nat) (sl0 :: List CloseItem) -> actTyThin th0 (Succ c0) sl0 (TVar Zero) :~: TVar Zero
    actTyThinVarZeroLocal th0 c0 [] = go c0 th0
      where
        go :: foreach (c1 :: Nat) (th1 :: Thin) -> shiftTyThin (liftThinN (Succ c1) th1) (TVar Zero) :~: TVar Zero
        go _ [] = Refl
        go c1 (k : ks) = case liftThinNConsTop (Succ c1) k ks of Refl -> go c1 ks
    actTyThinVarZeroLocal th0 c0 (_ : rest) = case actTyThinVarZeroLocal th0 (Succ c0) rest of Refl -> Refl
actTyThinLookupNat th (Succ n) (ci : pre) d valN sl (SLCSucc rest) =
    case actTyThinConsShiftLocal th ci (appendClose pre (MkCloseItem (RANom (CoRefl unitBody)) (natValue d valN) : sl)) (TVar n) of
        Refl -> actTyThinLookupNat th n pre d valN sl rest

-- | Helper: @appendClose@ is associative.
appendCloseAssoc :: foreach (xs :: List CloseItem) (ys :: List CloseItem) (zs :: List CloseItem) -> appendClose (appendClose xs ys) zs :~: appendClose xs (appendClose ys zs)
appendCloseAssoc [] _ _ = Refl
appendCloseAssoc (_ : xs) ys zs = case appendCloseAssoc xs ys zs of Refl -> Refl

-- | Helper: @appendClose xs [y]@ has length @Succ n@.
sameLenCloseSnoc :: foreach (y :: CloseItem) -> SameLenClose n xs -> SameLenClose (Succ n) (appendClose xs [y])
sameLenCloseSnoc _ SLCZero = SLCSucc SLCZero
sameLenCloseSnoc y (SLCSucc rest) = SLCSucc (sameLenCloseSnoc y rest)

-- | Helper: push a 'CloseItem' onto the end of a 'SameLenClose' witness (keeping order).
appendCloseNilR :: foreach (xs :: List CloseItem) -> appendClose xs [] :~: xs
appendCloseNilR [] = Refl
appendCloseNilR (_ : xs) = case appendCloseNilR xs of Refl -> Refl

-- | Helper: @shiftCloseSubThin@ commutes with 'appendClose'.
shiftCloseSubThinAppend ::
    foreach (th :: Thin) (xs :: List CloseItem) (ys :: List CloseItem) ->
    shiftCloseSubThin th (appendClose xs ys) :~: appendClose (shiftCloseSubThin th xs) (shiftCloseSubThin th ys)
shiftCloseSubThinAppend _ [] _ = Refl
shiftCloseSubThinAppend th (MkCloseItem _ _ : xs) ys = case shiftCloseSubThinAppend th xs ys of Refl -> Refl

-- | Helper: 'shiftCloseSubThin' preserves 'SameLenClose'.
sameLenCloseShift :: foreach (th :: Thin) -> SameLenClose n xs -> SameLenClose n (shiftCloseSubThin th xs)
sameLenCloseShift _ SLCZero = SLCZero
sameLenCloseShift th (SLCSucc rest) = SLCSucc (sameLenCloseShift th rest)

-- | Helper: one-step 'PNBeta' reduction wrapped in 'ParNomStar'.
parNomStarBeta :: foreach (body :: U) (arg :: U) -> ParNomStar sig (UApp (ULam body) arg) (substU Zero arg body)
parNomStarBeta body arg = StarStep (PNBeta (parNomRefl body) (parNomRefl arg)) StarRefl

-- | Helper: one-step 'PNUnroll' reduction wrapped in 'ParNomStar'.
parNomStarUnroll :: foreach (body :: U) -> ParNomStar sig (UFix body) (substU Zero (UFix body) body)
parNomStarUnroll body = StarStep (PNUnroll (parNomRefl body)) StarRefl

-- | Helper: @actTyThin th Zero (ci : sl)@ on @shiftTy Zero (shiftTy Zero r)@.
actTyThinShift2 ::
    foreach (th :: Thin) (c1 :: CloseItem) (c2 :: CloseItem) (sl :: List CloseItem) (r :: Ty) ->
    actTyThin th Zero (c1 : c2 : sl) (shiftTy Zero (shiftTy Zero r)) :~: actTyThin th Zero sl r
actTyThinShift2 th c1 c2 sl r =
    case actTyThinConsShiftLocal th c1 (c2 : sl) (shiftTy Zero r) of
        Refl -> actTyThinConsShiftLocal th c2 sl r

-- | Helper: @shiftTyThin th (tConApp d ts) :~: tConApp d (shiftTysThin th ts)@ for 3-arg equality spines.
shiftTyThinEq3 ::
    foreach (th :: Thin) (d :: Nat) (a :: Ty) (b :: Ty) (c :: Ty) ->
    shiftTyThin th (tConApp d [a, b, c]) :~: tConApp d [shiftTyThin th a, shiftTyThin th b, shiftTyThin th c]
shiftTyThinEq3 th d a b c =
    case liftThinNZero th of
        Refl -> actTyThinConApp th Zero [] d [a, b, c]

-- | Helper: @actTyThin th c sl (tConApp d [a, b, e])@ distributes cleanly.
actTyThinEq3 ::
    foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (d :: Nat) (a :: Ty) (b :: Ty) (e :: Ty) ->
    actTyThin th c sl (tConApp d [a, b, e]) :~: tConApp d [actTyThin th c sl a, actTyThin th c sl b, actTyThin th c sl e]
actTyThinEq3 th c sl d a b e = actTyThinConApp th c sl d [a, b, e]

-- | Helper: map a 'Lookup' through 'actTysThin'.
lookupActTys ::
    foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (ts :: List Ty) ->
    Lookup ts k t ->
    Lookup (actTysThin th c sl ts) k (actTyThin th c sl t)
lookupActTys _ _ _ (_ : _) LHere = LHere
lookupActTys th c sl (_ : rest) (LThere l) = LThere (lookupActTys th c sl rest l)

-- | Helper: @shiftEntryThin@ on 'ETerm'.
shiftEntryThinTerm :: foreach (th :: Thin) (a :: Ty) -> shiftEntryThin th (ETerm a) :~: ETerm (shiftTyThin th a)
shiftEntryThinTerm [] _ = Refl
shiftEntryThinTerm (c : cs) a = shiftEntryThinTerm cs (shiftTy c a)

-- | Helper: @shiftEntryThin@ on 'ERet'.
shiftEntryThinRet :: foreach (th :: Thin) (a :: Ty) -> shiftEntryThin th (ERet a) :~: ERet (shiftTyThin th a)
shiftEntryThinRet [] _ = Refl
shiftEntryThinRet (c : cs) a = shiftEntryThinRet cs (shiftTy c a)

-- | Helper: @shiftEntryThin@ on 'ECoer'.
shiftEntryThinCoer :: foreach (th :: Thin) (l :: Ty) (r :: Ty) -> shiftEntryThin th (ECoer l r) :~: ECoer (shiftTyThin th l) (shiftTyThin th r)
shiftEntryThinCoer [] _ _ = Refl
shiftEntryThinCoer (c : cs) l r = shiftEntryThinCoer cs (shiftTy c l) (shiftTy c r)

-- | Helper: @actEntryThin@ on 'ETerm'.
actEntryThinTerm :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (a :: Ty) -> actEntryThin th c sl (ETerm a) :~: ETerm (actTyThin th c sl a)
actEntryThinTerm th c [] a = shiftEntryThinTerm (liftThinN c th) a
actEntryThinTerm th c (_ : rest) a = case actEntryThinTerm th (Succ c) rest a of Refl -> Refl

-- | Helper: @coerNoVarKind@ at head coercion entry.
coerNoVarKindTop :: foreach (sig :: Sig) -> HasKind sig (ECoer l r : w) b KType -> NoVarU Zero (eraseTy b)
coerNoVarKindTop sig hk = coerNoVarKind sig Zero CAHere hk

-- | Helper: @coerNoVarTy@ at head coercion entry.
coerNoVarTyTop :: foreach (sig :: Sig) -> HasTypeM m sig (ECoer l r : g) body b -> NoVarU Zero (eraseE body)
coerNoVarTyTop sig db = coerNoVarTy sig Zero CAHere db

-- | Helper: @substCo Zero (coerRepl c)@ inside @instCo (shiftTy (Succ Zero) b) cTrans@ equals @instCo b (substCo Zero (coerRepl c) cTrans)@.
instCoTransCancel ::
    foreach (b :: Ty) (cTrans :: Co) (c2 :: Co) ->
    instCo (instCo (shiftTy (Succ Zero) b) cTrans) c2 :~: instCo b (substCo Zero (coerRepl c2) cTrans)
instCoTransCancel b cTrans c2 =
    case substSubstTy Zero Zero LEZero (coerRepl c2) (coerRepl cTrans) (shiftTy (Succ Zero) b) of
        Refl -> case substShiftTy (Succ Zero) (shiftRepl Zero (coerRepl c2)) b of
            Refl -> Refl

-- | Helper: @actCoThin@ distributes over @CoTrans@, @CoSym@, @CoVar Zero@, and @shiftCo Zero@.
actCoThinCCoArrBridge ::
    foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (e1 :: Co) (e2 :: Co) ->
    actCoThin th (Succ c) sl (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2)))
        :~: CoTrans (CoTrans (shiftCo Zero (actCoThin th c sl e1)) (CoVar Zero)) (CoSym (shiftCo Zero (actCoThin th c sl e2)))
actCoThinCCoArrBridge th c [] e1 e2 =
    case liftThinNSucc c th of
        Refl -> go (liftThinN c th) e1 e2
  where
    go ::
        foreach (th0 :: Thin) (c1 :: Co) (c2 :: Co) ->
        shiftCoThin (liftThin th0) (CoTrans (CoTrans (shiftCo Zero c1) (CoVar Zero)) (CoSym (shiftCo Zero c2)))
            :~: CoTrans (CoTrans (shiftCo Zero (shiftCoThin th0 c1)) (CoVar Zero)) (CoSym (shiftCo Zero (shiftCoThin th0 c2)))
    go [] _ _ = Refl
    go (k : ks) c1 c2 =
        case shiftShiftCo @Zero @k LEZero c1 of
            Refl -> case shiftShiftCo @Zero @k LEZero c2 of
                Refl -> go ks (shiftCo k c1) (shiftCo k c2)
actCoThinCCoArrBridge th c (ci : rest) e1 e2 =
    case actCoThinCCoArrBridge th (Succ c) rest e1 e2 of
        Refl -> case shiftSubstCo Zero c LEZero (shiftReplN c (closeItemRepl ci)) (actCoThin th (Succ c) rest e1) of
            Refl -> case shiftSubstCo Zero c LEZero (shiftReplN c (closeItemRepl ci)) (actCoThin th (Succ c) rest e2) of
                Refl -> Refl

-- | Helper: @actTyThin@ on @shiftTy (Succ Zero) b@ commutes with shifting at @Succ Zero@.
actTyThinShiftAt1 ::
    foreach (th :: Thin) (sl :: List CloseItem) (b :: Ty) ->
    actTyThin th (Succ (Succ Zero)) sl (shiftTy (Succ Zero) b) :~: shiftTy (Succ Zero) (actTyThin th (Succ Zero) sl b)
actTyThinShiftAt1 th sl b = actTyThinShiftCommLocal (Succ Zero) (Succ Zero) th sl b (leRefl (Succ Zero))

-- | Helper: @shiftCoThin (liftThin th)@ on @CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))@.
shiftCoThinCCoArrBridge ::
    foreach (th :: Thin) (e1 :: Co) (e2 :: Co) ->
    shiftCoThin (liftThin th) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2)))
        :~: CoTrans (CoTrans (shiftCo Zero (shiftCoThin th e1)) (CoVar Zero)) (CoSym (shiftCo Zero (shiftCoThin th e2)))
shiftCoThinCCoArrBridge [] _ _ = Refl
shiftCoThinCCoArrBridge (k : ks) e1 e2 =
    case shiftShiftCo @Zero @k LEZero e1 of
        Refl -> case shiftShiftCo @Zero @k LEZero e2 of
            Refl -> shiftCoThinCCoArrBridge ks (shiftCo k e1) (shiftCo k e2)

-- | Helper: @substShiftCo@ at zero.
substShiftCoZero :: foreach (r :: Repl) (co :: Co) -> substCo Zero r (shiftCo Zero co) :~: co
substShiftCoZero = substShiftCo Zero

-- | Helper: @shiftTyThin (liftThin th) (shiftTy (Succ Zero) b) :~: shiftTy (Succ Zero) (shiftTyThin (liftThin th) b)@.
shiftTyThinShiftAt1 ::
    foreach (th :: Thin) (b :: Ty) ->
    shiftTyThin (liftThin (liftThin th)) (shiftTy (Succ Zero) b) :~: shiftTy (Succ Zero) (shiftTyThin (liftThin th) b)
shiftTyThinShiftAt1 [] _ = Refl
shiftTyThinShiftAt1 (k : ks) b =
    case shiftShiftTy @(Succ Zero) @(Succ k) (LESucc LEZero) b of
        Refl -> shiftTyThinShiftAt1 ks (shiftTy (Succ k) b)

-- | Helper: @actTyThin th (Succ Zero) sl (TCoArr ...)@ -> wait, @actTyThin@ on the RHS body of 'FCCoArr'.
actTyThinFCCoArrBody ::
    foreach (th :: Thin) (sl :: List CloseItem) (b2 :: Ty) (e1 :: Co) (e2 :: Co) ->
    actTyThin th (Succ Zero) sl (instCo (shiftTy (Succ Zero) b2) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))))
        :~: instCo
                (shiftTy (Succ Zero) (actTyThin th (Succ Zero) sl b2))
                (CoTrans (CoTrans (shiftCo Zero (actCoThin th Zero sl e1)) (CoVar Zero)) (CoSym (shiftCo Zero (actCoThin th Zero sl e2))))
actTyThinFCCoArrBody th sl b2 e1 e2 =
    case actTyThinInstCoAt th (Succ Zero) sl (shiftTy (Succ Zero) b2) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))) of
        Refl -> case actTyThinShiftAt1 th sl b2 of
            Refl -> case actCoThinCCoArrBridge th Zero sl e1 e2 of Refl -> Refl

-- | Helper: @shiftTyThin (liftThin th2)@ on the instantiated RHS body of 'FCCoArr'.
shiftTyThinFCCoArrBody ::
    foreach (th2 :: Thin) (b2 :: Ty) (e1 :: Co) (e2 :: Co) ->
    shiftTyThin
        (liftThin th2)
        (instCo (shiftTy (Succ Zero) b2) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))))
        :~: instCo
                (shiftTy (Succ Zero) (shiftTyThin (liftThin th2) b2))
                (CoTrans (CoTrans (shiftCo Zero (shiftCoThin th2 e1)) (CoVar Zero)) (CoSym (shiftCo Zero (shiftCoThin th2 e2))))
shiftTyThinFCCoArrBody th2 b2 e1 e2 =
    case shiftTyThinInstCo (liftThin th2) (shiftTy (Succ Zero) b2) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))) of
        Refl -> case shiftTyThinShiftAt1 th2 b2 of
            Refl -> case shiftCoThinCCoArrBridge th2 e1 e2 of Refl -> Refl

-- | Helper: @actCoThin@ distributes over @CoTrans@, @CoSym@, @CoCoArrL@, @CoCoArrR@.
actCoThinCoInstArg ::
    foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (rco :: RCo) (co :: Co) ->
    actCoThin th c sl (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco))))
        :~: CoTrans (CoCoArrL (actRCoThin th c sl rco)) (CoTrans (actCoThin th c sl co) (CoSym (CoCoArrR (actRCoThin th c sl rco))))
actCoThinCoInstArg th c [] rco co = go (liftThinN c th) rco co
  where
    go ::
        foreach (th0 :: Thin) (r0 :: RCo) (c0 :: Co) ->
        shiftCoThin th0 (CoTrans (CoCoArrL r0) (CoTrans c0 (CoSym (CoCoArrR r0))))
            :~: CoTrans (CoCoArrL (shiftRCoThin th0 r0)) (CoTrans (shiftCoThin th0 c0) (CoSym (CoCoArrR (shiftRCoThin th0 r0))))
    go [] _ _ = Refl
    go (k : ks) r0 c0 = go ks (shiftRCo k r0) (shiftCo k c0)
actCoThinCoInstArg th c (_ : rest) rco co = case actCoThinCoInstArg th (Succ c) rest rco co of Refl -> Refl

--------------------------------------------------------------------------------
-- Part 4b: Non-mutual Peano recursor helpers (stripTelFix, fixNatLoop, fixNatRLoop)
--------------------------------------------------------------------------------

-- | World strengthening on packaged 'SemRel'.
semRelStrengthenWk ::
    foreach (sig :: Sig) (w :: List Entry) (w' :: List Entry) (th :: Thin) (t :: Ty) (u1 :: U) (u2 :: U) ->
    FunExtWorld sig w ->
    WorldWk sig th w w' ->
    SemRel sig w' (shiftTyThin th t) u1 u2 ->
    SemRel sig w t u1 u2
semRelStrengthenWk sig w w' th t u1 u2 fw ww (MkSemRel sh eqSh sr) =
    case tyShapeShiftThin th t of
        Refl -> MkSemRel sh eqSh (semRelStrengthenWkAt sig sh w w' th t u1 u2 fw ww sr)

-- | Local shift-distribution lemma for 'branchAt'.
shiftBranchAtLocal ::
    foreach (c :: Nat) (i :: Maybe Nat) (as :: List U) (def :: U) ->
    shiftU c (branchAt i as def) :~: branchAt i (shiftUs c as) (shiftU c def)
shiftBranchAtLocal _ Nothing _ _ = Refl
shiftBranchAtLocal _ (Just _) [] _ = Refl
shiftBranchAtLocal _ (Just Zero) (_ : _) _ = Refl
shiftBranchAtLocal c (Just (Succ i)) (_ : as) def = shiftBranchAtLocal c (Just i) as def

-- | Local shifting preservation for 'ParNom'.
parNomShiftLocal :: foreach (c :: Nat) (a :: U) -> ParNom sig a b -> ParNom sig (shiftU c a) (shiftU c b)
parNomShiftLocal c a p = case p of
    PNVisibility -> case a of
        UVisibility _ -> PNVisibility
    PNLit -> case a of
        ULit _ -> PNLit
    PNVar -> case a of
        UVar _ -> PNVar
    PNLam pb -> case a of
        ULam b -> PNLam (parNomShiftLocal (Succ c) b pb)
    PNApp pf pa -> case a of
        UApp f x -> PNApp (parNomShiftLocal c f pf) (parNomShiftLocal c x pa)
    PNPack pf pa -> case a of
        UPack f x -> PNPack (parNomShiftLocal c f pf) (parNomShiftLocal c x pa)
    PNOpen pp pb -> case a of
        UOpen pkg b -> PNOpen (parNomShiftLocal c pkg pp) (parNomShiftLocal (Succ (Succ c)) b pb)
    PNUnpack pw px pb -> case a of
        UOpen (UPack w x) b -> case parNomTarget w pw of
            Is w2 -> case parNomTarget x px of
                Is x2 -> case parNomTarget b pb of
                    Is b2 -> case shiftOpenU c w2 x2 b2 of
                        Refl -> PNUnpack (parNomShiftLocal c w pw) (parNomShiftLocal c x px) (parNomShiftLocal (Succ (Succ c)) b pb)
    PNCon ps -> case a of
        UCon _ _ as -> PNCon (parNomShiftsLocal c as ps)
    PNNode ps -> case a of
        UNode _ _ as -> PNNode (parNomShiftsLocal c as ps)
    PNTyApp pf pa -> case a of
        UTyApp f x -> PNTyApp (parNomShiftLocal c f pf) (parNomShiftLocal c x pa)
    PNBind pb -> case a of
        UBind b -> PNBind (parNomShiftLocal (Succ c) b pb)
    PNNom pu -> case a of
        UNom u -> PNNom (parNomShiftLocal c u pu)
    PNCase ps palts -> case a of
        UCase s alts -> PNCase (parNomShiftLocal c s ps) (parNomShiftsLocal c alts palts)
    PNIntAdd pa pb -> case a of
        UIntAdd _ l r -> PNIntAdd (parNomShiftLocal c l pa) (parNomShiftLocal c r pb)
    PNIntAddValues -> case a of
        UIntAdd _ (ULit (LInt _)) (ULit (LInt _)) -> PNIntAddValues
    PNPrimOp1 pa -> case a of
        UPrimOp1 _ _ x -> PNPrimOp1 (parNomShiftLocal c x pa)
    PNPrimOp1Val eq -> case a of
        UPrimOp1 _ _ (ULit _) -> PNPrimOp1Val eq
    PNPrimOp2 pa pb -> case a of
        UPrimOp2 _ _ l r -> PNPrimOp2 (parNomShiftLocal c l pa) (parNomShiftLocal c r pb)
    PNPrimOp2Val eq -> case a of
        UPrimOp2 _ _ (ULit _) (ULit _) -> PNPrimOp2Val eq
    PNUSum pa -> case a of
        UUSum _ x -> PNUSum (parNomShiftLocal c x pa)
    PNCaseUSum ps palts -> case a of
        UCaseUSum s alts -> PNCaseUSum (parNomShiftLocal c s ps) (parNomShiftsLocal c alts palts)
    PNMatchUSum pa palts -> case a of
        UCaseUSum (UUSum tag x) alts -> case parNomTargets alts palts of
            Is alts' -> case shiftNthU c alts' tag of
                Refl -> PNMatchUSum (parNomShiftLocal c x pa) (parNomShiftsLocal c alts palts)
    PNCaseLit ps pa pd -> case a of
        UCaseLit s _ as def -> PNCaseLit (parNomShiftLocal c s ps) (parNomShiftsLocal (Succ c) as pa) (parNomShiftLocal (Succ c) def pd)
    PNMatchLit pa pd -> case a of
        UCaseLit (ULit l) keys as def -> case parNomTargets as pa of
            Is bs -> case parNomTarget def pd of
                Is def' -> case shiftInstU Zero c LEZero (ULit l) (branchAt (findLit l keys) bs def') of
                    Refl -> case shiftBranchAtLocal (Succ c) (findLit l keys) bs def' of
                        Refl -> PNMatchLit (parNomShiftsLocal (Succ c) as pa) (parNomShiftLocal (Succ c) def pd)
    PNCaseR ps palts -> case a of
        UCaseR s alts -> PNCaseR (parNomShiftLocal c s ps) (parNomShiftsLocal c alts palts)
    PNFamily ps -> case a of
        UFam _ as -> PNFamily (parNomShiftsLocal c as ps)
    PNFamilyBeta (Is rules) (Is rhs) (Is env2) chosen steps chosen2 -> case a of
        UFam _ args -> case parNomTargets args steps of
            Is args2 -> case shiftParamsU c env2 (eraseTy rhs) of
                Refl -> PNFamilyBeta (Is rules) (Is rhs) (Is (shiftUs c env2)) (shiftOrdered c rules args chosen) (parNomShiftsLocal c args steps) (shiftOrdered c rules args2 chosen2)
    PNFix pb -> case a of
        UFix b -> PNFix (parNomShiftLocal (Succ c) b pb)
    PNBeta pb pa -> case a of
        UApp (ULam b) x -> case parNomTarget b pb of
            Is b' -> case parNomTarget x pa of
                Is x' -> case shiftInstU Zero c LEZero x' b' of
                    Refl -> PNBeta (parNomShiftLocal (Succ c) b pb) (parNomShiftLocal c x pa)
    PNMatch pas palts -> case a of
        UCase (UCon _ i as) alts -> case parNomTargets as pas of
            Is as' -> case parNomTargets alts palts of
                Is alts' -> case shiftApplyU c (nthU alts' i) as' of
                    Refl -> case shiftNthU c alts' i of
                        Refl -> PNMatch (parNomShiftsLocal c as pas) (parNomShiftsLocal c alts palts)
    PNMatchR pas palts -> case a of
        UCaseR (UCon _ i as) alts -> case parNomTargets as pas of
            Is as' -> case parNomTargets alts palts of
                Is alts' -> case shiftApplyU c (nthU alts' i) as' of
                    Refl -> case shiftNthU c alts' i of
                        Refl -> PNMatchR (parNomShiftsLocal c as pas) (parNomShiftsLocal c alts palts)
    PNUnroll pb -> case a of
        UFix b -> case parNomTarget b pb of
            Is b' -> case shiftInstU Zero c LEZero (UFix b') b' of
                Refl -> PNUnroll (parNomShiftLocal (Succ c) b pb)

-- | List form of 'parNomShiftLocal'.
parNomShiftsLocal :: foreach (c :: Nat) (as :: List U) -> ParsNom sig as bs -> ParsNom sig (shiftUs c as) (shiftUs c bs)
parNomShiftsLocal _ [] PNNil = PNNil
parNomShiftsLocal c (a : as) (PNCons p ps) = PNCons (parNomShiftLocal c a p) (parNomShiftsLocal c as ps)

-- | Local shifting preservation for 'ParNomStar'.
starNomShiftLocal :: foreach (c :: Nat) (a :: U) -> ParNomStar sig a b -> ParNomStar sig (shiftU c a) (shiftU c b)
starNomShiftLocal _ _ StarRefl = StarRefl
starNomShiftLocal c a (StarStep p rest) = case parNomTarget a p of
    Is a1 -> StarStep (parNomShiftLocal c a p) (starNomShiftLocal c a1 rest)

-- | Lift 'ParNomStar' through a thinning.
parNomStarShiftThin ::
    foreach (th :: Thin) (a :: U) (b :: U) ->
    ParNomStar sig a b ->
    ParNomStar sig (shiftUThin th a) (shiftUThin th b)
parNomStarShiftThin [] _ _ r = r
parNomStarShiftThin (c : cs) a b r = parNomStarShiftThin cs (shiftU c a) (shiftU c b) (starNomShiftLocal c a r)

-- | Weakening of @actUThin@ on any erased expression via 'actEThinWk'.
actUThinWkErase ::
    foreach (th1 :: Thin) (th2 :: Thin) (c :: Nat) (sl :: List CloseItem) (e :: Expr) ->
    actUThin (appendThin th1 th2) c (eraseCloseSub (shiftCloseSubThin th2 sl)) (eraseE e)
        :~: shiftUThin (liftThinN c th2) (actUThin th1 c (eraseCloseSub sl) (eraseE e))
actUThinWkErase th1 th2 c sl e =
    case symEqLocal (eraseActEThin (appendThin th1 th2) c (shiftCloseSubThin th2 sl) e) of
        Refl -> case actEThinWk th1 th2 c sl e of
            Refl -> case eraseShiftEThin (liftThinN c th2) (actEThin th1 c sl e) of
                Refl -> case eraseActEThin th1 c sl e of Refl -> Refl

-- | Build a 'CPModeOk' extension for a term binder from its 'TermBinderKind' and 'EntryRel'.
mkCPModeFromTBK ::
    foreach (sig :: Sig) (tm :: TermMode) (a :: Ty) (st :: VarStatus) (g :: List Entry) (mctx :: ModeCtx) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl1 :: List CloseItem) (sl2 :: List CloseItem) (e1 :: Expr) (e2 :: Expr) ->
    TermBinderKind sig tm a st ->
    EntryRel
        sig
        w
        (ETerm (actTyThin th Zero sl1 a))
        (ETerm (actTyThin th Zero sl2 a))
        (MkCloseItem (RANom (CoRefl unitBody)) e1)
        (MkCloseItem (RANom (CoRefl unitBody)) e2) ->
    CPModeOk sig g mctx w0 w th sl1 sl2 ->
    CPModeOk
        sig
        (ETerm a : g)
        (st : mctx)
        w0
        w
        th
        (MkCloseItem (RANom (CoRefl unitBody)) e1 : sl1)
        (MkCloseItem (RANom (CoRefl unitBody)) e2 : sl2)
mkCPModeFromTBK _ _ (TCon d) _ _ _ _ _ th sl1 _ _ _ (TBKLogGround decl) _ ok =
    case actTyThinCon th Zero sl1 d of
        Refl -> CPModeGroundTerm decl Refl ok
mkCPModeFromTBK _ _ (TCon d) _ _ _ _ _ th sl1 _ _ _ (TBKProgGround decl) _ ok =
    case actTyThinCon th Zero sl1 d of
        Refl -> CPModeGroundTerm decl Refl ok
mkCPModeFromTBK _ _ _ _ _ _ _ _ _ _ _ _ _ TBKProgOther _ ok =
    CPModeOtherTerm Refl ok

-- | Build a 'CPModeOk' extension for a 'LetBinderKind' and 'EntryRel'.
mkCPModeFromLBK ::
    foreach (sig :: Sig) (mctx0 :: ModeCtx) (e0 :: Expr) (a :: Ty) (st :: VarStatus) (g :: List Entry) (mctx :: ModeCtx) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl1 :: List CloseItem) (sl2 :: List CloseItem) (e1 :: Expr) (e2 :: Expr) ->
    LetBinderKind sig mctx0 e0 a st ->
    EntryRel
        sig
        w
        (ETerm (actTyThin th Zero sl1 a))
        (ETerm (actTyThin th Zero sl2 a))
        (MkCloseItem (RANom (CoRefl unitBody)) e1)
        (MkCloseItem (RANom (CoRefl unitBody)) e2) ->
    CPModeOk sig g mctx w0 w th sl1 sl2 ->
    CPModeOk
        sig
        (ETerm a : g)
        (st : mctx)
        w0
        w
        th
        (MkCloseItem (RANom (CoRefl unitBody)) e1 : sl1)
        (MkCloseItem (RANom (CoRefl unitBody)) e2 : sl2)
mkCPModeFromLBK _ _ _ (TCon d) _ _ _ _ _ th sl1 _ _ _ (LBKGround decl) _ ok =
    case actTyThinCon th Zero sl1 d of
        Refl -> CPModeGroundTerm decl Refl ok
mkCPModeFromLBK _ mctx0 e0 _ _ _ _ _ _ _ _ _ _ _ LBKOther _ ok =
    case rdepLetOther mctx0 e0 of
        Refl -> CPModeOtherTerm Refl ok

-- | Helper: @modeOfGround tm@ always has @rdepAllowInTy :~: True@.
rdepModeOfGround :: foreach (tm :: TermMode) -> rdepAllowInTy (modeOfGround tm) :~: True
rdepModeOfGround ModeL = Refl
rdepModeOfGround ModeP = Refl

-- | Helper: @shiftTyThin@ distributes over @actTyThin@ on @shiftTyN k a@ via @actTyThinShiftN@.
actTyThinPreCancel ::
    foreach (th :: Thin) (k :: Nat) (pre :: List CloseItem) (slBase :: List CloseItem) (a :: Ty) ->
    SameLenClose k pre ->
    actTyThin th Zero (appendClose pre slBase) (shiftTyN k a) :~: actTyThin th Zero slBase a
actTyThinPreCancel = actTyThinShiftN

-- | Recover the 'VarStatus' of a 'TermBinderKind' at runtime.
tbkStatus :: TermBinderKind sig tm a st -> Is st
tbkStatus (TBKLogGround _) = Is VSFiniteGround
tbkStatus (TBKProgGround _) = Is VSProgGround
tbkStatus TBKProgOther = Is VSProgOther

-- | Recover the 'VarStatus' of a 'LetBinderKind' at runtime.
lbkStatus :: foreach (mc :: ModeCtx) (e :: Expr) -> LetBinderKind sig mc e a st -> Is st
lbkStatus mc e (LBKGround _) = Is (letGroundStatus mc e)
lbkStatus mc e LBKOther = Is (letOtherStatus mc e)

-- | Helper: @telCtx@ commutes with 'appendCtx'.
telCtxAppend ::
    foreach (bs :: List LamB) (g1 :: List Entry) (g2 :: List Entry) ->
    telCtx bs (appendCtx g1 g2) :~: appendCtx (telCtx bs g1) g2
telCtxAppend [] _ _ = Refl
telCtxAppend (MkLamB _ _ a : bs) g1 g2 = telCtxAppend bs (ETerm a : g1) g2

-- | Split witness recovering the local prefix of @mctxOut@ produced by 'FTelKinds'.
type FTelSplit :: ModeCtx -> ModeCtx -> Type
data FTelSplit tailM mctxOut where
    MkFTelSplit :: foreach (outLoc :: ModeCtx) -> mctxOut :~: appendModeCtx outLoc tailM -> FTelSplit tailM mctxOut

-- | Every 'FTelKinds' started from @appendModeCtx accLoc tailM@ ends in @appendModeCtx outLoc tailM@.
fTelKindsSplit ::
    foreach (accLoc :: ModeCtx) (tailM :: ModeCtx) ->
    FTelKinds sig g mctx cbs (appendModeCtx accLoc tailM) mctxOut ->
    FTelSplit tailM mctxOut
fTelKindsSplit accLoc _ FTelNil = MkFTelSplit accLoc Refl
fTelKindsSplit accLoc tailM (FTelCons tbk _ _ _ rest) =
    case tbkStatus tbk of
        Is st -> fTelKindsSplit (st : accLoc) tailM rest

-- | Shared telescope stripping for 'FTyFixNat' and 'FTyFixNatR' (structural on @cbs@).
stripTelFix ::
    forall mctxOut.
    foreach
        (sig :: Sig)
        (gBase :: List Entry)
        (mctxBase :: ModeCtx)
        (w0 :: List Entry)
        (rB :: Ty)
        (w :: List Entry)
        (th :: Thin)
        (slBase1 :: List CloseItem)
        (slBase2 :: List CloseItem)
        (tailPre1 :: List CloseItem)
        (tailPre2 :: List CloseItem)
        (kOff :: Nat)
        (j :: Nat)
        (cbs :: List LamB)
        (gAcc :: List Entry)
        (mctxAcc :: ModeCtx)
        (pre1 :: List CloseItem)
        (pre2 :: List CloseItem)
        (u1 :: U)
        (u2 :: U)
        (caseBody :: Expr) ->
    ClosedU u1 ->
    ClosedU u2 ->
    CPModeOk sig gBase mctxBase w0 w th slBase1 slBase2 ->
    ClosingPair sig gBase w0 w th slBase1 slBase2 ->
    SameLenClose kOff tailPre1 ->
    SameLenClose kOff tailPre2 ->
    SameLenClose j pre1 ->
    SameLenClose j pre2 ->
    CPModeOk sig gAcc mctxAcc w0 w th (appendClose pre1 (appendClose tailPre1 slBase1)) (appendClose pre2 (appendClose tailPre2 slBase2)) ->
    ClosingPair sig gAcc w0 w th (appendClose pre1 (appendClose tailPre1 slBase1)) (appendClose pre2 (appendClose tailPre2 slBase2)) ->
    FTelKinds sig (appendCtx gBase w0) (appendModeCtx mctxBase (coerModeCtx w0)) cbs (appendModeCtx mctxAcc (coerModeCtx w0)) mctxOut ->
    ParNomStar sig u1 (actUThin th Zero (eraseCloseSub (appendClose pre1 (appendClose tailPre1 slBase1))) (eraseE (lamsE (telLift (addNat j kOff) cbs) caseBody))) ->
    ParNomStar sig u2 (actUThin th Zero (eraseCloseSub (appendClose pre2 (appendClose tailPre2 slBase2))) (eraseE (lamsE (telLift (addNat j kOff) cbs) caseBody))) ->
    ( foreach
        (wFin :: List Entry)
        (thFin :: Thin)
        (preFin1 :: List CloseItem)
        (preFin2 :: List CloseItem)
        (mctxOutLoc :: ModeCtx)
        (uFin1 :: U)
        (uFin2 :: U) ->
      mctxOut :~: appendModeCtx mctxOutLoc (coerModeCtx w0) ->
      WorldWk sig thFin w wFin ->
      ClosedU uFin1 ->
      ClosedU uFin2 ->
      SameLenClose (lamsLen j cbs) preFin1 ->
      SameLenClose (lamsLen j cbs) preFin2 ->
      CPModeOk
        sig
        (telCtx (telLift (addNat j kOff) cbs) gAcc)
        mctxOutLoc
        w0
        wFin
        (appendThin th thFin)
        (appendClose preFin1 (appendClose (shiftCloseSubThin thFin tailPre1) (shiftCloseSubThin thFin slBase1)))
        (appendClose preFin2 (appendClose (shiftCloseSubThin thFin tailPre2) (shiftCloseSubThin thFin slBase2))) ->
      ClosingPair
        sig
        (telCtx (telLift (addNat j kOff) cbs) gAcc)
        w0
        wFin
        (appendThin th thFin)
        (appendClose preFin1 (appendClose (shiftCloseSubThin thFin tailPre1) (shiftCloseSubThin thFin slBase1)))
        (appendClose preFin2 (appendClose (shiftCloseSubThin thFin tailPre2) (shiftCloseSubThin thFin slBase2))) ->
      ParNomStar
        sig
        uFin1
        (actUThin (appendThin th thFin) Zero (eraseCloseSub (appendClose preFin1 (appendClose (shiftCloseSubThin thFin tailPre1) (shiftCloseSubThin thFin slBase1)))) (eraseE caseBody)) ->
      ParNomStar
        sig
        uFin2
        (actUThin (appendThin th thFin) Zero (eraseCloseSub (appendClose preFin2 (appendClose (shiftCloseSubThin thFin tailPre2) (shiftCloseSubThin thFin slBase2)))) (eraseE caseBody)) ->
      SemRel sig wFin (shiftTyThin thFin (actTyThin th Zero slBase1 rB)) uFin1 uFin2
    ) ->
    SemRel sig w (actTyThin th Zero slBase1 (arrsTy cbs rB)) u1 u2
stripTelFix _ _ _ _ _ w th slBase1 slBase2 tailPre1 tailPre2 _ _ [] _ mctxAcc pre1 pre2 u1 u2 _ cu1 cu2 _ _ _ _ slc1 slc2 okAcc cpAcc FTelNil red1 red2 cont =
    case appendThinNilR th of
        Refl -> case shiftCloseSubThinNil slBase1 of
            Refl -> case shiftCloseSubThinNil slBase2 of
                Refl -> case shiftCloseSubThinNil tailPre1 of
                    Refl -> case shiftCloseSubThinNil tailPre2 of
                        Refl -> cont w [] pre1 pre2 mctxAcc u1 u2 Refl WWId cu1 cu2 slc1 slc2 okAcc cpAcc red1 red2
  where
    appendThinNilR :: foreach (th0 :: Thin) -> appendThin th0 [] :~: th0
    appendThinNilR [] = Refl
    appendThinNilR (_ : xs) = case appendThinNilR xs of Refl -> Refl
    shiftCloseSubThinNil :: foreach (sl0 :: List CloseItem) -> shiftCloseSubThin [] sl0 :~: sl0
    shiftCloseSubThinNil [] = Refl
    shiftCloseSubThinNil (MkCloseItem _ _ : xs) = case shiftCloseSubThinNil xs of Refl -> Refl
stripTelFix sig gBase mctxBase w0 rB w th slBase1 slBase2 tailPre1 tailPre2 kOff j (MkLamB tm mp a : bs) gAcc mctxAcc pre1 pre2 u1 u2 caseBody cu1 cu2 okBase cpBase slcTail1 slcTail2 slc1 slc2 okAcc cpAcc (FTelCons tbk _ fa nsA restTel) red1 red2 cont =
    let fw = closingPairWorld sig w0 cpBase
        cc = worldCoerCtx fw
        sub1Base = toIrrelCloseSub (closingPairLeft cpBase)
        sub2Base = toIrrelCloseSub (closingPairRight cpBase)
        a1 = actTyThin th Zero slBase1 a
        a2 = actTyThin th Zero slBase2 a
        hkA1 = closeSubKindType sig gBase w0 w th slBase1 a sub1Base (fHasKindToHasKind fa)
        hkA2 = closeSubKindType sig gBase w0 w th slBase2 a sub2Base (fHasKindToHasKind fa)
        eqA12 = lemmaKMasked sig gBase mctxBase w0 w th slBase1 slBase2 a cc sub1Base sub2Base (cpModeToJoinMask sig gBase mctxBase w0 w th slBase1 slBase2 okBase cpBase) fa
        nsA1 = isSizeTyActThin sig gBase w0 w th Zero slBase1 a sub1Base nsA
        nsA2 = isSizeTyActThin sig gBase w0 w th Zero slBase2 a sub2Base nsA
        shA = tyShape a1
        shRest = tyShape (actTyThin th Zero slBase1 (arrsTy bs rB))
        slAll1 = appendClose pre1 (appendClose tailPre1 slBase1)
        slAll2 = appendClose pre2 (appendClose tailPre2 slBase2)
     in case actUThinLam th Zero (eraseCloseSub slAll1) (eraseE (lamsE (telLift (Succ (addNat j kOff)) bs) caseBody)) of
            Refl -> case actUThinLam th Zero (eraseCloseSub slAll2) (eraseE (lamsE (telLift (Succ (addNat j kOff)) bs) caseBody)) of
                Refl ->
                    let rl1 = MkReachesLam (actUThin th (Succ Zero) (eraseCloseSub slAll1) (eraseE (lamsE (telLift (Succ (addNat j kOff)) bs) caseBody))) red1
                        rl2 = MkReachesLam (actUThin th (Succ Zero) (eraseCloseSub slAll2) (eraseE (lamsE (telLift (Succ (addNat j kOff)) bs) caseBody))) red2
                     in case actTyThinArrLifted th Zero slBase1 tm (TTm (EMatch Unmatchable)) mp a (arrsTy bs rB) of
                            Refl -> case actTyThinMatchFlag th Zero slBase1 Unmatchable of
                                Refl ->
                                    MkSemRel
                                        (ShArr tm ShLeaf (tyShape (actTyThin th Zero slBase1 mp)) shA shRest)
                                        Refl
                                        ( SRArr
                                            rl1
                                            rl2
                                            ( \w1 w2 ent ->
                                                case castTrick2 sig shA w a1 a2 w1 w2 fw Refl nsA1 nsA2 hkA1 hkA2 eqA12 ent of
                                                    MkCastTrickRes wExt thExt e1Cast e2Cast wwExt era1 era2 erTerm ->
                                                        let fwExt = worldWkTarget sig w fw wwExt
                                                            ccExt = worldCoerCtx fwExt
                                                            th' = appendThin th thExt
                                                            slBase1' = shiftCloseSubThin thExt slBase1
                                                            slBase2' = shiftCloseSubThin thExt slBase2
                                                            tailPre1' = shiftCloseSubThin thExt tailPre1
                                                            tailPre2' = shiftCloseSubThin thExt tailPre2
                                                            pre1' = shiftCloseSubThin thExt pre1
                                                            pre2' = shiftCloseSubThin thExt pre2
                                                            cpBase' = closingPairWk sig gBase w0 w wExt th thExt slBase1 slBase2 wwExt cpBase
                                                            okBase' = cpModeWk sig gBase mctxBase w0 w wExt th thExt slBase1 slBase2 wwExt okBase
                                                            cpAcc' = closingPairWk sig gAcc w0 w wExt th thExt slAll1 slAll2 wwExt cpAcc
                                                            okAcc' = cpModeWk sig gAcc mctxAcc w0 w wExt th thExt slAll1 slAll2 wwExt okAcc
                                                            slcTail1' = sameLenCloseShift thExt slcTail1
                                                            slcTail2' = sameLenCloseShift thExt slcTail2
                                                            slc1' = sameLenCloseShift thExt slc1
                                                            slc2' = sameLenCloseShift thExt slc2
                                                            cw1 :: ClosedU w1
                                                            cw1 = case era1 of
                                                                Refl -> case erTerm of
                                                                    ERelTerm _ _ _ _ _ _ _ _ de1 _ _ _ -> coerCtxClosedTy sig wExt e1Cast ccExt de1
                                                            cw2 :: ClosedU w2
                                                            cw2 = case era2 of
                                                                Refl -> case erTerm of
                                                                    ERelTerm _ _ _ _ _ _ _ _ _ de2 _ _ -> coerCtxClosedTy sig wExt e2Cast ccExt de2
                                                         in case liftThinNZero thExt of
                                                                Refl -> case shiftUThinClosed thExt u1 cu1 of
                                                                    Refl -> case shiftUThinClosed thExt u2 cu2 of
                                                                        Refl -> case actUThinWkErase th thExt Zero slAll1 (lamsE (telLift (addNat j kOff) (MkLamB tm mp a : bs)) caseBody) of
                                                                            Refl -> case actUThinWkErase th thExt Zero slAll2 (lamsE (telLift (addNat j kOff) (MkLamB tm mp a : bs)) caseBody) of
                                                                                Refl -> case actUThinLam th' Zero (eraseCloseSub (shiftCloseSubThin thExt slAll1)) (eraseE (lamsE (telLift (Succ (addNat j kOff)) bs) caseBody)) of
                                                                                    Refl -> case actUThinLam th' Zero (eraseCloseSub (shiftCloseSubThin thExt slAll2)) (eraseE (lamsE (telLift (Succ (addNat j kOff)) bs) caseBody)) of
                                                                                        Refl -> case era1 of
                                                                                            Refl -> case era2 of
                                                                                                Refl ->
                                                                                                    let red1Ext =
                                                                                                            starTrans
                                                                                                                (parNomStarAppLeft w1 (parNomStarShiftThin thExt u1 (actUThin th Zero (eraseCloseSub slAll1) (eraseE (lamsE (telLift (addNat j kOff) (MkLamB tm mp a : bs)) caseBody))) red1))
                                                                                                                (parNomStarBeta (actUThin th' (Succ Zero) (eraseCloseSub (shiftCloseSubThin thExt slAll1)) (eraseE (lamsE (telLift (Succ (addNat j kOff)) bs) caseBody))) w1)
                                                                                                        red2Ext =
                                                                                                            starTrans
                                                                                                                (parNomStarAppLeft w2 (parNomStarShiftThin thExt u2 (actUThin th Zero (eraseCloseSub slAll2) (eraseE (lamsE (telLift (addNat j kOff) (MkLamB tm mp a : bs)) caseBody))) red2))
                                                                                                                (parNomStarBeta (actUThin th' (Succ Zero) (eraseCloseSub (shiftCloseSubThin thExt slAll2)) (eraseE (lamsE (telLift (Succ (addNat j kOff)) bs) caseBody))) w2)
                                                                                                     in case shiftCloseSubThinAppend thExt pre1 (appendClose tailPre1 slBase1) of
                                                                                                            Refl -> case shiftCloseSubThinAppend thExt pre2 (appendClose tailPre2 slBase2) of
                                                                                                                Refl -> case shiftCloseSubThinAppend thExt tailPre1 slBase1 of
                                                                                                                    Refl -> case shiftCloseSubThinAppend thExt tailPre2 slBase2 of
                                                                                                                        Refl -> case appendCloseAssoc pre1' tailPre1' slBase1' of
                                                                                                                            Refl -> case appendCloseAssoc pre2' tailPre2' slBase2' of
                                                                                                                                Refl -> case actTyThinPreCancel th' (addNat j kOff) (appendClose pre1' tailPre1') slBase1' a (sameLenCloseAppend slc1' slcTail1') of
                                                                                                                                    Refl -> case actTyThinPreCancel th' (addNat j kOff) (appendClose pre2' tailPre2') slBase2' a (sameLenCloseAppend slc2' slcTail2') of
                                                                                                                                        Refl -> case actTyThinWk th thExt Zero slBase1 a of
                                                                                                                                            Refl -> case actTyThinWk th thExt Zero slBase2 a of
                                                                                                                                                Refl -> case actEntryThinTerm th' Zero (appendClose pre1' (appendClose tailPre1' slBase1')) (shiftTyN (addNat j kOff) a) of
                                                                                                                                                    Refl -> case actEntryThinTerm th' Zero (appendClose pre2' (appendClose tailPre2' slBase2')) (shiftTyN (addNat j kOff) a) of
                                                                                                                                                        Refl ->
                                                                                                                                                            let cpNext = CPCons (ETerm (shiftTyN (addNat j kOff) a)) cpAcc' erTerm
                                                                                                                                                             in case tbkStatus tbk of
                                                                                                                                                                    Is stB ->
                                                                                                                                                                        let okNext = mkCPModeFromTBK sig tm (shiftTyN (addNat j kOff) a) stB gAcc mctxAcc w0 wExt th' (appendClose pre1' (appendClose tailPre1' slBase1')) (appendClose pre2' (appendClose tailPre2' slBase2')) e1Cast e2Cast (tbkShiftN (addNat j kOff) tbk) erTerm okAcc'
                                                                                                                                                                            srInner =
                                                                                                                                                                                stripTelFix
                                                                                                                                                                                    @mctxOut
                                                                                                                                                                                    sig
                                                                                                                                                                                    gBase
                                                                                                                                                                                    mctxBase
                                                                                                                                                                                    w0
                                                                                                                                                                                    rB
                                                                                                                                                                                    wExt
                                                                                                                                                                                    th'
                                                                                                                                                                                    slBase1'
                                                                                                                                                                                    slBase2'
                                                                                                                                                                                    tailPre1'
                                                                                                                                                                                    tailPre2'
                                                                                                                                                                                    kOff
                                                                                                                                                                                    (Succ j)
                                                                                                                                                                                    bs
                                                                                                                                                                                    (ETerm (shiftTyN (addNat j kOff) a) : gAcc)
                                                                                                                                                                                    (stB : mctxAcc)
                                                                                                                                                                                    (MkCloseItem (RANom (CoRefl unitBody)) e1Cast : pre1')
                                                                                                                                                                                    (MkCloseItem (RANom (CoRefl unitBody)) e2Cast : pre2')
                                                                                                                                                                                    (UApp u1 w1)
                                                                                                                                                                                    (UApp u2 w2)
                                                                                                                                                                                    caseBody
                                                                                                                                                                                    (SUApp cu1 cw1)
                                                                                                                                                                                    (SUApp cu2 cw2)
                                                                                                                                                                                    okBase'
                                                                                                                                                                                    cpBase'
                                                                                                                                                                                    slcTail1'
                                                                                                                                                                                    slcTail2'
                                                                                                                                                                                    (SLCSucc slc1')
                                                                                                                                                                                    (SLCSucc slc2')
                                                                                                                                                                                    okNext
                                                                                                                                                                                    cpNext
                                                                                                                                                                                    restTel
                                                                                                                                                                                    red1Ext
                                                                                                                                                                                    red2Ext
                                                                                                                                                                                    ( \wFin thFin preFin1 preFin2 mctxOutLoc uFin1 uFin2 eqOut wwFin cuFin1 cuFin2 slcFin1 slcFin2 okFin cpFin redFin1 redFin2 ->
                                                                                                                                                                                        case appendThinAssocLocal th thExt thFin of
                                                                                                                                                                                            Refl -> case shiftCloseSubThinAppendThin thExt thFin slBase1 of
                                                                                                                                                                                                Refl -> case shiftCloseSubThinAppendThin thExt thFin slBase2 of
                                                                                                                                                                                                    Refl -> case shiftCloseSubThinAppendThin thExt thFin tailPre1 of
                                                                                                                                                                                                        Refl -> case shiftCloseSubThinAppendThin thExt thFin tailPre2 of
                                                                                                                                                                                                            Refl -> case shiftTyThinAppend thExt thFin (actTyThin th Zero slBase1 rB) of
                                                                                                                                                                                                                Refl -> case actTyThinWk th thExt Zero slBase1 rB of
                                                                                                                                                                                                                    Refl ->
                                                                                                                                                                                                                        cont
                                                                                                                                                                                                                            wFin
                                                                                                                                                                                                                            (appendThin thExt thFin)
                                                                                                                                                                                                                            preFin1
                                                                                                                                                                                                                            preFin2
                                                                                                                                                                                                                            mctxOutLoc
                                                                                                                                                                                                                            uFin1
                                                                                                                                                                                                                            uFin2
                                                                                                                                                                                                                            eqOut
                                                                                                                                                                                                                            (worldWkComp wwExt wwFin)
                                                                                                                                                                                                                            cuFin1
                                                                                                                                                                                                                            cuFin2
                                                                                                                                                                                                                            slcFin1
                                                                                                                                                                                                                            slcFin2
                                                                                                                                                                                                                            okFin
                                                                                                                                                                                                                            cpFin
                                                                                                                                                                                                                            redFin1
                                                                                                                                                                                                                            redFin2
                                                                                                                                                                                    )
                                                                                                                                                                         in case actTyThinWk th thExt Zero slBase1 (arrsTy bs rB) of
                                                                                                                                                                                Refl -> case semRelStrengthenWk sig w wExt thExt (actTyThin th Zero slBase1 (arrsTy bs rB)) (UApp u1 w1) (UApp u2 w2) fw wwExt srInner of
                                                                                                                                                                                    MkSemRel _ Refl srRes -> srRes
                                            )
                                        )
  where
    tbkShiftN :: foreach (n :: Nat) -> TermBinderKind sig0 tm0 a0 st0 -> TermBinderKind sig0 tm0 (shiftTyN n a0) st0
    tbkShiftN n (TBKLogGround decl) = case groundDeclIdxIs decl of
        Is d0 -> case shiftTyNConLocal n d0 of Refl -> TBKLogGround decl
    tbkShiftN n (TBKProgGround decl) = case groundDeclIdxIs decl of
        Is d0 -> case shiftTyNConLocal n d0 of Refl -> TBKProgGround decl
    tbkShiftN _ TBKProgOther = TBKProgOther
    shiftTyNConLocal :: foreach (n :: Nat) (d0 :: Nat) -> shiftTyN n (TCon d0) :~: TCon d0
    shiftTyNConLocal Zero _ = Refl
    shiftTyNConLocal (Succ n) d0 = case shiftTyNConLocal n d0 of Refl -> Refl
    appendThinAssocLocal :: foreach (a0 :: Thin) (b0 :: Thin) (c0 :: Thin) -> appendThin (appendThin a0 b0) c0 :~: appendThin a0 (appendThin b0 c0)
    appendThinAssocLocal [] _ _ = Refl
    appendThinAssocLocal (_ : xs) b0 c0 = case appendThinAssocLocal xs b0 c0 of Refl -> Refl
    shiftCloseSubThinAppendThin ::
        foreach (t1 :: Thin) (t2 :: Thin) (sl0 :: List CloseItem) ->
        shiftCloseSubThin t2 (shiftCloseSubThin t1 sl0) :~: shiftCloseSubThin (appendThin t1 t2) sl0
    shiftCloseSubThinAppendThin _ _ [] = Refl
    shiftCloseSubThinAppendThin t1 t2 (MkCloseItem k0 e0 : rest) =
        case shiftRArgThinAppend t1 t2 k0 of
            Refl -> case shiftEThinAppend t1 t2 e0 of
                Refl -> case shiftCloseSubThinAppendThin t1 t2 rest of Refl -> Refl

-- | Helper: @actTyThin th Zero (MkCloseItem k0 e0 : sl) t :~: instTm (actTyThin th (Succ Zero) sl t) e0@ for term/ret items.
actTyThinConsInstTm ::
    foreach (th :: Thin) (e0 :: Expr) (sl :: List CloseItem) (t :: Ty) ->
    actTyThin th Zero (MkCloseItem (RANom (CoRefl unitBody)) e0 : sl) t :~: instTm (actTyThin th (Succ Zero) sl t) e0
actTyThinConsInstTm _ _ _ _ = Refl

-- | Helper: @actTyThin th Zero (MkCloseItem (RANom co0) (ETy unitBody) : sl) t :~: instCo (actTyThin th (Succ Zero) sl t) co0@.
actTyThinConsInstCo ::
    foreach (th :: Thin) (co0 :: Co) (sl :: List CloseItem) (t :: Ty) ->
    actTyThin th Zero (MkCloseItem (RANom co0) (ETy unitBody) : sl) t :~: instCo (actTyThin th (Succ Zero) sl t) co0
actTyThinConsInstCo _ _ _ _ = Refl

-- | Helper: @natValue d n@ has a 'HasKind' derivation in any context for @TCon d@.
natDeclHasKind :: Lookup sig d (NatDecl m d) -> HasKind sig g (TCon d) KType
natDeclHasKind lk = KCon lk

{- | Helper: split a 'SameLenClose (Succ len) pre' into its leading @len@ items and its final element (at the tail).
Actually, in @fixNatLoop@, @pre@ starts as @[xItem]@ and @stripTelFix@ pushes @len@ items in front, so
@preFin = appendClose args [xItem]@? Wait: we only need the index @len@ of @xItem@ in @preFin@!
Let's track @SameLenClose k pre@ directly: @stripTelFix@ starts with @pre = []@ if we put @xItem@ into @slBase@!
Wait: in @FTyFixNat@, @cbs@ is lifted by @Succ Zero@ (1 shift past @x@), so keeping @pre1 = [xItem]@ puts @xItem@ at the tail of @preFin@.
Let's prove a tiny lookup lemma on @appendClose pre (x : sl)@ vs @SameLenClose (Succ n)@ by keeping @xItem@ SEPARATE!
-}

-- | Helper: @actUThin@ on @UVar len@ when @pre@ has length @len@ and @xItem@ follows immediately.
actUThinFixScrut ::
    foreach (th :: Thin) (len :: Nat) (pre :: List CloseItem) (xU :: U) (sl :: List CloseItem) ->
    SameLenClose len pre ->
    ClosedU xU ->
    actUThin th Zero (appendUs (eraseCloseSub pre) (xU : eraseCloseSub sl)) (UVar len) :~: xU
actUThinFixScrut th len pre xU sl slc cx =
    actUThinLookupClosed th len (eraseCloseSub pre) xU (eraseCloseSub sl) (sameLenCloseErase slc) cx

-- | Helper: @shiftRArgThin th (RANom (CoRefl unitBody)) :~: RANom (CoRefl unitBody)@.
shiftRArgUnitThinLocal :: foreach (th :: Thin) -> shiftRArgThin th (RANom (CoRefl unitBody)) :~: RANom (CoRefl unitBody)
shiftRArgUnitThinLocal [] = Refl
shiftRArgUnitThinLocal (_ : cs) = shiftRArgUnitThinLocal cs

-- | Helper: @shiftCloseItemThin th@ leaves a closed numeral item unchanged.
shiftCloseItemUnitNat1 ::
    foreach (th :: Thin) (d :: Nat) (n :: Nat) ->
    shiftCloseItemThin th (MkCloseItem (RANom (CoRefl unitBody)) (natValue d n))
        :~: MkCloseItem (RANom (CoRefl unitBody)) (natValue d n)
shiftCloseItemUnitNat1 th d n =
    case shiftRArgUnitThinLocal th of
        Refl -> case shiftEThinNatValue th d n of Refl -> Refl

-- | Helper: @shiftCloseSubThin th@ leaves a closed numeral item at the head unchanged.
shiftCloseItemUnitNat ::
    foreach (th :: Thin) (d :: Nat) (n :: Nat) (sl :: List CloseItem) ->
    shiftCloseSubThin th (MkCloseItem (RANom (CoRefl unitBody)) (natValue d n) : sl)
        :~: MkCloseItem (RANom (CoRefl unitBody)) (natValue d n) : shiftCloseSubThin th sl
shiftCloseItemUnitNat th d n _ =
    case shiftRArgUnitThinLocal th of
        Refl -> case shiftEThinNatValue th d n of Refl -> Refl

-- | Helper: @lamsLen (Succ k) cbs :~: Succ (lamsLen k cbs)@.
lamsLenSuccLeft :: foreach (k :: Nat) (cbs :: List LamB) -> lamsLen (Succ k) cbs :~: Succ (lamsLen k cbs)
lamsLenSuccLeft _ [] = Refl
lamsLenSuccLeft k (_ : bs) = lamsLenSuccLeft (Succ k) bs

-- | Helper: @SameLenClose k (appendClose pre [x])@ implies @k ~ Succ n@ via snoc; here we prove @SameLenClose (addNat n m) (appendClose xs ys)@.
sameLenCloseAppend :: SameLenClose n xs -> SameLenClose m ys -> SameLenClose (addNat n m) (appendClose xs ys)
sameLenCloseAppend SLCZero s2 = s2
sameLenCloseAppend (SLCSucc s1) s2 = SLCSucc (sameLenCloseAppend s1 s2)

-- | Helper: @addNat n Zero :~: n@.
addNatZeroR :: foreach (n :: Nat) -> addNat n Zero :~: n
addNatZeroR Zero = Refl
addNatZeroR (Succ n) = case addNatZeroR n of Refl -> Refl

-- | Helper: @addNat n (Succ m) :~: Succ (addNat n m)@.
addNatSuccR :: foreach (n :: Nat) (m :: Nat) -> addNat n (Succ m) :~: Succ (addNat n m)
addNatSuccR Zero _ = Refl
addNatSuccR (Succ n) m = case addNatSuccR n m of Refl -> Refl

-- | Helper: @lamsLen n cbs :~: addNat n (lamsLen Zero cbs)@ (actually @lamsLen (addNat n k) cbs@).
lamsLenAdd :: foreach (n :: Nat) (m :: Nat) (cbs :: List LamB) -> lamsLen (addNat n m) cbs :~: addNat (lamsLen n cbs) m
lamsLenAdd _ _ [] = Refl
lamsLenAdd n m (_ : bs) = lamsLenAdd (Succ n) m bs

-- | Peano recursor loop for 'FTyFixNat' (structural on @n :: Nat@, outside the mutual SCC of @T-sem@).
fixNatLoop ::
    forall m mctxTel stIh.
    foreach
        (sig :: Sig)
        (w0 :: List Entry)
        (g :: List Entry)
        (mctx :: ModeCtx)
        (d :: Nat)
        (a :: Ty)
        (tm :: TermMode)
        (mp :: Ty)
        (cbs :: List LamB)
        (rB :: Ty)
        (q :: Ty)
        (r :: Ty)
        (z :: Expr)
        (tm2 :: TermMode)
        (mp2 :: Ty)
        (a2 :: Ty)
        (s :: Expr)
        (mfA :: Ty)
        (mpA :: Ty)
        (w :: List Entry)
        (th :: Thin)
        (sl1 :: List CloseItem)
        (sl2 :: List CloseItem)
        (n :: Nat) ->
    Lookup sig d (NatDecl m d) ->
    HasType sig (appendCtx g w0) (natFixN d a tm mp (telLift (Succ Zero) cbs) q r z tm2 mp2 a2 s) (TArr tm mfA mpA TypeHeadLifted TypeHeadLifted (TCon d) (arrsTy cbs rB)) ->
    FTelKinds sig (appendCtx g w0) (appendModeCtx mctx (coerModeCtx w0)) cbs (modeOfGround tm : appendModeCtx mctx (coerModeCtx w0)) mctxTel ->
    TermBinderKind sig ModeP (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) stIh ->
    isSizeTy rB :~: False ->
    HasKind sig w (actTyThin th Zero sl1 (arrsTy cbs rB)) KType ->
    HasKind sig w (actTyThin th Zero sl2 (arrsTy cbs rB)) KType ->
    TyEq sig w (actTyThin th Zero sl1 (arrsTy cbs rB)) (actTyThin th Zero sl2 (arrsTy cbs rB)) ->
    CPModeOk sig g mctx w0 w th sl1 sl2 ->
    ClosingPair sig g w0 w th sl1 sl2 ->
    ( foreach
        (wZ :: List Entry)
        (thZ :: Thin)
        (slZ1 :: List CloseItem)
        (slZ2 :: List CloseItem)
        (mctxOutLoc :: ModeCtx) ->
      mctxTel :~: appendModeCtx mctxOutLoc (coerModeCtx w0) ->
      CPModeOk sig (telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g)) mctxOutLoc w0 wZ thZ slZ1 slZ2 ->
      ClosingPair sig (telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g)) w0 wZ thZ slZ1 slZ2 ->
      FundTermRes
        sig
        wZ
        (actTyThin thZ Zero slZ1 (shiftTyN (Succ (lamsLen Zero cbs)) rB))
        (actTyThin thZ Zero slZ2 (shiftTyN (Succ (lamsLen Zero cbs)) rB))
        (actUThin thZ Zero (eraseCloseSub slZ1) (eraseE z))
        (actUThin thZ Zero (eraseCloseSub slZ2) (eraseE z))
    ) ->
    ( foreach
        (wS :: List Entry)
        (thS :: Thin)
        (slS1 :: List CloseItem)
        (slS2 :: List CloseItem)
        (mctxOutLoc :: ModeCtx) ->
      mctxTel :~: appendModeCtx mctxOutLoc (coerModeCtx w0) ->
      CPModeOk
        sig
        (ETerm (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) : ETerm (TCon d) : telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g))
        (stIh : modeOfGround tm : mctxOutLoc)
        w0
        wS
        thS
        slS1
        slS2 ->
      ClosingPair
        sig
        (ETerm (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) : ETerm (TCon d) : telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g))
        w0
        wS
        thS
        slS1
        slS2 ->
      FundTermRes
        sig
        wS
        (actTyThin thS Zero slS1 (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB))
        (actTyThin thS Zero slS2 (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB))
        (actUThin thS Zero (eraseCloseSub slS1) (eraseE s))
        (actUThin thS Zero (eraseCloseSub slS2) (eraseE s))
    ) ->
    SemRel
        sig
        w
        (actTyThin th Zero sl1 (arrsTy cbs rB))
        (UApp (actUThin th Zero (eraseCloseSub sl1) (eraseE (natFixN d a tm mp (telLift (Succ Zero) cbs) q r z tm2 mp2 a2 s))) (eraseE (natValue d n)))
        (UApp (actUThin th Zero (eraseCloseSub sl2) (eraseE (natFixN d a tm mp (telLift (Succ Zero) cbs) q r z tm2 mp2 a2 s))) (eraseE (natValue d n)))
fixNatLoop sig w0 g mctx d a tm mp cbs rB q r z tm2 mp2 a2 s mfA mpA w th sl1 sl2 n lk dF ftel tbkIh nsRB hkArr1 hkArr2 eqArr ok cp zFn sFn =
    let fw = closingPairWorld sig w0 cp
        cc = worldCoerCtx fw
        decl = GroundNatDecl lk
        fixE = natFixN d a tm mp (telLift (Succ Zero) cbs) q r z tm2 mp2 a2 s
        df1 = closeSubTy sig g w0 w th sl1 fixE (closingPairLeft cp) dF
        df2 = closeSubTy sig g w0 w th sl2 fixE (closingPairRight cp) dF
        cf1 :: ClosedU (actUThin th Zero (eraseCloseSub sl1) (eraseE fixE))
        cf1 = case eraseActEThin th Zero sl1 fixE of Refl -> coerCtxClosedTy sig w (actEThin th Zero sl1 fixE) cc df1
        cf2 :: ClosedU (actUThin th Zero (eraseCloseSub sl2) (eraseE fixE))
        cf2 = case eraseActEThin th Zero sl2 fixE of Refl -> coerCtxClosedTy sig w (actEThin th Zero sl2 fixE) cc df2
        uF1 = actUThin th Zero (eraseCloseSub sl1) (eraseE fixE)
        uF2 = actUThin th Zero (eraseCloseSub sl2) (eraseE fixE)
        xE = natValue d n
        xU = eraseE xE
        cxU = natValueClosed d n
        hkD = natDeclHasKind lk :: HasKind sig w (TCon d) KType
        dx = groundValueInWorld sig w d xE fw decl (NatValue n)
        erX = ERelTerm (TCon d) (TCon d) xE xE Refl Refl hkD hkD dx dx (tyEqRefl sig w (TCon d)) (MkSemRel (ShCon d) Refl (SRGround (GroundSettlement xE decl (NatValue n) StarRefl StarRefl)))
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
        unrollFix ::
            foreach (us :: List U) ->
            ParNomStar
                sig
                (UApp (actUThin th Zero us (eraseE fixE)) xU)
                (actUThin th Zero (xU : us) (eraseE (lamsE bsL unfoldedCase)))
        unrollFix us =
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
                            Refl ->
                                starTrans
                                    (parNomStarAppLeft xU (parNomStarUnroll (actUThin th (Succ Zero) us lamBody)))
                                    (parNomStarBeta (actUThin th (Succ Zero) us (eraseE (lamsE bsL unfoldedCase))) xU)
     in case actEntryThinTerm th Zero sl1 (TCon d) of
            Refl -> case actEntryThinTerm th Zero sl2 (TCon d) of
                Refl -> case actTyThinCon th Zero sl1 d of
                    Refl -> case actTyThinCon th Zero sl2 d of
                        Refl ->
                            let cpX = CPCons (ETerm (TCon d)) cp erX
                                okX = CPModeGroundTerm decl Refl ok
                             in stripTelFix
                                    @mctxTel
                                    sig
                                    g
                                    mctx
                                    w0
                                    rB
                                    w
                                    th
                                    sl1
                                    sl2
                                    [MkCloseItem (RANom (CoRefl unitBody)) (natValue d n)]
                                    [MkCloseItem (RANom (CoRefl unitBody)) (natValue d n)]
                                    (Succ Zero)
                                    Zero
                                    cbs
                                    (ETerm (TCon d) : g)
                                    (modeOfGround tm : mctx)
                                    []
                                    []
                                    (UApp uF1 xU)
                                    (UApp uF2 xU)
                                    unfoldedCase
                                    (SUApp cf1 cxU)
                                    (SUApp cf2 cxU)
                                    ok
                                    cp
                                    (SLCSucc SLCZero)
                                    (SLCSucc SLCZero)
                                    SLCZero
                                    SLCZero
                                    okX
                                    cpX
                                    ftel
                                    (unrollFix (eraseCloseSub sl1))
                                    (unrollFix (eraseCloseSub sl2))
                                    ( \wFin thFin preFin1 preFin2 mctxOutLoc uFin1 uFin2 eqOut wwFin _ _ slcFin1 slcFin2 okFin cpFin redFin1 redFin2 ->
                                        let fwFin = worldWkTarget sig w fw wwFin
                                            thAll = appendThin th thFin
                                         in case shiftCloseItemUnitNat1 thFin d n of
                                                Refl -> case liftThinNZero thFin of
                                                    Refl -> case n of
                                                        Zero ->
                                                            case zFn
                                                                wFin
                                                                thAll
                                                                (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1))
                                                                (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2))
                                                                mctxOutLoc
                                                                eqOut
                                                                okFin
                                                                cpFin of
                                                                MkFundTermRes _ _ _ srZ ->
                                                                    case actUThinCase thAll Zero (eraseCloseSub (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1))) (UVar lenN) [eraseE z, eraseE (ELam tm2 (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) mp2) (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) a2) (substE Zero (termRepl (EApp (shiftEN (Succ (Succ lenN)) fixE) (EVar Zero))) s))] of
                                                                        Refl -> case actUThinCase thAll Zero (eraseCloseSub (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2))) (UVar lenN) [eraseE z, eraseE (ELam tm2 (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) mp2) (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) a2) (substE Zero (termRepl (EApp (shiftEN (Succ (Succ lenN)) fixE) (EVar Zero))) s))] of
                                                                            Refl -> case eraseCloseSubAppend preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1) of
                                                                                Refl -> case eraseCloseSubAppend preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2) of
                                                                                    Refl -> case actUThinFixScrut thAll lenN preFin1 (UCon (Succ d) Zero []) (shiftCloseSubThin thFin sl1) slcFin1 cxU of
                                                                                        Refl -> case actUThinFixScrut thAll lenN preFin2 (UCon (Succ d) Zero []) (shiftCloseSubThin thFin sl2) slcFin2 cxU of
                                                                                            Refl ->
                                                                                                let redZ1 = starTrans redFin1 (parNomStarCaseNullary (Succ d) Zero (actUsThin thAll Zero (eraseCloseSub (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1))) [eraseE z, eraseE (ELam tm2 (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) mp2) (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) a2) (substE Zero (termRepl (EApp (shiftEN (Succ (Succ lenN)) fixE) (EVar Zero))) s))]) StarRefl)
                                                                                                    redZ2 = starTrans redFin2 (parNomStarCaseNullary (Succ d) Zero (actUsThin thAll Zero (eraseCloseSub (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2))) [eraseE z, eraseE (ELam tm2 (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) mp2) (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) a2) (substE Zero (termRepl (EApp (shiftEN (Succ (Succ lenN)) fixE) (EVar Zero))) s))]) StarRefl)
                                                                                                 in case appendCloseAssoc preFin1 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero)] (shiftCloseSubThin thFin sl1) of
                                                                                                        Refl -> case actTyThinShiftN thAll (Succ lenN) (appendClose preFin1 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero)]) (shiftCloseSubThin thFin sl1) rB (sameLenCloseSnoc (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero)) slcFin1) of
                                                                                                            Refl -> case actTyThinWk th thFin Zero sl1 rB of
                                                                                                                Refl -> semRelExpandBoth sig wFin (shiftTyThin thFin (actTyThin th Zero sl1 rB)) uFin1 (actUThin thAll Zero (eraseCloseSub (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1))) (eraseE z)) uFin2 (actUThin thAll Zero (eraseCloseSub (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2))) (eraseE z)) redZ1 redZ2 srZ
                                                        Succ predN ->
                                                            let ihSR0 = fixNatLoop @m @mctxTel @stIh sig w0 g mctx d a tm mp cbs rB q r z tm2 mp2 a2 s mfA mpA w th sl1 sl2 predN lk dF ftel tbkIh nsRB hkArr1 hkArr2 eqArr ok cp zFn sFn
                                                                ihSR = semRelWk sig w wFin thFin (actTyThin th Zero sl1 (arrsTy cbs rB)) (UApp uF1 (eraseE (natValue d predN))) (UApp uF2 (eraseE (natValue d predN))) fw wwFin ihSR0
                                                                predE = natValue d predN
                                                                predU = eraseE predE
                                                                hkDFin = natDeclHasKind lk :: HasKind sig wFin (TCon d) KType
                                                                dPred = groundValueInWorld sig wFin d predE fwFin decl (NatValue predN)
                                                                erPred = ERelTerm (TCon d) (TCon d) predE predE Refl Refl hkDFin hkDFin dPred dPred (tyEqRefl sig wFin (TCon d)) (MkSemRel (ShCon d) Refl (SRGround (GroundSettlement predE decl (NatValue predN) StarRefl StarRefl)))
                                                                wkFin = worldWkToCoerWk wwFin
                                                                df1Fin = coerWkTy sig w (actEThin th Zero sl1 fixE) wkFin df1
                                                                df2Fin = coerWkTy sig w (actEThin th Zero sl2 fixE) wkFin df2
                                                                ihE1 = EApp (shiftEThin thFin (actEThin th Zero sl1 fixE)) predE
                                                                ihE2 = EApp (shiftEThin thFin (actEThin th Zero sl2 fixE)) predE
                                                                hkArr1Fin = coerWkKindType sig w (actTyThin th Zero sl1 (arrsTy cbs rB)) thFin wkFin hkArr1
                                                                hkArr2Fin = coerWkKindType sig w (actTyThin th Zero sl2 (arrsTy cbs rB)) thFin wkFin hkArr2
                                                                eqArrFin = tyEqWk sig w wFin thFin (actTyThin th Zero sl1 (arrsTy cbs rB)) (actTyThin th Zero sl2 (arrsTy cbs rB)) cc wkFin eqArr
                                                                sStepBody = substE Zero (termRepl (EApp (shiftEN (Succ (Succ lenN)) fixE) (EVar Zero))) s
                                                                redSucc ::
                                                                    foreach (sl0 :: List CloseItem) (pre0 :: List CloseItem) (u0 :: U) (uF0 :: U) (ihE0 :: Expr) ->
                                                                    SameLenClose lenN pre0 ->
                                                                    ClosedU uF0 ->
                                                                    uF0 :~: actUThin th Zero (eraseCloseSub sl0) (eraseE fixE) ->
                                                                    eraseE ihE0 :~: UApp uF0 predU ->
                                                                    ParNomStar sig u0 (actUThin thAll Zero (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE unfoldedCase)) ->
                                                                    ParNomStar sig u0 (actUThin thAll Zero (eraseCloseSub (MkCloseItem (RANom (CoRefl unitBody)) ihE0 : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE s))
                                                                redSucc sl0 pre0 u0 uF0 ihE0 slc0 cuF0 eqUF eqIh redU =
                                                                    let altsU = [eraseE z, ULam (eraseE sStepBody)]
                                                                     in case actUThinCase thAll Zero (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (UVar lenN) altsU of
                                                                            Refl -> case eraseCloseSubAppend pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0) of
                                                                                Refl -> case actUThinFixScrut thAll lenN pre0 (UCon (Succ d) (Succ Zero) [predU]) (shiftCloseSubThin thFin sl0) slc0 cxU of
                                                                                    Refl -> case actUThinLam thAll Zero (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE sStepBody) of
                                                                                        Refl -> case eraseSubstE Zero (RANom (CoRefl unitBody)) (EApp (shiftEN (Succ (Succ lenN)) fixE) (EVar Zero)) s of
                                                                                            Refl -> case actUThinSubstZero thAll Zero (predU : eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (UApp (eraseE (shiftEN (Succ (Succ lenN)) fixE)) (UVar Zero)) (eraseE s) of
                                                                                                Refl -> case actUThinApp thAll Zero (predU : eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE (shiftEN (Succ (Succ lenN)) fixE)) (UVar Zero) of
                                                                                                    Refl -> case eraseShiftEN (Succ (Succ lenN)) fixE of
                                                                                                        Refl -> case appendCloseAssoc pre0 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))] (shiftCloseSubThin thFin sl0) of
                                                                                                            Refl -> case eraseCloseSubAppend (appendClose pre0 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))]) (shiftCloseSubThin thFin sl0) of
                                                                                                                Refl -> case actUThinShiftUN thAll (Succ (Succ lenN)) (predU : eraseCloseSub (appendClose pre0 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))])) (eraseCloseSub (shiftCloseSubThin thFin sl0)) (eraseE fixE) (SLUSucc (sameLenCloseErase (sameLenCloseSnoc (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))) slc0))) of
                                                                                                                    Refl -> case actUThinWkErase th thFin Zero sl0 fixE of
                                                                                                                        Refl -> case eqUF of
                                                                                                                            Refl -> case shiftUThinClosed thFin uF0 cuF0 of
                                                                                                                                Refl -> case actUThinShiftVarZero thAll Zero (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) of
                                                                                                                                    Refl -> case eqIh of
                                                                                                                                        Refl ->
                                                                                                                                            starTrans
                                                                                                                                                redU
                                                                                                                                                ( starTrans
                                                                                                                                                    (parNomStarCaseUnary (Succ d) (Succ Zero) predU (actUsThin thAll Zero (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) altsU) StarRefl)
                                                                                                                                                    (parNomStarBeta @sig (actUThin thAll (Succ Zero) (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE sStepBody)) predU)
                                                                                                                                                )
                                                             in case actTyThinArrLifted th Zero sl1 tm mfA mpA (TCon d) (arrsTy cbs rB) of
                                                                    Refl -> case actTyThinArrLifted th Zero sl2 tm mfA mpA (TCon d) (arrsTy cbs rB) of
                                                                        Refl -> case shiftTyThinArrLocal thFin tm (actTyThin th Zero sl1 mfA) (actTyThin th Zero sl1 mpA) (TCon d) (actTyThin th Zero sl1 (arrsTy cbs rB)) of
                                                                            Refl -> case shiftTyThinArrLocal thFin tm (actTyThin th Zero sl2 mfA) (actTyThin th Zero sl2 mpA) (TCon d) (actTyThin th Zero sl2 (arrsTy cbs rB)) of
                                                                                Refl -> case shiftTyThinConLocal thFin d of
                                                                                    Refl -> case eraseActEThin th Zero sl1 fixE of
                                                                                        Refl -> case eraseActEThin th Zero sl2 fixE of
                                                                                            Refl -> case eraseShiftEThinClosed thFin (actEThin th Zero sl1 fixE) cf1 of
                                                                                                Refl -> case eraseShiftEThinClosed thFin (actEThin th Zero sl2 fixE) cf2 of
                                                                                                    Refl -> case actEntryThinTerm thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) (TCon d) of
                                                                                                        Refl -> case actEntryThinTerm thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) (TCon d) of
                                                                                                            Refl -> case actTyThinCon thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) d of
                                                                                                                Refl -> case actTyThinCon thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) d of
                                                                                                                    Refl ->
                                                                                                                        let dIh1 = TyApp df1Fin dPred
                                                                                                                            dIh2 = TyApp df2Fin dPred
                                                                                                                            erIh =
                                                                                                                                ERelTerm
                                                                                                                                    (shiftTyThin thFin (actTyThin th Zero sl1 (arrsTy cbs rB)))
                                                                                                                                    (shiftTyThin thFin (actTyThin th Zero sl2 (arrsTy cbs rB)))
                                                                                                                                    ihE1
                                                                                                                                    ihE2
                                                                                                                                    (semRelNotSize (shiftTyThin thFin (actTyThin th Zero sl1 (arrsTy cbs rB))) ihSR)
                                                                                                                                    (tyEqNotSize (shiftTyThin thFin (actTyThin th Zero sl1 (arrsTy cbs rB))) (shiftTyThin thFin (actTyThin th Zero sl2 (arrsTy cbs rB))) eqArrFin ihSR)
                                                                                                                                    hkArr1Fin
                                                                                                                                    hkArr2Fin
                                                                                                                                    dIh1
                                                                                                                                    dIh2
                                                                                                                                    eqArrFin
                                                                                                                                    ihSR
                                                                                                                            cpPred = CPCons (ETerm (TCon d)) cpFin erPred
                                                                                                                         in case appendCloseAssoc preFin1 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))] (shiftCloseSubThin thFin sl1) of
                                                                                                                                Refl -> case appendCloseAssoc preFin2 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))] (shiftCloseSubThin thFin sl2) of
                                                                                                                                    Refl -> case actTyThinShiftN thAll (Succ (Succ lenN)) (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))]) (shiftCloseSubThin thFin sl1) (arrsTy cbs rB) (SLCSucc (sameLenCloseSnoc (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))) slcFin1)) of
                                                                                                                                        Refl -> case actTyThinShiftN thAll (Succ (Succ lenN)) (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin2 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))]) (shiftCloseSubThin thFin sl2) (arrsTy cbs rB) (SLCSucc (sameLenCloseSnoc (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))) slcFin2)) of
                                                                                                                                            Refl -> case actTyThinWk th thFin Zero sl1 (arrsTy cbs rB) of
                                                                                                                                                Refl -> case actTyThinWk th thFin Zero sl2 (arrsTy cbs rB) of
                                                                                                                                                    Refl -> case actEntryThinTerm thAll Zero (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) (shiftTyN (Succ (Succ lenN)) (arrsTy cbs rB)) of
                                                                                                                                                        Refl -> case actEntryThinTerm thAll Zero (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) (shiftTyN (Succ (Succ lenN)) (arrsTy cbs rB)) of
                                                                                                                                                            Refl ->
                                                                                                                                                                let cpIh = CPCons (ETerm (shiftTyN (Succ (Succ lenN)) (arrsTy cbs rB))) cpPred erIh
                                                                                                                                                                 in case tbkStatus tbkIh of
                                                                                                                                                                        Is stIhVal ->
                                                                                                                                                                            let okIh = mkCPModeFromTBK sig ModeP (shiftTyN (Succ (Succ lenN)) (arrsTy cbs rB)) stIhVal (ETerm (TCon d) : telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g)) (modeOfGround tm : mctxOutLoc) w0 wFin thAll (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) ihE1 ihE2 tbkIh erIh (CPModeGroundTerm decl Refl okFin)
                                                                                                                                                                                redS1 = redSucc sl1 preFin1 uFin1 uF1 ihE1 slcFin1 cf1 Refl Refl redFin1
                                                                                                                                                                                redS2 = redSucc sl2 preFin2 uFin2 uF2 ihE2 slcFin2 cf2 Refl Refl redFin2
                                                                                                                                                                             in case sFn
                                                                                                                                                                                    wFin
                                                                                                                                                                                    thAll
                                                                                                                                                                                    (MkCloseItem (RANom (CoRefl unitBody)) ihE1 : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1))
                                                                                                                                                                                    (MkCloseItem (RANom (CoRefl unitBody)) ihE2 : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2))
                                                                                                                                                                                    mctxOutLoc
                                                                                                                                                                                    eqOut
                                                                                                                                                                                    okIh
                                                                                                                                                                                    cpIh of
                                                                                                                                                                                    MkFundTermRes _ _ _ srS ->
                                                                                                                                                                                        case actTyThinShiftN thAll (Succ (Succ (Succ lenN))) (MkCloseItem (RANom (CoRefl unitBody)) ihE1 : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))]) (shiftCloseSubThin thFin sl1) rB (SLCSucc (SLCSucc (sameLenCloseSnoc (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))) slcFin1))) of
                                                                                                                                                                                            Refl -> case actTyThinWk th thFin Zero sl1 rB of
                                                                                                                                                                                                Refl ->
                                                                                                                                                                                                    semRelExpandBoth
                                                                                                                                                                                                        sig
                                                                                                                                                                                                        wFin
                                                                                                                                                                                                        (shiftTyThin thFin (actTyThin th Zero sl1 rB))
                                                                                                                                                                                                        uFin1
                                                                                                                                                                                                        (actUThin thAll Zero (eraseCloseSub (MkCloseItem (RANom (CoRefl unitBody)) ihE1 : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1))) (eraseE s))
                                                                                                                                                                                                        uFin2
                                                                                                                                                                                                        (actUThin thAll Zero (eraseCloseSub (MkCloseItem (RANom (CoRefl unitBody)) ihE2 : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2))) (eraseE s))
                                                                                                                                                                                                        redS1
                                                                                                                                                                                                        redS2
                                                                                                                                                                                                        srS
                                    )
  where
    shiftTyThinArrLocal ::
        foreach (th0 :: Thin) (tm0 :: TermMode) (mf0 :: Ty) (mp0 :: Ty) (a0 :: Ty) (b0 :: Ty) ->
        shiftTyThin th0 (TArr tm0 mf0 mp0 TypeHeadLifted TypeHeadLifted a0 b0) :~: TArr tm0 (shiftTyThin th0 mf0) (shiftTyThin th0 mp0) TypeHeadLifted TypeHeadLifted (shiftTyThin th0 a0) (shiftTyThin th0 b0)
    shiftTyThinArrLocal [] _ _ _ _ _ = Refl
    shiftTyThinArrLocal (c0 : cs) tm0 mf0 mp0 a0 b0 = shiftTyThinArrLocal cs tm0 (shiftTy c0 mf0) (shiftTy c0 mp0) (shiftTy c0 a0) (shiftTy c0 b0)
    shiftTyThinConLocal :: foreach (th0 :: Thin) (d0 :: Nat) -> shiftTyThin th0 (TCon d0) :~: TCon d0
    shiftTyThinConLocal [] _ = Refl
    shiftTyThinConLocal (_ : cs) d0 = shiftTyThinConLocal cs d0

-- | Peano recursor loop for 'FTyFixNatR' (structural on @n :: Nat@, outside the mutual SCC of @T-sem@).
fixNatRLoop ::
    forall m mctxTel stIh.
    foreach
        (sig :: Sig)
        (w0 :: List Entry)
        (g :: List Entry)
        (mctx :: ModeCtx)
        (d :: Nat)
        (a :: Ty)
        (tm :: TermMode)
        (vis :: RetVis)
        (mp :: Ty)
        (cbs :: List LamB)
        (rB :: Ty)
        (q :: Ty)
        (i :: Ty)
        (co :: Co)
        (r :: Ty)
        (z :: Expr)
        (tm2 :: TermMode)
        (vis2 :: RetVis)
        (mp2 :: Ty)
        (a2 :: Ty)
        (s :: Expr)
        (mpA :: Ty)
        (w :: List Entry)
        (th :: Thin)
        (sl1 :: List CloseItem)
        (sl2 :: List CloseItem)
        (n :: Nat) ->
    Lookup sig d (NatDecl m d) ->
    HasType sig (appendCtx g w0) (natFixR d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s) (TPi tm vis mpA (TCon d) (arrsTy cbs rB)) ->
    FTelKinds sig (ERet (TCon d) : appendCtx g w0) (modeOfGround tm : appendModeCtx mctx (coerModeCtx w0)) cbs (modeOfGround tm : appendModeCtx mctx (coerModeCtx w0)) mctxTel ->
    TermBinderKind sig ModeP (RetIhTy (lamsLen Zero cbs) (arrsTy cbs rB)) stIh ->
    isSizeTy rB :~: False ->
    FHasKind sig (appendCtx g w0) (appendModeCtx mctx (coerModeCtx w0)) (TPi tm vis mpA (TCon d) (arrsTy cbs rB)) KType ->
    FHasKind sig (telCtx (telLift Zero cbs) (ERet (TCon d) : appendCtx g w0)) mctxTel i (KVal (TCon d)) ->
    FCoHas sig (telCtx (telLift Zero cbs) (ERet (TCon d) : appendCtx g w0)) mctxTel co i (TVar (lamsLen Zero cbs)) ->
    CPModeOk sig g mctx w0 w th sl1 sl2 ->
    ClosingPair sig g w0 w th sl1 sl2 ->
    ( foreach
        (wC :: List Entry)
        (thC :: Thin)
        (slC1 :: List CloseItem)
        (slC2 :: List CloseItem)
        (mctxOutLoc :: ModeCtx) ->
      mctxTel :~: appendModeCtx mctxOutLoc (coerModeCtx w0) ->
      CPModeOk sig (telCtx (telLift Zero cbs) (ERet (TCon d) : g)) mctxOutLoc w0 wC thC slC1 slC2 ->
      ClosingPair sig (telCtx (telLift Zero cbs) (ERet (TCon d) : g)) w0 wC thC slC1 slC2 ->
      TyEq sig wC (actTyThin thC Zero slC1 i) (actTyThin thC Zero slC1 (TVar (lamsLen Zero cbs)))
    ) ->
    ( foreach
        (wZ :: List Entry)
        (thZ :: Thin)
        (slZ1 :: List CloseItem)
        (slZ2 :: List CloseItem)
        (mctxOutLoc :: ModeCtx) ->
      mctxTel :~: appendModeCtx mctxOutLoc (coerModeCtx w0) ->
      CPModeOk sig (RetZeroCtx d cbs i g) (VSCoer : mctxOutLoc) w0 wZ thZ slZ1 slZ2 ->
      ClosingPair sig (RetZeroCtx d cbs i g) w0 wZ thZ slZ1 slZ2 ->
      FundTermRes
        sig
        wZ
        (actTyThin thZ Zero slZ1 (shiftTyN (Succ (lamsLen Zero cbs)) rB))
        (actTyThin thZ Zero slZ2 (shiftTyN (Succ (lamsLen Zero cbs)) rB))
        (actUThin thZ Zero (eraseCloseSub slZ1) (eraseE z))
        (actUThin thZ Zero (eraseCloseSub slZ2) (eraseE z))
    ) ->
    ( foreach
        (wS :: List Entry)
        (thS :: Thin)
        (slS1 :: List CloseItem)
        (slS2 :: List CloseItem)
        (mctxOutLoc :: ModeCtx) ->
      mctxTel :~: appendModeCtx mctxOutLoc (coerModeCtx w0) ->
      CPModeOk sig (RetSuccCtx d cbs i rB g) (stIh : VSCoer : modeOfGround tm : mctxOutLoc) w0 wS thS slS1 slS2 ->
      ClosingPair sig (RetSuccCtx d cbs i rB g) w0 wS thS slS1 slS2 ->
      FundTermRes
        sig
        wS
        (actTyThin thS Zero slS1 (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB))
        (actTyThin thS Zero slS2 (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB))
        (actUThin thS Zero (eraseCloseSub slS1) (eraseE s))
        (actUThin thS Zero (eraseCloseSub slS2) (eraseE s))
    ) ->
    SemRel
        sig
        w
        (instTm (actTyThin th (Succ Zero) sl1 (arrsTy cbs rB)) (natValue d n))
        (UApp (actUThin th Zero (eraseCloseSub sl1) (eraseE (natFixR d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s))) (eraseE (natValue d n)))
        (UApp (actUThin th Zero (eraseCloseSub sl2) (eraseE (natFixR d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s))) (eraseE (natValue d n)))
fixNatRLoop sig w0 g mctx d a tm vis mp cbs rB q i co r z tm2 vis2 mp2 a2 s mpA w th sl1 sl2 n lk dF ftel tbkIh nsRB hkPi fi fco ok cp coFn zFn sFn =
    let fw = closingPairWorld sig w0 cp
        cc = worldCoerCtx fw
        decl = GroundNatDecl lk
        fixE = natFixR d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s
        df1 = closeSubTy sig g w0 w th sl1 fixE (closingPairLeft cp) dF
        df2 = closeSubTy sig g w0 w th sl2 fixE (closingPairRight cp) dF
        cf1 :: ClosedU (actUThin th Zero (eraseCloseSub sl1) (eraseE fixE))
        cf1 = case eraseActEThin th Zero sl1 fixE of Refl -> coerCtxClosedTy sig w (actEThin th Zero sl1 fixE) cc df1
        cf2 :: ClosedU (actUThin th Zero (eraseCloseSub sl2) (eraseE fixE))
        cf2 = case eraseActEThin th Zero sl2 fixE of Refl -> coerCtxClosedTy sig w (actEThin th Zero sl2 fixE) cc df2
        uF1 = actUThin th Zero (eraseCloseSub sl1) (eraseE fixE)
        uF2 = actUThin th Zero (eraseCloseSub sl2) (eraseE fixE)
        xE = natValue d n
        xU = eraseE xE
        cxU = natValueClosed d n
        hkD = natDeclHasKind lk :: HasKind sig w (TCon d) KType
        dx = groundValueInWorld sig w d xE fw decl (NatValue n)
        erX = ERelRet (TCon d) (TCon d) xE xE Refl Refl hkD hkD dx dx (tyEqRefl sig w (TCon d)) (MkSemRel (ShCon d) Refl (SRGround (GroundSettlement xE decl (NatValue n) StarRefl StarRefl)))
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
        unrollFix ::
            foreach (us :: List U) ->
            ParNomStar
                sig
                (UApp (actUThin th Zero us (eraseE fixE)) xU)
                (actUThin th Zero (xU : us) (eraseE (lamsE bsL unfoldedCase)))
        unrollFix us =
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
                            Refl ->
                                starTrans
                                    (parNomStarAppLeft xU (parNomStarUnroll (actUThin th (Succ Zero) us lamBody)))
                                    (parNomStarBeta (actUThin th (Succ Zero) us (eraseE (lamsE bsL unfoldedCase))) xU)
     in case actEntryThinRet th Zero sl1 (TCon d) of
            Refl -> case actEntryThinRet th Zero sl2 (TCon d) of
                Refl -> case actTyThinCon th Zero sl1 d of
                    Refl -> case actTyThinCon th Zero sl2 d of
                        Refl -> case actTyThinConsInstTm th xE sl1 (arrsTy cbs rB) of
                            Refl ->
                                let cpX = CPCons (ERet (TCon d)) cp erX
                                    okX = CPModeGroundRet decl Refl ok
                                 in stripTelFix
                                        @mctxTel
                                        sig
                                        (ERet (TCon d) : g)
                                        (modeOfGround tm : mctx)
                                        w0
                                        rB
                                        w
                                        th
                                        (MkCloseItem (RANom (CoRefl unitBody)) (natValue d n) : sl1)
                                        (MkCloseItem (RANom (CoRefl unitBody)) (natValue d n) : sl2)
                                        []
                                        []
                                        Zero
                                        Zero
                                        cbs
                                        (ERet (TCon d) : g)
                                        (modeOfGround tm : mctx)
                                        []
                                        []
                                        (UApp uF1 xU)
                                        (UApp uF2 xU)
                                        unfoldedCase
                                        (SUApp cf1 cxU)
                                        (SUApp cf2 cxU)
                                        okX
                                        cpX
                                        SLCZero
                                        SLCZero
                                        SLCZero
                                        SLCZero
                                        okX
                                        cpX
                                        ftel
                                        (unrollFix (eraseCloseSub sl1))
                                        (unrollFix (eraseCloseSub sl2))
                                        ( \wFin thFin preFin1 preFin2 mctxOutLoc uFin1 uFin2 eqOut wwFin _ _ slcFin1 slcFin2 okFin cpFin redFin1 redFin2 ->
                                            let fwFin = worldWkTarget sig w fw wwFin
                                                ccFin = worldCoerCtx fwFin
                                                thAll = appendThin th thFin
                                                gTel = telCtx bsL (ERet (TCon d) : g)
                                             in case shiftCloseItemUnitNat1 thFin d n of
                                                    Refl -> case liftThinNZero thFin of
                                                        Refl -> case telCtxAppend bsL (ERet (TCon d) : g) w0 of
                                                            Refl -> case eqOut of
                                                                Refl -> case n of
                                                                    Zero ->
                                                                        case closedKindActThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) (CKTy CTCon) of
                                                                            Refl -> case closedKindActThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) (CKTy CTCon) of
                                                                                Refl -> case actTyThinLookupNat thAll lenN preFin1 d Zero (shiftCloseSubThin thFin sl1) slcFin1 of
                                                                                    Refl -> case actTyThinLookupNat thAll lenN preFin2 d Zero (shiftCloseSubThin thFin sl2) slcFin2 of
                                                                                        Refl ->
                                                                                            let subFin1 = toIrrelCloseSub (closingPairLeft cpFin)
                                                                                                subFin2 = toIrrelCloseSub (closingPairRight cpFin)
                                                                                                hki1 = closeSubKind sig gTel w0 wFin thAll (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) i subFin1 (fHasKindToHasKind fi)
                                                                                                hki2 = closeSubKind sig gTel w0 wFin thAll (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) i subFin2 (fHasKindToHasKind fi)
                                                                                                dc1 = closeSubCo sig gTel w0 wFin thAll (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) co (closingPairLeft cpFin) (fCoHasToCoHas fco)
                                                                                                dc2 = closeSubCo sig gTel w0 wFin thAll (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) co (closingPairRight cpFin) (fCoHasToCoHas fco)
                                                                                                eqI12 = lemmaKMasked sig gTel mctxOutLoc w0 wFin thAll (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) i ccFin subFin1 subFin2 (cpModeToJoinMask sig gTel mctxOutLoc w0 wFin thAll (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) okFin cpFin) fi
                                                                                                eqICo1 = coFn wFin thAll (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) mctxOutLoc Refl okFin cpFin
                                                                                                hkZero = reflectKind sig wFin (natValue d Zero) (groundValueInCoer sig wFin d (natValue d Zero) ccFin decl (NatValue Zero)) (liftedResult (KCon lk))
                                                                                                erCo =
                                                                                                    ERelCoer
                                                                                                        (actTyThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) i)
                                                                                                        (TPro d Zero [] [])
                                                                                                        (actTyThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) i)
                                                                                                        (TPro d Zero [] [])
                                                                                                        (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) co)
                                                                                                        (actCoThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) co)
                                                                                                        hki1
                                                                                                        hkZero
                                                                                                        hki2
                                                                                                        hkZero
                                                                                                        dc1
                                                                                                        dc2
                                                                                                        eqI12
                                                                                                        (tyEqRefl sig wFin (TPro d Zero [] []))
                                                                                                        eqICo1
                                                                                                altsU = [ULam (eraseE z), ULam (ULam (eraseE (substE Zero (termRepl (EApp (shiftEN (Succ (Succ (Succ lenN))) fixE) (EVar (Succ Zero)))) s)))]
                                                                                             in case actEntryThinCoer thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) i (TPro d Zero [] []) of
                                                                                                    Refl -> case actEntryThinCoer thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) i (TPro d Zero [] []) of
                                                                                                        Refl -> case actTyThinProNil thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) d Zero of
                                                                                                            Refl -> case actTyThinProNil thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) d Zero of
                                                                                                                Refl ->
                                                                                                                    let cpZ = CPCons (ECoer i (TPro d Zero [] [])) cpFin erCo
                                                                                                                     in case actUThinCaseR thAll Zero (eraseCloseSub (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1))) (UVar lenN) altsU of
                                                                                                                            Refl -> case actUThinCaseR thAll Zero (eraseCloseSub (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2))) (UVar lenN) altsU of
                                                                                                                                Refl -> case eraseCloseSubAppend preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1) of
                                                                                                                                    Refl -> case eraseCloseSubAppend preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2) of
                                                                                                                                        Refl -> case actUThinFixScrut thAll lenN preFin1 (UCon (Succ d) Zero []) (shiftCloseSubThin thFin sl1) slcFin1 cxU of
                                                                                                                                            Refl -> case actUThinFixScrut thAll lenN preFin2 (UCon (Succ d) Zero []) (shiftCloseSubThin thFin sl2) slcFin2 cxU of
                                                                                                                                                Refl -> case actUThinLam thAll Zero (eraseCloseSub (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1))) (eraseE z) of
                                                                                                                                                    Refl -> case actUThinLam thAll Zero (eraseCloseSub (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2))) (eraseE z) of
                                                                                                                                                        Refl ->
                                                                                                                                                            let redZ1 =
                                                                                                                                                                    starTrans
                                                                                                                                                                        redFin1
                                                                                                                                                                        ( starTrans
                                                                                                                                                                            (parNomStarCaseRNullary (Succ d) Zero (actUsThin thAll Zero (eraseCloseSub (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1))) altsU) StarRefl)
                                                                                                                                                                            (parNomStarBeta @sig (actUThin thAll (Succ Zero) (eraseCloseSub (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1))) (eraseE z)) UBulletU)
                                                                                                                                                                        )
                                                                                                                                                                redZ2 =
                                                                                                                                                                    starTrans
                                                                                                                                                                        redFin2
                                                                                                                                                                        ( starTrans
                                                                                                                                                                            (parNomStarCaseRNullary (Succ d) Zero (actUsThin thAll Zero (eraseCloseSub (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2))) altsU) StarRefl)
                                                                                                                                                                            (parNomStarBeta @sig (actUThin thAll (Succ Zero) (eraseCloseSub (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2))) (eraseE z)) UBulletU)
                                                                                                                                                                        )
                                                                                                                                                             in case zFn
                                                                                                                                                                    wFin
                                                                                                                                                                    thAll
                                                                                                                                                                    (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) co)) (ETy unitBody) : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1))
                                                                                                                                                                    (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) co)) (ETy unitBody) : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2))
                                                                                                                                                                    mctxOutLoc
                                                                                                                                                                    Refl
                                                                                                                                                                    (CPModeCoer okFin)
                                                                                                                                                                    cpZ of
                                                                                                                                                                    MkFundTermRes _ _ _ srZ ->
                                                                                                                                                                        case actTyThinShiftN thAll (Succ lenN) (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) co)) (ETy unitBody) : preFin1) (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1) rB (SLCSucc slcFin1) of
                                                                                                                                                                            Refl -> case actTyThinWk th thFin Zero (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : sl1) rB of
                                                                                                                                                                                Refl ->
                                                                                                                                                                                    semRelExpandBoth
                                                                                                                                                                                        sig
                                                                                                                                                                                        wFin
                                                                                                                                                                                        (shiftTyThin thFin (actTyThin th Zero (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : sl1) rB))
                                                                                                                                                                                        uFin1
                                                                                                                                                                                        (actUThin thAll Zero (eraseCloseSub (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) co)) (ETy unitBody) : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1))) (eraseE z))
                                                                                                                                                                                        uFin2
                                                                                                                                                                                        (actUThin thAll Zero (eraseCloseSub (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) co)) (ETy unitBody) : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2))) (eraseE z))
                                                                                                                                                                                        redZ1
                                                                                                                                                                                        redZ2
                                                                                                                                                                                        srZ
                                                                    Succ predN ->
                                                                        case closedKindActThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) (CKTy CTCon) of
                                                                            Refl -> case closedKindActThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) (CKTy CTCon) of
                                                                                Refl -> case actTyThinLookupNat thAll lenN preFin1 d (Succ predN) (shiftCloseSubThin thFin sl1) slcFin1 of
                                                                                    Refl -> case actTyThinLookupNat thAll lenN preFin2 d (Succ predN) (shiftCloseSubThin thFin sl2) slcFin2 of
                                                                                        Refl ->
                                                                                            let predE = natValue d predN
                                                                                                predU = eraseE predE
                                                                                             in let subFin1 = toIrrelCloseSub (closingPairLeft cpFin)
                                                                                                    subFin2 = toIrrelCloseSub (closingPairRight cpFin)
                                                                                                    hki1 = closeSubKind sig gTel w0 wFin thAll (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) i subFin1 (fHasKindToHasKind fi)
                                                                                                    hki2 = closeSubKind sig gTel w0 wFin thAll (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) i subFin2 (fHasKindToHasKind fi)
                                                                                                    dc1 = closeSubCo sig gTel w0 wFin thAll (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) co (closingPairLeft cpFin) (fCoHasToCoHas fco)
                                                                                                    dc2 = closeSubCo sig gTel w0 wFin thAll (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) co (closingPairRight cpFin) (fCoHasToCoHas fco)
                                                                                                    eqI12 = lemmaKMasked sig gTel mctxOutLoc w0 wFin thAll (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) i ccFin subFin1 subFin2 (cpModeToJoinMask sig gTel mctxOutLoc w0 wFin thAll (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) okFin cpFin) fi
                                                                                                    eqICo1 = coFn wFin thAll (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) mctxOutLoc Refl okFin cpFin
                                                                                                    ihSR0 = fixNatRLoop @m @mctxTel @stIh sig w0 g mctx d a tm vis mp cbs rB q i co r z tm2 vis2 mp2 a2 s mpA w th sl1 sl2 predN lk dF ftel tbkIh nsRB hkPi fi fco ok cp coFn zFn sFn
                                                                                                    ihSR = semRelWk sig w wFin thFin (instTm (actTyThin th (Succ Zero) sl1 (arrsTy cbs rB)) (natValue d predN)) (UApp uF1 (eraseE (natValue d predN))) (UApp uF2 (eraseE (natValue d predN))) fw wwFin ihSR0
                                                                                                    hkDFin = natDeclHasKind lk :: HasKind sig wFin (TCon d) KType
                                                                                                    dPred = groundValueInWorld sig wFin d predE fwFin decl (NatValue predN)
                                                                                                    erPred = ERelRet (TCon d) (TCon d) predE predE Refl Refl hkDFin hkDFin dPred dPred (tyEqRefl sig wFin (TCon d)) (MkSemRel (ShCon d) Refl (SRGround (GroundSettlement predE decl (NatValue predN) StarRefl StarRefl)))
                                                                                                    hkSucc = reflectKind sig wFin (natValue d (Succ predN)) (groundValueInCoer sig wFin d (natValue d (Succ predN)) ccFin decl (NatValue (Succ predN))) (liftedResult (KCon lk))
                                                                                                    erCo =
                                                                                                        ERelCoer
                                                                                                            (actTyThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) i)
                                                                                                            (TPro d (Succ Zero) [] [reflect predE])
                                                                                                            (actTyThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) i)
                                                                                                            (TPro d (Succ Zero) [] [reflect predE])
                                                                                                            (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) co)
                                                                                                            (actCoThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) co)
                                                                                                            hki1
                                                                                                            hkSucc
                                                                                                            hki2
                                                                                                            hkSucc
                                                                                                            dc1
                                                                                                            dc2
                                                                                                            eqI12
                                                                                                            (tyEqRefl sig wFin (TPro d (Succ Zero) [] [reflect predE]))
                                                                                                            eqICo1
                                                                                                    wkFin = worldWkToCoerWk wwFin
                                                                                                    df1Fin = coerWkTy sig w (actEThin th Zero sl1 fixE) wkFin df1
                                                                                                    df2Fin = coerWkTy sig w (actEThin th Zero sl2 fixE) wkFin df2
                                                                                                    ihE1 = EApp (shiftEThin thFin (actEThin th Zero sl1 fixE)) predE
                                                                                                    ihE2 = EApp (shiftEThin thFin (actEThin th Zero sl2 fixE)) predE
                                                                                                    ihTy1 = shiftTyThin thFin (instTm (actTyThin th (Succ Zero) sl1 (arrsTy cbs rB)) predE)
                                                                                                    ihTy2 = shiftTyThin thFin (instTm (actTyThin th (Succ Zero) sl2 (arrsTy cbs rB)) predE)
                                                                                                    sub1Base = toIrrelCloseSub (closingPairLeft cp)
                                                                                                    sub2Base = toIrrelCloseSub (closingPairRight cp)
                                                                                                    retIhTerm = shiftTy Zero (instTm (shiftIhTy (Succ (Succ lenN)) (arrsTy cbs rB)) (EVar Zero))
                                                                                                    retIhCancel ::
                                                                                                        foreach (sl0 :: List CloseItem) (pre0 :: List CloseItem) (coItem0 :: CloseItem) ->
                                                                                                        SameLenClose lenN pre0 ->
                                                                                                        actTyThin thAll Zero (coItem0 : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0)) retIhTerm
                                                                                                            :~: shiftTyThin thFin (instTm (actTyThin th (Succ Zero) sl0 (arrsTy cbs rB)) predE)
                                                                                                    retIhCancel sl0 pre0 coItem0 slc0 =
                                                                                                        case actTyThinConsShiftLocal thAll coItem0 (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0)) (instTm (shiftIhTy (Succ (Succ lenN)) (arrsTy cbs rB)) (EVar Zero)) of
                                                                                                            Refl -> case actTyThinInstTm thAll (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0)) (shiftIhTy (Succ (Succ lenN)) (arrsTy cbs rB)) (EVar Zero) of
                                                                                                                Refl -> case actEThinConsVarZeroLocal thAll predE (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0)) of
                                                                                                                    Refl -> case appendCloseAssoc pre0 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))] (shiftCloseSubThin thFin sl0) of
                                                                                                                        Refl -> case actTyThinShiftIhTy thAll (Succ (Succ lenN)) (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose pre0 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))]) (shiftCloseSubThin thFin sl0) (arrsTy cbs rB) (SLCSucc (sameLenCloseSnoc (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))) slc0)) of
                                                                                                                            Refl -> case actTyThinWk th thFin (Succ Zero) sl0 (arrsTy cbs rB) of
                                                                                                                                Refl -> case liftThinNSucc Zero thFin of
                                                                                                                                    Refl -> case shiftTyThinInstTm thFin (actTyThin th (Succ Zero) sl0 (arrsTy cbs rB)) predE of
                                                                                                                                        Refl -> case shiftEThinNatValue thFin d predN of Refl -> Refl
                                                                                                    sStepBody = substE Zero (termRepl (EApp (shiftEN (Succ (Succ (Succ lenN))) fixE) (EVar (Succ Zero)))) s
                                                                                                    redSucc ::
                                                                                                        foreach (sl0 :: List CloseItem) (pre0 :: List CloseItem) (coItem0 :: CloseItem) (u0 :: U) (uF0 :: U) (ihE0 :: Expr) ->
                                                                                                        SameLenClose lenN pre0 ->
                                                                                                        ClosedU uF0 ->
                                                                                                        uF0 :~: actUThin th Zero (eraseCloseSub sl0) (eraseE fixE) ->
                                                                                                        eraseE ihE0 :~: UApp uF0 predU ->
                                                                                                        eraseCloseSub [coItem0] :~: [UBulletU] ->
                                                                                                        ParNomStar sig u0 (actUThin thAll Zero (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE unfoldedCase)) ->
                                                                                                        ParNomStar sig u0 (actUThin thAll Zero (eraseCloseSub (MkCloseItem (RANom (CoRefl unitBody)) ihE0 : coItem0 : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE s))
                                                                                                    redSucc sl0 pre0 coItem0 u0 uF0 ihE0 slc0 cuF0 eqUF eqIh eqCoU redU =
                                                                                                        let altsU = [ULam (eraseE z), ULam (ULam (eraseE sStepBody))]
                                                                                                         in case eqCoU of
                                                                                                                Refl -> case actUThinCaseR thAll Zero (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (UVar lenN) altsU of
                                                                                                                    Refl -> case eraseCloseSubAppend pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0) of
                                                                                                                        Refl -> case actUThinFixScrut thAll lenN pre0 (UCon (Succ d) (Succ Zero) [predU]) (shiftCloseSubThin thFin sl0) slc0 cxU of
                                                                                                                            Refl -> case actUThinLam thAll Zero (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (ULam (eraseE sStepBody)) of
                                                                                                                                Refl -> case actUThinLam thAll (Succ Zero) (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE sStepBody) of
                                                                                                                                    Refl -> case actUThinLam thAll Zero (predU : eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE sStepBody) of
                                                                                                                                        Refl -> case eraseSubstE Zero (RANom (CoRefl unitBody)) (EApp (shiftEN (Succ (Succ (Succ lenN))) fixE) (EVar (Succ Zero))) s of
                                                                                                                                            Refl -> case actUThinSubstZero thAll Zero (UBulletU : predU : eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (UApp (eraseE (shiftEN (Succ (Succ (Succ lenN))) fixE)) (UVar (Succ Zero))) (eraseE s) of
                                                                                                                                                Refl -> case actUThinApp thAll Zero (UBulletU : predU : eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE (shiftEN (Succ (Succ (Succ lenN))) fixE)) (UVar (Succ Zero)) of
                                                                                                                                                    Refl -> case eraseShiftEN (Succ (Succ (Succ lenN))) fixE of
                                                                                                                                                        Refl -> case appendCloseAssoc pre0 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))] (shiftCloseSubThin thFin sl0) of
                                                                                                                                                            Refl -> case eraseCloseSubAppend (appendClose pre0 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))]) (shiftCloseSubThin thFin sl0) of
                                                                                                                                                                Refl -> case actUThinShiftUN thAll (Succ (Succ (Succ lenN))) (UBulletU : predU : eraseCloseSub (appendClose pre0 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))])) (eraseCloseSub (shiftCloseSubThin thFin sl0)) (eraseE fixE) (SLUSucc (SLUSucc (sameLenCloseErase (sameLenCloseSnoc (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))) slc0)))) of
                                                                                                                                                                    Refl -> case actUThinWkErase th thFin Zero sl0 fixE of
                                                                                                                                                                        Refl -> case eqUF of
                                                                                                                                                                            Refl -> case shiftUThinClosed thFin uF0 cuF0 of
                                                                                                                                                                                Refl -> case actUThinConsShift thAll UBulletU (predU : eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (UVar Zero) of
                                                                                                                                                                                    Refl -> case actUThinShiftVarZero thAll Zero (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) of
                                                                                                                                                                                        Refl -> case eqIh of
                                                                                                                                                                                            Refl ->
                                                                                                                                                                                                starTrans
                                                                                                                                                                                                    redU
                                                                                                                                                                                                    ( starTrans
                                                                                                                                                                                                        (parNomStarCaseRUnary (Succ d) (Succ Zero) predU (actUsThin thAll Zero (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) altsU) StarRefl)
                                                                                                                                                                                                        ( starTrans
                                                                                                                                                                                                            (parNomStarAppLeft UBulletU (parNomStarBeta @sig (ULam (actUThin thAll (Succ (Succ Zero)) (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE sStepBody))) predU))
                                                                                                                                                                                                            (parNomStarBeta @sig (actUThin thAll (Succ Zero) (predU : eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE sStepBody)) UBulletU)
                                                                                                                                                                                                        )
                                                                                                                                                                                                    )
                                                                                                 in case hkPi of
                                                                                                        FKPi _ _ _ _ fbPi ->
                                                                                                            case actEntryThinRet thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) (TCon d) of
                                                                                                                Refl -> case actEntryThinRet thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) (TCon d) of
                                                                                                                    Refl -> case actTyThinCon thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) d of
                                                                                                                        Refl -> case actTyThinCon thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) d of
                                                                                                                            Refl -> case actEntryThinCoer thAll Zero (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) (shiftTy Zero i) (TPro d (Succ Zero) [] [TVar Zero]) of
                                                                                                                                Refl -> case actEntryThinCoer thAll Zero (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) (shiftTy Zero i) (TPro d (Succ Zero) [] [TVar Zero]) of
                                                                                                                                    Refl -> case actTyThinConsShiftLocal thAll (MkCloseItem (RANom (CoRefl unitBody)) predE) (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) i of
                                                                                                                                        Refl -> case actTyThinConsShiftLocal thAll (MkCloseItem (RANom (CoRefl unitBody)) predE) (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) i of
                                                                                                                                            Refl -> case actTyThinProOne thAll Zero (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) d (Succ Zero) (TVar Zero) of
                                                                                                                                                Refl -> case actTyThinProOne thAll Zero (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) d (Succ Zero) (TVar Zero) of
                                                                                                                                                    Refl -> case actTyThinLookupNat thAll Zero [] d predN (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) SLCZero of
                                                                                                                                                        Refl -> case actTyThinLookupNat thAll Zero [] d predN (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) SLCZero of
                                                                                                                                                            Refl -> case actTyThinPi th Zero sl1 tm vis mpA (TCon d) (arrsTy cbs rB) of
                                                                                                                                                                Refl -> case actTyThinPi th Zero sl2 tm vis mpA (TCon d) (arrsTy cbs rB) of
                                                                                                                                                                    Refl -> case shiftTyThinPiLocal thFin tm vis (actTyThin th Zero sl1 mpA) (TCon d) (actTyThin th (Succ Zero) sl1 (arrsTy cbs rB)) of
                                                                                                                                                                        Refl -> case shiftTyThinPiLocal thFin tm vis (actTyThin th Zero sl2 mpA) (TCon d) (actTyThin th (Succ Zero) sl2 (arrsTy cbs rB)) of
                                                                                                                                                                            Refl -> case shiftTyThinConLocal thFin d of
                                                                                                                                                                                Refl -> case shiftTyThinInstTm thFin (actTyThin th (Succ Zero) sl1 (arrsTy cbs rB)) predE of
                                                                                                                                                                                    Refl -> case shiftTyThinInstTm thFin (actTyThin th (Succ Zero) sl2 (arrsTy cbs rB)) predE of
                                                                                                                                                                                        Refl -> case shiftEThinNatValue thFin d predN of
                                                                                                                                                                                            Refl -> case actTyThinConsInstTm th predE sl1 (arrsTy cbs rB) of
                                                                                                                                                                                                Refl -> case actTyThinConsInstTm th predE sl2 (arrsTy cbs rB) of
                                                                                                                                                                                                    Refl -> case eraseActEThin th Zero sl1 fixE of
                                                                                                                                                                                                        Refl -> case eraseActEThin th Zero sl2 fixE of
                                                                                                                                                                                                            Refl -> case eraseShiftEThinClosed thFin (actEThin th Zero sl1 fixE) cf1 of
                                                                                                                                                                                                                Refl -> case eraseShiftEThinClosed thFin (actEThin th Zero sl2 fixE) cf2 of
                                                                                                                                                                                                                    Refl -> case rdepModeOfGround tm of
                                                                                                                                                                                                                        Refl ->
                                                                                                                                                                                                                            let cpPred = CPCons (ERet (TCon d)) cpFin erPred
                                                                                                                                                                                                                                cpCo = CPCons (ECoer (shiftTy Zero i) (TPro d (Succ Zero) [] [TVar Zero])) cpPred erCo
                                                                                                                                                                                                                                dIh1 = TyAppR df1Fin dPred
                                                                                                                                                                                                                                dIh2 = TyAppR df2Fin dPred
                                                                                                                                                                                                                                subPred1 = CSCons (Is (ERet (TCon d))) sub1Base (CHRet (Is predE) Refl (toIrrel (groundValueInWorld sig w d predE fw decl (NatValue predN))))
                                                                                                                                                                                                                                subPred2 = CSCons (Is (ERet (TCon d))) sub2Base (CHRet (Is predE) Refl (toIrrel (groundValueInWorld sig w d predE fw decl (NatValue predN))))
                                                                                                                                                                                                                                hkPred1 = coerWkKindType sig w (instTm (actTyThin th (Succ Zero) sl1 (arrsTy cbs rB)) predE) thFin wkFin (closeSubKindType sig (ERet (TCon d) : g) w0 w th (MkCloseItem (RANom (CoRefl unitBody)) predE : sl1) (arrsTy cbs rB) subPred1 (fHasKindToHasKind fbPi))
                                                                                                                                                                                                                                hkPred2 = coerWkKindType sig w (instTm (actTyThin th (Succ Zero) sl2 (arrsTy cbs rB)) predE) thFin wkFin (closeSubKindType sig (ERet (TCon d) : g) w0 w th (MkCloseItem (RANom (CoRefl unitBody)) predE : sl2) (arrsTy cbs rB) subPred2 (fHasKindToHasKind fbPi))
                                                                                                                                                                                                                                jPred = JAMTrue joinNomRefl (cpModeToJoinMask sig g mctx w0 w th sl1 sl2 ok cp)
                                                                                                                                                                                                                                eqPred12 = tyEqWk sig w wFin thFin (instTm (actTyThin th (Succ Zero) sl1 (arrsTy cbs rB)) predE) (instTm (actTyThin th (Succ Zero) sl2 (arrsTy cbs rB)) predE) cc wkFin (lemmaKMasked sig (ERet (TCon d) : g) (modeOfGround tm : mctx) w0 w th (MkCloseItem (RANom (CoRefl unitBody)) predE : sl1) (MkCloseItem (RANom (CoRefl unitBody)) predE : sl2) (arrsTy cbs rB) cc subPred1 subPred2 jPred fbPi)
                                                                                                                                                                                                                                erIh =
                                                                                                                                                                                                                                    ERelTerm
                                                                                                                                                                                                                                        ihTy1
                                                                                                                                                                                                                                        ihTy2
                                                                                                                                                                                                                                        ihE1
                                                                                                                                                                                                                                        ihE2
                                                                                                                                                                                                                                        (semRelNotSize ihTy1 ihSR)
                                                                                                                                                                                                                                        (tyEqNotSize ihTy1 ihTy2 eqPred12 ihSR)
                                                                                                                                                                                                                                        hkPred1
                                                                                                                                                                                                                                        hkPred2
                                                                                                                                                                                                                                        dIh1
                                                                                                                                                                                                                                        dIh2
                                                                                                                                                                                                                                        eqPred12
                                                                                                                                                                                                                                        ihSR
                                                                                                                                                                                                                             in case retIhCancel sl1 preFin1 (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) co)) (ETy unitBody)) slcFin1 of
                                                                                                                                                                                                                                    Refl -> case retIhCancel sl2 preFin2 (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) co)) (ETy unitBody)) slcFin2 of
                                                                                                                                                                                                                                        Refl -> case actEntryThinTerm thAll Zero (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) co)) (ETy unitBody) : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) retIhTerm of
                                                                                                                                                                                                                                            Refl -> case actEntryThinTerm thAll Zero (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) co)) (ETy unitBody) : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) retIhTerm of
                                                                                                                                                                                                                                                Refl ->
                                                                                                                                                                                                                                                    let cpIh = CPCons (ETerm retIhTerm) cpCo erIh
                                                                                                                                                                                                                                                     in case tbkStatus tbkIh of
                                                                                                                                                                                                                                                            Is stIhVal ->
                                                                                                                                                                                                                                                                let okIh = mkCPModeFromTBK sig ModeP retIhTerm stIhVal (ECoer (shiftTy Zero i) (TPro d (Succ Zero) [] [TVar Zero]) : ERet (TCon d) : telCtx (telLift Zero cbs) (ERet (TCon d) : g)) (VSCoer : modeOfGround tm : mctxOutLoc) w0 wFin thAll (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) co)) (ETy unitBody) : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) co)) (ETy unitBody) : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) ihE1 ihE2 tbkIh erIh (CPModeCoer (CPModeGroundRet decl Refl okFin))
                                                                                                                                                                                                                                                                    redS1 = redSucc sl1 preFin1 (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) co)) (ETy unitBody)) uFin1 uF1 ihE1 slcFin1 cf1 Refl Refl Refl redFin1
                                                                                                                                                                                                                                                                    redS2 = redSucc sl2 preFin2 (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) co)) (ETy unitBody)) uFin2 uF2 ihE2 slcFin2 cf2 Refl Refl Refl redFin2
                                                                                                                                                                                                                                                                 in case sFn
                                                                                                                                                                                                                                                                        wFin
                                                                                                                                                                                                                                                                        thAll
                                                                                                                                                                                                                                                                        (MkCloseItem (RANom (CoRefl unitBody)) ihE1 : MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) co)) (ETy unitBody) : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1))
                                                                                                                                                                                                                                                                        (MkCloseItem (RANom (CoRefl unitBody)) ihE2 : MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) co)) (ETy unitBody) : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2))
                                                                                                                                                                                                                                                                        mctxOutLoc
                                                                                                                                                                                                                                                                        Refl
                                                                                                                                                                                                                                                                        okIh
                                                                                                                                                                                                                                                                        cpIh of
                                                                                                                                                                                                                                                                        MkFundTermRes _ _ _ srS ->
                                                                                                                                                                                                                                                                            case actTyThinShiftN thAll (Succ (Succ (Succ lenN))) (MkCloseItem (RANom (CoRefl unitBody)) ihE1 : MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) co)) (ETy unitBody) : MkCloseItem (RANom (CoRefl unitBody)) predE : preFin1) (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1) rB (SLCSucc (SLCSucc (SLCSucc slcFin1))) of
                                                                                                                                                                                                                                                                                Refl -> case actTyThinWk th thFin Zero (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : sl1) rB of
                                                                                                                                                                                                                                                                                    Refl ->
                                                                                                                                                                                                                                                                                        semRelExpandBoth
                                                                                                                                                                                                                                                                                            sig
                                                                                                                                                                                                                                                                                            wFin
                                                                                                                                                                                                                                                                                            (shiftTyThin thFin (actTyThin th Zero (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : sl1) rB))
                                                                                                                                                                                                                                                                                            uFin1
                                                                                                                                                                                                                                                                                            (actUThin thAll Zero (eraseCloseSub (MkCloseItem (RANom (CoRefl unitBody)) ihE1 : MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) co)) (ETy unitBody) : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1))) (eraseE s))
                                                                                                                                                                                                                                                                                            uFin2
                                                                                                                                                                                                                                                                                            (actUThin thAll Zero (eraseCloseSub (MkCloseItem (RANom (CoRefl unitBody)) ihE2 : MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) co)) (ETy unitBody) : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2))) (eraseE s))
                                                                                                                                                                                                                                                                                            redS1
                                                                                                                                                                                                                                                                                            redS2
                                                                                                                                                                                                                                                                                            srS
                                        )
  where
    shiftTyThinPiLocal :: foreach (th0 :: Thin) (tm0 :: TermMode) (vis0 :: RetVis) (mp0 :: Ty) (a0 :: Ty) (b0 :: Ty) -> shiftTyThin th0 (TPi tm0 vis0 mp0 a0 b0) :~: TPi tm0 vis0 (shiftTyThin th0 mp0) (shiftTyThin th0 a0) (shiftTyThin (liftThin th0) b0)
    shiftTyThinPiLocal [] _ _ _ _ _ = Refl
    shiftTyThinPiLocal (c0 : cs) tm0 vis0 mp0 a0 b0 = shiftTyThinPiLocal cs tm0 vis0 (shiftTy c0 mp0) (shiftTy c0 a0) (shiftTy (Succ c0) b0)
    shiftTyThinConLocal :: foreach (th0 :: Thin) (d0 :: Nat) -> shiftTyThin th0 (TCon d0) :~: TCon d0
    shiftTyThinConLocal [] _ = Refl
    shiftTyThinConLocal (_ : cs) d0 = shiftTyThinConLocal cs d0
    actEThinConsVarZeroLocal :: foreach (th0 :: Thin) (e0 :: Expr) (sl0 :: List CloseItem) -> actEThin th0 Zero (MkCloseItem (RANom (CoRefl unitBody)) e0 : sl0) (EVar Zero) :~: e0
    actEThinConsVarZeroLocal th0 _ sl0 = case actEThinVarZeroLocal th0 Zero sl0 of Refl -> Refl
    actEThinVarZeroLocal :: foreach (th0 :: Thin) (c0 :: Nat) (sl0 :: List CloseItem) -> actEThin th0 (Succ c0) sl0 (EVar Zero) :~: EVar Zero
    actEThinVarZeroLocal th0 c0 [] = go c0 th0
      where
        go :: foreach (c1 :: Nat) (th1 :: Thin) -> shiftEThin (liftThinN (Succ c1) th1) (EVar Zero) :~: EVar Zero
        go _ [] = Refl
        go c1 (k : ks) = case liftThinNConsTop (Succ c1) k ks of Refl -> go c1 ks
    actEThinVarZeroLocal th0 c0 (_ : rest) = case actEThinVarZeroLocal th0 (Succ c0) rest of Refl -> Refl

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

-- | Helper: build @HasKind sig w (TCon d) KType@ from a 'GroundDecl'.
groundDeclKindLocal :: GroundDecl sig dom d -> HasKind sig w (TCon d) KType
groundDeclKindLocal (GroundNatDecl lk) = KCon lk
groundDeclKindLocal (GroundBoolDecl lk) = KCon lk
groundDeclKindLocal (GroundEmptyDecl lk) = KCon lk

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

-- | Helper: @actTyThin@ preserves @TMatchability@.
actTyThinMatchTy :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) -> actTyThin th c sl TMatchability :~: TMatchability
actTyThinMatchTy th c [] = go (liftThinN c th)
  where
    go :: foreach (th0 :: Thin) -> shiftTyThin th0 TMatchability :~: TMatchability
    go [] = Refl
    go (_ : cs) = go cs
actTyThinMatchTy th c (_ : rest) = case actTyThinMatchTy th (Succ c) rest of Refl -> Refl

-- | Helper: @actTyThin@ preserves @TMultiplicity@.
actTyThinMultTy :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) -> actTyThin th c sl TMultiplicity :~: TMultiplicity
actTyThinMultTy th c [] = go (liftThinN c th)
  where
    go :: foreach (th0 :: Thin) -> shiftTyThin th0 TMultiplicity :~: TMultiplicity
    go [] = Refl
    go (_ : cs) = go cs
actTyThinMultTy th c (_ : rest) = case actTyThinMultTy th (Succ c) rest of Refl -> Refl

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
function index kind @KTy (D1 ->L D2)@. Once Stage B adds @CoFunExt@ /
@CFunExt@ to "DHCore.Dep.Syntax" and "DHCore.Dep.Typing", wiring one constructor
into 'FCoHas' and calling 'funExtSemStep' in 'fundCo' completes Stage B.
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

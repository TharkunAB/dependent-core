{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ImportQualifiedPost #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns -Wunused-imports -Werror #-}

-- | Closing pairs, Lemma K, and action on typed and erased syntax for fragment F.
module DHCore.Dep.FunExt.Fundamental.Closure (
    CPModeOk (..),
    FundTermRes (..),
    JoinAtMask (..),
    actTyThinConApp,
    actTyThinInstCo,
    actTyThinInstTm,
    actTyThinLower,
    actTyThinReflect,
    actTyThinShiftN,
    apartActTyThin,
    appendBools (..),
    appendModeCtx (..),
    cpModeDiagLeft,
    cpModeDiagRight,
    cpModeSym,
    cpModeToJoinMask,
    cpModeWk,
    lemmaKMasked,
    uBulletClosed,
    -- Evidence for the term proof and its Nat recursors.
    CastTrickRes (..),
    SameLenClose (..),
    SameLenU (..),
    actCoThinCoInstArg,
    actEThinApplyArgs,
    actEntryThinTerm,
    actTyThinArrLifted,
    actTyThinConsShiftLocal,
    actTyThinEq3,
    actTyThinFCCoArrBody,
    actTyThinInstCoAt,
    actTyThinLookupNat,
    actTyThinMatchFlag,
    actTyThinMatchTy,
    actTyThinMultMany,
    actTyThinMultTy,
    actTyThinProNil,
    actTyThinProOne,
    actTyThinShift2,
    actTyThinShiftCommLocal,
    actTyThinShiftIhTy,
    actUThinApp,
    actUThinCase,
    actUThinCaseR,
    actUThinClosed,
    actUThinCon,
    actUThinConsShift,
    actUThinFix,
    actUThinLam,
    actUThinLookupClosed,
    actUThinShiftUN,
    actUThinShiftVarZero,
    actUThinSubstZero,
    actUsThin (..),
    appendClose (..),
    appendCloseAssoc,
    appendUs (..),
    castTrick2,
    closeSubKindIdx,
    closeSubKindType,
    closeSubKindTypeAt1,
    closeSubKindTypeLoc,
    coerNoVarKindTop,
    coerNoVarTyTop,
    coerWkKindType,
    cpModeLeftJoinMask,
    cpModeRelCtx,
    eraseApplyArgs,
    eraseCloseSubAppend,
    eraseShiftEN,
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
    sameLenCloseErase,
    sameLenCloseShift,
    sameLenCloseSnoc,
    semRelExpandBoth,
    semRelNotSize,
    shiftCloseSubThinAppend,
    shiftEThinNatValue,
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
) where

import DHCore.Arith (
    LE (..),
    LTNat,
    Neq (..),
    invNeqSucc,
    leRefl,
    leShiftVar,
    leSuccR,
    leTrans,
    ltLeTrans,
    neqIrrefl,
    shiftVarLtE,
 )
import DHCore.Dep.AppendixC.Determinacy (kindUnique)
import DHCore.Dep.AppendixC.Scoping (ScopedU (..), ScopedUs (..))
import DHCore.Dep.Context (Is (..), Is2 (..), coEnds)
import DHCore.Dep.Erase (
    eraseE (..),
    eraseEs (..),
    eraseShiftE,
    eraseTy (..),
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
    parNomStarCaseRScrut,
    parNomStarCaseScrut,
    shiftUClosed,
    substInstCo,
    substInstTm,
    substUClosed,
 )
import DHCore.Dep.FunExt.GroundArrow (GroundDecl (..), GroundSettlement (..), GroundValue (..))
import DHCore.Dep.FunExt.IdxEq (AllObservationsList (..), IdxEq (..), IdxKindF (..), allObsConCong)
import DHCore.Dep.FunExt.Nat (natValue (..))
import DHCore.Dep.FunExt.Overlay (
    FCallArgs (..),
    FHasKind (..),
    FProArgs (..),
    MaskFree (..),
    ModeCtx,
    ModeLRestriction (..),
    TermBinderKind (..),
    VarStatus (..),
    coerModeCtx (..),
    fCoHasToCoHas,
    fHasKindToHasKind,
    rdepAllowInTy (..),
    rdepMask (..),
 )
import DHCore.Dep.FunExt.SemRel (
    ClosingPair (..),
    Ent (..),
    EntWitness (..),
    EntryRel (..),
    SemRel (..),
    SemRelAt,
    SemRelGround (..),
    UBulletU,
    WorldPushout (..),
    WorldWk (..),
    semRelExpandLeft,
    semRelExpandRight,
    semRelWkAt,
    worldWkComp,
    worldWkPushout,
    worldWkTarget,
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
    TyEqCoArr (..),
    TyEqExact (..),
    TyEqLeaf (..),
    TyEqPiL (..),
    TyEqPiP (..),
    TyShape (..),
    closedKindActThin,
    groundValueInCoer,
    idxKindFToClosed,
    leafToIdxEq,
    noVarZeroLiftThin,
    tyEqRefl,
    tyEqTrans,
    tyEqWk,
    tyShape (..),
    tyShapeActTyThin,
    tyShapeActTyThinAt1,
    tyShapeInstCo,
    tyShapeInstTmGround,
    tyShapeInstTmTyped,
    tyShapeReflectTyped,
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
    closeSubKind,
    closeSubKindAt1,
    closeSubKindLoc,
    closeSubWk,
    coerCtxRel,
    coerWkKind,
    coerWkTarget,
    coerWkTy,
    eraseActTyThin,
    eraseShiftEThinClosed,
    isSizeTy (..),
    isSizeTyShift,
    isSizeTyShiftThin,
    joinNomShiftThin,
    liftThin (..),
    liftThinN (..),
    liftThinNSucc,
    liftThinNZero,
    shiftCloseSubThin (..),
    shiftCoThin (..),
    shiftEThin (..),
    shiftEntryThin (..),
    shiftKindThin (..),
    shiftRCoThin (..),
    shiftTyThin (..),
    shiftTyThinAppend,
    shiftTyThinInstCo,
    shiftTyThinInstTm,
    shiftUThin (..),
    thinOfWk,
 )
import DHCore.Dep.Lemmas (
    shiftShiftCo,
    shiftShiftRepl,
    shiftShiftTy,
    shiftSubstCo,
    shiftSubstTy,
    substShiftCo,
    substShiftTy,
    substSubstTy,
 )
import DHCore.Dep.LocalContext (WfEntry (..))
import DHCore.Dep.Logical.FixNatSyntax (
    LamB (..),
    arrsTy (..),
    lamsLen (..),
    shiftIhTy (..),
    telLift (..),
 )
import DHCore.Dep.Par (
    JoinNom,
    ParNom (..),
    ParNomStar,
    ParsNom (..),
    joinNomNode,
    joinNomNom,
    joinNomRefl,
    joinNomShift,
    joinNomSubst2,
    parNomRefl,
    parNomRefls,
 )
import DHCore.Dep.Params (shiftReplNCoh)
import DHCore.Dep.Prim.RuntimeRep (LevityVal (..), SortTyCon (..))
import DHCore.Dep.Reflect (shiftReflect)
import DHCore.Dep.Retained (lowerFresh)
import DHCore.Dep.Sig (Lookup (..), Sig)
import DHCore.Dep.StepLemmas (substReflect)
import DHCore.Dep.Subst (apartSubst)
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
    TermMode (..),
    Ty (..),
    TypeHeadLifted,
    addNat (..),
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
    shiftRCo (..),
    shiftRepl (..),
    shiftReplN (..),
    shiftTy (..),
    shiftTyN (..),
    substCo (..),
    substTy (..),
    tConApp (..),
    tConSpine (..),
    tConSpineAcc (..),
    unitBody (..),
 )
import DHCore.Dep.Typing (
    Apart,
    CoHas (..),
    Entry (..),
    EvalMode (..),
    HasKind (..),
    HasTypeM (..),
    LookupEntry (..),
    kArrLifted,
    lenCtx (..),
    liftedResult,
    relCtx (..),
 )
import DHCore.Dep.Untyped (
    U (..),
    applyU (..),
    nthU (..),
    shiftInstU,
    shiftShiftU,
    shiftSubstU,
    shiftU (..),
    shiftUs (..),
    substShiftU,
    substSubstU,
    substU (..),
    substUs (..),
 )
import DHCore.Dep.Weaken (apartShift)
import DHCore.Type (shiftVar (..), thick (..))
import Data.Kind (Type)
import Data.List.Dependent.All (All2 (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)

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

-- | Helper: build @HasKind sig w (TCon d) KType@ from a 'GroundDecl'.
groundDeclKindLocal :: GroundDecl sig dom d -> HasKind sig w (TCon d) KType
groundDeclKindLocal (GroundNatDecl lk) = KCon lk
groundDeclKindLocal (GroundBoolDecl lk) = KCon lk
groundDeclKindLocal (GroundEmptyDecl lk) = KCon lk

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

{- | Result of the Fundamental Lemma @fundTerm@ on a fragment-F typing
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

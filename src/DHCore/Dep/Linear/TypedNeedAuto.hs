{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Automatic typed call-by-need step dispatcher, progress bridge, and
multi-step evaluator closing over 'typedNeedPreserveStar' and 'needSound'.

See Note [Automatic typed call-by-need evaluation and single-use soundness].
-}
module DHCore.Dep.Linear.TypedNeedAuto (
    -- * Automatic single-step inspection and dispatch
    NeedAutoInspect (..),
    inspectNeedAuto,
    stepTypedNeed,

    -- * Closed demand impossibility and erased needProgress bridge
    FocusInCtx (..),
    deepFocusInCtx,
    closedDeepFocusAbsurd,
    answerNoRStep,
    ClosedProgressStep (..),
    stepClosedFromProgress,

    -- * Automatic multi-step evaluation and closed soundness
    NeedAutoResult (..),
    runTypedNeedAuto,
    evalClosedMultAppTree,
) where

import DHCore.Dep.Context (conPartsKArgs, kindOfD, typeOfD)
import DHCore.Dep.Ends (applyOrd (..))
import DHCore.Dep.Eq (eqTy)
import DHCore.Dep.EraseThm.CallByNeed (
    Answer (AnsLet, AnsVal),
    NeedCanStep,
    NeedCtx (NCApp, NCCase, NCCaseLit, NCCoApp, NCHole, NCIntAddLeft, NCIntAddRight, NCLet, NCLetRhs, NCUnbox),
    NeedCtxReady (NCRApp, NCRCase, NCRCaseLit, NCRCoApp, NCRHole, NCRIntAddLeft, NCRIntAddRight, NCRLet, NCRLetRhs, NCRUnbox),
    NeedSoundResult,
    NeedStepsTo,
    flatten (..),
    flattenAnswer,
    needProgress,
    needSound,
 )
import DHCore.Dep.EraseThm.Runtime (RTerm (RLit))
import DHCore.Dep.EraseThm.Step (Absurd, RStep, RValue (RVBox, RVCoLam, RVCon, RVLam, RVLit), eraseTerm (..), eraseTerms (..), rValueNoStep)
import DHCore.Dep.Fresh (FreshTy, LetIndexOk, letIndexDec)
import DHCore.Dep.Linear.Mult (
    Mult (MMany, MMul, MOne, MVar),
    SubMult (SMRefl),
    SubUsage,
    Usage (UBot, UMult, UZero),
    subUsageTrans,
    uScale (..),
 )
import DHCore.Dep.Linear.Preserve (sameLenR)
import DHCore.Dep.Linear.TypedNeed (
    CheckedMultAppTree (CheckedMultAppTree),
    LetBodySpine (..),
    LiveNeedStep (LiveNeedStep),
    MultAppTree (..),
    NeedSlotStep (..),
    checkMultAppTree,
    floatedLetGrade (..),
    instantiateUsage (..),
    multOrdArmsUsage,
    multTreeUsage,
    preserveCheckedNeedMultBeta,
    preserveNeedLiftCoApp,
    preserveNeedLiftCoAppR,
    preserveNeedLiftIntAddRight,
    preserveNeedLiftSizeOrdApp,
    preserveNeedLiftTApp,
 )
import DHCore.Dep.Linear.TypedNeedPreserve (
    NeedDeepFocus (..),
    NeedEvalState (NeedEvalState),
    NeedEvalStep (NeedEvalStep),
    NeedEvalUse (..),
    TypedNeedStep (..),
    TypedNeedTrace (TNTCons, TNTNil),
    collapseLiveNeedEvalUse,
    evalTypedNeedStep,
    needEvalUseLen,
    preserveManyNeedDeepDerefEval,
    preserveNeedBodyForceEval,
    preserveNeedDeepDerefEval,
    replaceDeepFocusHead (..),
    spentOneEvalNotDemanded,
    typedNeedPreserve,
    typedNeedPreserveStar,
 )
import DHCore.Dep.Linear.TypedNeedRecover (
    ConAppEq (ConAppEq),
    RecoveredMultTree (RecoveredMultTree),
    checkSubCtx,
    matchNeedEvalType,
    preserveNeedLiftCaseSoloTree,
    preserveNeedLiftSpentApp,
    preserveNeedLiftSpentAppR,
    preserveNeedLiftSpentCase,
    preserveNeedLiftSpentCaseLit,
    preserveNeedLiftSpentCaseMatch,
    preserveNeedLiftSpentCaseSolo,
    preserveNeedLiftSpentCoApp,
    preserveNeedLiftSpentCoAppR,
    preserveNeedLiftSpentIntAddLeft,
    preserveNeedLiftSpentIntAddRight,
    preserveNeedLiftSpentSizeOrdApp,
    preserveNeedLiftSpentTApp,
    recoverFullMultAppTree,
    recoverMultLitArmsFull,
    recoverMultOrdArms,
    recoverMultSlotsFull,
    recoverMultTreeBudget,
    tConAppInjKArgs,
 )
import DHCore.Dep.Linear.TypedNeedRetained (
    preserveNeedRetainedBetaPacked,
 )
import DHCore.Dep.Linear.TypedNeedSubst (
    preserveNeedCaseLitTree,
    preserveNeedCoAppBetaTree,
    preserveNeedCoAppRBetaTree,
    preserveNeedSizeOrdAppBetaTree,
    preserveNeedTAppBetaTree,
 )
import DHCore.Dep.Linear.TypedNeedWeaken (
    NeedSlotFloatTree (..),
    mkLiveLet,
    preserveNeedCaseSoloValueTree,
    preserveNeedLiftAppTree,
    preserveNeedLiftCaseLitTree,
    preserveNeedLiftCaseMatchTree,
    preserveNeedLiftCaseTree,
    preserveNeedLiftConFieldTree,
    preserveNeedLiftIntAddLeftTree,
    preserveNeedLiftRetainedAppTree,
    preserveNeedLiftTree,
 )
import DHCore.Dep.Linear.TypedUsage (
    MultOfTy (MOMany, MOOne),
    TypedAltsUsageOk,
    TypedLitAltsUsageOk,
    TypedSlotsUsageOk (..),
    TypedUsageOk (..),
    typedUsageBF,
    typedUsageLen,
 )
import DHCore.Dep.Linear.Usage (
    LetTermVarOk,
    SameLen (SameLenCons, SameLenNil),
    SubCtx (SCCons),
    UsageCtx,
    addCtx (..),
    sameLenSym,
    sameLenTrans,
    scaleCtx (..),
    scaleCtxLen,
    subCtxAdd,
    subCtxRefl,
    subCtxScaleBF,
    subCtxSupL,
    subCtxSupLub,
    subCtxSupR,
    subCtxTrans,
    supCtx (..),
    zeroCtx (..),
 )
import DHCore.Dep.LocalContext (WfCtx (EmptyCtx, ExtendCtx), WfEntry (NomEntry, RepEntry, SizeOrdEntry, TermEntry, TypeEntry))
import DHCore.Dep.Prim (PrimLit (LInt), PrimTy (PInt), Signed, litType (..))
import DHCore.Dep.Prim.IntAdd (IntWidth, addMachineInt (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..), validKeys (..))
import DHCore.Dep.Sig (AlgEq (AlgEq), Con (MkCon), Is (Is), Is2 (Is2), Lookup (LHere, LThere), LookupAlg (LookupAlg), Sig, Slot (SEq, SEqR, SEx, SField, SPrimField, SSizeOrd), lookupAlgUnique, lookupUnique, lookupVal, slotOrder (..))
import DHCore.Dep.StrictFields (ErasedSlot (EraseCo, EraseTy, EraseTyArr, EraseTyK), FieldsReady (ReadyEnd, ReadyErased, ReadyLazy, ReadyPrim), LazySlot (LazyTm))
import DHCore.Dep.Syntax (Arg (ArgCo, ArgTy), Co, Expr (..), KTyClass (KClassSort, KClassVal), KType, KVal, Kind (KCoFun, KFun, KTy), LevityVal (LevLifted), MatchFlag (Matchable, Unmatchable), RArg (RANom, RARep, RASizeOrd), RCo, SizeOrdEv, SortTyCon (SortType), TermMode (ModeP), Ty (..), TypeHeadLifted, coerRepl (..), instCo (..), instRCo (..), instTm (..), instTy (..), isLiftedTypeHead (..), lowerTy (..), reflect (..), repRepl (..), revTys (..), shiftCo (..), shiftE (..), shiftEs (..), shiftRArgs (..), shiftRCo (..), shiftSizeOrd (..), shiftTy (..), shiftTys (..), sizeOrdRepl (..), substE (..), tConApp (..), termRepl (..), tyArgs (..), typeRepl (..), unmatchableTy (..))
import DHCore.Dep.Typing (AltsOk, AltsOkM (AltsCons), AltsROk, AltsROkM (AltsRCons, AltsRConsGadt), CoHas, Entry (..), HasKind (KMultMany, KMultOne), HasType, HasTypeM (..), KArgs, LitBranches, LookupEntry (EHere, EThere), RCoHas, RuntimeType, SizeOrdHas, SlotsOk, SlotsOkM (..), SoloArmMult, SomeRuntimeType (SomeRuntimeType), WfKind, lenCtx (..), liftedResult, primitiveResult)
import DHCore.Dep.Weaken (algConsVal)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)

{- Note [Automatic typed call-by-need evaluation and single-use soundness]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'inspectNeedAuto' analyzes a well-typed expression under 'NeedEvalUse'
structurally and classifies it into one of four outcomes:

- 'NAIAnswer': already a call-by-need 'Answer' (an 'RValue' or an 'ELet'
  chain wrapping an 'Answer').
- 'NAIDemand': demanding a free variable @EVar x@ at a verified
  'NeedDeepFocus' / 'LetBodySpine' / 'NeedCtxReady' position. At an
  enclosing live 'ELet' binding @x = Zero@, the dispatcher forces an
  unevaluated RHS ('NForce') or dereferences a value RHS ('NDeref'). At
  an enclosing spent One 'ELet', 'spentOneEvalNotDemanded' refutes
  @x = Zero@ as 'Void', actively enforcing single use.
- 'NAIStep': a verified 'TypedNeedStep' covering all 30 call-by-need
  rules, using 'recoverFullMultAppTree' / 'recoverMultTreeBudget' on
  demand at redexes, lifts, and dereferences.
- 'NAIStuck': honest boundary for forms outside the current kernel
  fragment (for example dependent 'TPi' 'ELamR' where 'TyLet' requires
  'FreshTy Zero b', 'ECaseR' scrutinee floating/dereference, or
  explicitly cast/absurd terms).

'runTypedNeedAuto' iterates 'inspectNeedAuto' up to a fuel bound, builds
a real 'TypedNeedTrace', evaluates it through 'typedNeedPreserveStar',
and certifies call-by-name equivalence via 'needSound' on every reached
'Answer'. 'evalClosedMultAppTree' runs from a closed 'HasType sig [] e a'
alone via 'checkMultAppTree'.
-}

-- ---------------------------------------------------------------------------
-- 1. Helper lemmas: step widening, constructor lookup, and slot inspection
-- ---------------------------------------------------------------------------

-- | Widen the target budget of a 'LiveNeedStep'.
widenLiveStep :: SubCtx b1 b2 -> LiveNeedStep sig g e e' a b1 -> LiveNeedStep sig g e e' a b2
widenLiveStep sub (LiveNeedStep ty u stepSub edge) = LiveNeedStep ty u (subCtxTrans stepSub sub) edge

-- | Widen the target budget of a 'NeedEvalStep'.
widenEvalStep :: SubCtx b1 b2 -> NeedEvalStep sig g e e' a b1 -> NeedEvalStep sig g e e' a b2
widenEvalStep sub (NeedEvalStep ty u stepSub edge) = NeedEvalStep ty u (subCtxTrans stepSub sub) edge

-- | Widen the target budget of an inspection outcome.
widenInspect :: SubCtx d1 d2 -> NeedAutoInspect sig g e a d1 -> NeedAutoInspect sig g e a d2
widenInspect _ (NAIAnswer ans) = NAIAnswer ans
widenInspect _ (NAIDemand x q focus spine ready) = NAIDemand x q focus spine ready
widenInspect sub (NAIStep isE' step) = NAIStep isE' (TNSLiftSpent (widenEvalStep sub (evalTypedNeedStep step)))
widenInspect _ NAIStuck = NAIStuck

-- | Witness that the i-th constructor alternative exists in an ordinary case.
data LookupAlt alts i where
    LookupAlt :: Is arm -> Lookup alts i arm -> LookupAlt alts i

-- | Project the i-th arm lookup from 'AltsOk' and a constructor index lookup.
lookupAlts :: foreach (alts :: List Expr) -> AltsOk sig g q alts cs ts hr r -> Lookup cs i c -> LookupAlt alts i
lookupAlts (alt : _) (AltsCons _ _ _) LHere = LookupAlt (Is alt) LHere
lookupAlts (_ : alts) (AltsCons _ _ rest) (LThere l) = case lookupAlts alts rest l of
    LookupAlt isArm arm -> LookupAlt isArm (LThere arm)

-- | Project the i-th arm lookup from 'AltsROk' and a constructor index lookup.
lookupAltsR :: foreach (alts :: List Expr) -> AltsROk sig g q alts cs ts idx d j r -> Lookup cs i c -> LookupAlt alts i
lookupAltsR (alt : _) (AltsRCons _ _ _ _) LHere = LookupAlt (Is alt) LHere
lookupAltsR (_ : alts) (AltsRCons _ _ _ rest) (LThere l) = case lookupAltsR alts rest l of
    LookupAlt isArm arm -> LookupAlt isArm (LThere arm)
lookupAltsR (alt : _) (AltsRConsGadt _ _ _ _) LHere = LookupAlt (Is alt) LHere
lookupAltsR (_ : alts) (AltsRConsGadt _ _ _ rest) (LThere l) = case lookupAltsR alts rest l of
    LookupAlt isArm arm -> LookupAlt isArm (LThere arm)

-- | Result of automatically inspecting an expression under 'NeedEvalUse'.
type NeedAutoInspect :: Sig -> List Entry -> Expr -> Ty -> UsageCtx -> Type
data NeedAutoInspect sig g e a d where
    NAIAnswer :: Answer (eraseTerm e) -> NeedAutoInspect sig g e a d
    NAIDemand ::
        foreach (x :: Nat) (q :: NeedCtx) ->
        NeedDeepFocus x e q ->
        LetBodySpine x e q ->
        NeedCtxReady q ->
        NeedAutoInspect sig g e a d
    NAIStep ::
        forall {sig} {g} {e} {e'} {a} {d}.
        Is e' ->
        TypedNeedStep sig g e e' a d ->
        NeedAutoInspect sig g e a d
    NAIStuck :: NeedAutoInspect sig g e a d

-- | Outcome of scanning constructor slots for readiness, primitive float, or primitive step.
data ConSlotsInspect sig g slots xs kos es env d where
    CSReady ::
        FieldsReady ELit (slotOrder slots) es ->
        FieldsReady RLit (slotOrder slots) (eraseTerms es) ->
        ConSlotsInspect sig g slots xs kos es env d
    CSFloat ::
        forall {sig} {g} {slots} {xs} {kos} {es} {env} {d} {dom} {mp} {rhs} {fs}.
        Is dom ->
        Is mp ->
        Is rhs ->
        Is fs ->
        NeedSlotFloatTree sig g dom mp rhs slots xs kos es fs env d ->
        ConSlotsInspect sig g slots xs kos es env d
    CSStep ::
        forall {sig} {g} {slots} {xs} {kos} {es} {env} {d} {fs}.
        Is fs ->
        NeedSlotStep sig g slots xs kos es fs env d ->
        ConSlotsInspect sig g slots xs kos es env d
    CSStuck :: ConSlotsInspect sig g slots xs kos es env d

-- | Scan constructor slots from left to right to determine value readiness or the next strict step.
inspectConSlots ::
    foreach (sig :: Sig) (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) ->
    WfCtx sig g ->
    SlotsOk sig g slots xs kos es env ->
    TypedSlotsUsageOk sig g slots xs kos es env d ->
    ConSlotsInspect sig g slots xs kos es env d
inspectConSlots _ _ [] [] [] [] _ _ SlotsNil (TSUNil _) = CSReady ReadyEnd ReadyEnd
inspectConSlots sig g (SEx k : slots) (x : xs) kos es env wf (SlotsEx kx restTy) (TSUEx restUse) =
    case inspectConSlots sig g slots xs kos es (ArgTy x : env) wf restTy restUse of
        CSReady rE rR -> case k of
            KTy KClassSort h -> case isLiftedTypeHead h of
                True -> CSReady (ReadyErased EraseTy rE) (ReadyErased EraseTy rR)
                False -> CSReady (ReadyErased EraseTyArr rE) (ReadyErased EraseTyArr rR)
            KTy (KClassVal _) _ -> CSReady (ReadyErased EraseTyK rE) (ReadyErased EraseTyK rR)
            KFun _ _ _ -> CSReady (ReadyErased EraseTyArr rE) (ReadyErased EraseTyArr rR)
            KCoFun _ _ _ -> CSReady (ReadyErased EraseTyArr rE) (ReadyErased EraseTyArr rR)
        CSFloat isDom isMp isRhs isFs fl -> CSFloat isDom isMp isRhs isFs (FloatTreePastEx x fl)
        CSStep isFs st -> CSStep isFs (NeedPastEx kx st)
        CSStuck -> CSStuck
inspectConSlots sig g (SEq _ _ _ : slots) xs (RANom co : kos) es env wf (SlotsEq cOk restTy) (TSUEq restUse) =
    case inspectConSlots sig g slots xs kos es (ArgCo co : env) wf restTy restUse of
        CSReady rE rR -> CSReady (ReadyErased EraseCo rE) (ReadyErased EraseCo rR)
        CSFloat isDom isMp isRhs isFs fl -> CSFloat isDom isMp isRhs isFs (FloatTreePastEq co fl)
        CSStep isFs st -> CSStep isFs (NeedPastEq cOk st)
        CSStuck -> CSStuck
inspectConSlots sig g (SEqR _ : slots) xs (RARep _ : kos) es env wf (SlotsEqR cOk restTy) (TSUEqR restUse) =
    case inspectConSlots sig g slots xs kos es env wf restTy restUse of
        CSReady rE rR -> CSReady (ReadyErased EraseCo rE) (ReadyErased EraseCo rR)
        CSFloat isDom isMp isRhs isFs fl -> CSFloat isDom isMp isRhs isFs (FloatTreePastEqR fl)
        CSStep isFs st -> CSStep isFs (NeedPastEqR cOk st)
        CSStuck -> CSStuck
inspectConSlots sig g (SSizeOrd _ _ _ _ : slots) xs (RASizeOrd _ : kos) es env wf (SlotsSizeOrd evOk restTy) (TSUSizeOrd restUse) =
    case inspectConSlots sig g slots xs kos es env wf restTy restUse of
        CSReady rE rR -> CSReady (ReadyErased EraseCo rE) (ReadyErased EraseCo rR)
        CSFloat isDom isMp isRhs isFs fl -> CSFloat isDom isMp isRhs isFs (FloatTreePastSizeOrd fl)
        CSStep isFs st -> CSStep isFs (NeedPastSizeOrd evOk st)
        CSStuck -> CSStuck
inspectConSlots sig g (SField _ _ : slots) xs kos (e : es) env wf (SlotsField kf eTy restTy) (TSUField (Is m) grade eUse restUse) =
    case inspectConSlots sig g slots xs kos es (ArgTy (reflect e) : env) wf restTy restUse of
        CSReady rE rR -> CSReady (ReadyLazy LazyTm rE) (ReadyLazy LazyTm rR)
        CSStep (Is fs) st -> CSStep (Is (e : fs)) (NeedPastField (Is m) grade kf eTy eUse st)
        CSFloat isDom isMp isRhs (Is fs) fl ->
            case recoverFullMultAppTree sig g e wf eTy eUse of
                Just eTree -> CSFloat isDom isMp isRhs (Is (shiftE Zero e : fs)) (FloatTreePastField e (Is m) grade eTree fl)
                Nothing -> CSStuck
        CSStuck -> CSStuck
inspectConSlots sig g (SPrimField _ : slots) xs kos (e : es) env wf (SlotsPrim eTy restTy) (TSUPrim eUse restUse) =
    case e of
        ELit l -> case (eTy, eUse) of
            (TyLit, TUOLit _) -> case inspectConSlots sig g slots xs kos es env wf restTy restUse of
                CSReady rE rR -> CSReady (ReadyPrim rE) (ReadyPrim rR)
                CSStep (Is fs) st -> CSStep (Is (ELit l : fs)) (NeedPastPrim (Is g) st)
                CSFloat isDom isMp isRhs (Is fs) fl -> CSFloat isDom isMp isRhs (Is (ELit l : fs)) (FloatTreePastPrim l fl)
                CSStuck -> CSStuck
        ELet mp dom rhs f -> case (eTy, eUse) of
            (TyLet kmp kdom rhsTy fTy fresh idx, TUOLet isQ gradeQ rhsUse fUse su _) ->
                case (matchNeedEvalType sig (ETerm dom : g) f (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) fTy (NEULive fUse), recoverMultSlotsFull sig g slots xs kos es env wf restTy restUse) of
                    (Just Refl, Just restSlots) ->
                        case typeOfD sig (ETerm dom : g) f fTy of
                            Is rLet ->
                                let live = mkLiveLet rLet kmp kdom rhsTy fTy fresh idx isQ gradeQ rhsUse fUse su
                                 in CSFloat (Is dom) (Is mp) (Is rhs) (Is (f : shiftEs Zero es)) (FloatTreePrimHere es live restSlots)
                    _ -> CSStuck
        _ -> case inspectNeedAuto sig g e wf eTy (NEULive eUse) of
            NAIStep (Is e') eStep -> case evalTypedNeedStep eStep of
                NeedEvalStep eTy' eUse' eSub eEdge -> case collapseLiveNeedEvalUse eUse' of
                    Just eLive' -> CSStep (Is (e' : es)) (NeedPrimHere (LiveNeedStep eTy' eLive' eSub eEdge) restTy restUse)
                    Nothing -> CSStuck
            _ -> CSStuck
inspectConSlots _ _ [] (_ : _) _ _ _ _ ok _ = case ok of {}
inspectConSlots _ _ [] [] (_ : _) _ _ _ ok _ = case ok of {}
inspectConSlots _ _ [] [] [] (_ : _) _ _ ok _ = case ok of {}
inspectConSlots _ _ (SEx _ : _) [] _ _ _ _ ok _ = case ok of {}
inspectConSlots _ _ (SEq _ _ _ : _) _ [] _ _ _ ok _ = case ok of {}
inspectConSlots _ _ (SEqR _ : _) _ [] _ _ _ ok _ = case ok of {}
inspectConSlots _ _ (SSizeOrd _ _ _ _ : _) _ [] _ _ _ ok _ = case ok of {}
inspectConSlots _ _ (SPrimField _ : _) _ _ [] _ _ ok _ = case ok of {}
inspectConSlots _ _ (SField _ _ : _) _ _ [] _ _ ok _ = case ok of {}

-- ---------------------------------------------------------------------------
-- 2. Frame-specific automatic dispatchers
-- ---------------------------------------------------------------------------

-- | Dispatch an ordinary application frame under 'NeedEvalUse'.
inspectAppOrd ::
    forall tm mf mp h1 h2 dom res p df da.
    foreach (sig :: Sig) (g :: List Entry) (f :: Expr) (arg :: Expr) ->
    WfCtx sig g ->
    HasType sig g f (TArr tm mf mp h1 h2 dom res) ->
    HasType sig g arg dom ->
    Is p ->
    MultOfTy (lenCtx g) mp p ->
    NeedEvalUse sig g f (TArr tm mf mp h1 h2 dom res) df ->
    TypedUsageOk sig g arg dom da ->
    NeedAutoInspect sig g (EApp f arg) res (addCtx df (scaleCtx p da))
inspectAppOrd sig g f arg wf fTy argTy isP@(Is p) grade fUse argUse = case f of
    ELet mpLet domLet rhsLet innerF -> case (fTy, fUse) of
        (TyLet kmp kdom rhsTy innerTy fresh idx, NEULive (TUOLet isQ gradeQ rhsUse innerUse su _)) ->
            case (matchNeedEvalType sig (ETerm domLet : g) innerF (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy (NEULive innerUse), recoverMultTreeBudget sig g arg wf argTy argUse) of
                (Just Refl, Just (RecoveredMultTree argTree argSub)) ->
                    case (typeOfD sig (ETerm domLet : g) innerF innerTy, typeOfD sig g f fTy) of
                        (Is rLet, Is (TArr _ _ _ _ _ _ resVal)) ->
                            let live = mkLiveLet rLet kmp kdom rhsTy innerTy fresh idx isQ gradeQ rhsUse innerUse su
                             in case preserveNeedLiftAppTree sig g domLet arg resVal p grade argTy argTree live of
                                    Just lifted ->
                                        case sameLenR (needEvalUseLen fUse) of
                                            Is dfVal ->
                                                let wideSub = subCtxAdd (subCtxRefl dfVal) (subCtxScaleBF p p (typedUsageBF (multTreeUsage argTree)) SMRefl argSub)
                                                 in NAIStep (Is (ELet mpLet domLet rhsLet (EApp innerF (shiftE Zero arg)))) (TNSLift (widenLiveStep wideSub lifted))
                                    Nothing -> NAIStuck
                _ -> NAIStuck
        (TyLet KMultOne kdom rhsTy innerTy fresh idx, NEUSpent rv _ innerUse) ->
            case (matchNeedEvalType sig (ETerm domLet : g) innerF (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy innerUse, recoverMultTreeBudget sig g arg wf argTy argUse) of
                (Just Refl, Just (RecoveredMultTree argTree argSub)) ->
                    case typeOfD sig g f fTy of
                        Is (TArr _ _ _ _ _ _ resVal) ->
                            case preserveNeedLiftSpentApp sig g domLet innerF arg resVal p grade kdom rhsTy rv innerTy fresh idx Refl innerUse argTy argTree of
                                Just lifted ->
                                    case sameLenR (needEvalUseLen fUse) of
                                        Is dfVal ->
                                            let wideSub = subCtxAdd (subCtxRefl dfVal) (subCtxScaleBF p p (typedUsageBF (multTreeUsage argTree)) SMRefl argSub)
                                             in NAIStep (Is (ELet TMultOne domLet rhsLet (EApp innerF (shiftE Zero arg)))) (TNSLiftSpent (widenEvalStep wideSub lifted))
                                Nothing -> NAIStuck
                _ -> NAIStuck
        _ -> NAIStuck
    ELam _ mpLam domLam body -> case (fTy, fUse) of
        (TyLam _ _ ka _ _ _, NEULive fLive) ->
            case kindOfD sig g domLam ka of
                Is (KTy KClassSort h1) -> case (eqTy h1 (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))), letIndexDec mpLam body) of
                    (Just Refl, Just idx) -> NAIStep (Is (ELet mpLam domLam arg body)) (TNSBeta ka (TyApp fTy argTy) (TUOApp isP grade fLive argUse) idx)
                    _ -> NAIStuck
    ELamR mode vis mpLam domLam body -> case fUse of
        NEULive fLive ->
            let fullTy = TyApp fTy argTy
                fullUse = TUOApp isP grade fLive argUse
             in case (letIndexDec mpLam body, recoverMultTreeBudget sig g (EApp f arg) wf fullTy fullUse) of
                    (Just idx, Just (RecoveredMultTree tree sub)) ->
                        case preserveNeedRetainedBetaPacked sig g mode vis mpLam domLam body arg fullTy tree idx of
                            Just (liveStep, _) -> NAIStep (Is (ELet mpLam domLam arg body)) (TNSLift (widenLiveStep sub liveStep))
                            Nothing -> NAIStuck
                    _ -> NAIStuck
    _ -> case inspectNeedAuto sig g f wf fTy fUse of
        NAIStep (Is f') fStep -> NAIStep (Is (EApp f' arg)) (TNSAppL isP grade argTy argUse fStep)
        NAIDemand x q focus spine ready -> NAIDemand x (NCApp q (eraseTerm arg)) (DFocusApp focus) (LetSpineApp spine) (NCRApp ready)
        NAIAnswer _ -> NAIStuck
        NAIStuck -> NAIStuck

-- | Dispatch a retained application frame under 'NeedEvalUse'.
inspectAppRet ::
    forall tm vis mp dom res p df da.
    foreach (sig :: Sig) (g :: List Entry) (f :: Expr) (arg :: Expr) ->
    WfCtx sig g ->
    HasType sig g f (TPi tm vis mp dom res) ->
    HasType sig g arg dom ->
    Is p ->
    MultOfTy (lenCtx g) mp p ->
    NeedEvalUse sig g f (TPi tm vis mp dom res) df ->
    TypedUsageOk sig g arg dom da ->
    NeedAutoInspect sig g (EApp f arg) (instTm res arg) (addCtx df (scaleCtx p da))
inspectAppRet sig g f arg wf fTy argTy isP@(Is p) grade fUse argUse = case f of
    ELet mpLet domLet rhsLet innerF -> case (fTy, fUse) of
        (TyLet kmp kdom rhsTy innerTy fresh idx, NEULive (TUOLet isQ gradeQ rhsUse innerUse su _)) ->
            case (matchNeedEvalType sig (ETerm domLet : g) innerF (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy (NEULive innerUse), recoverMultTreeBudget sig g arg wf argTy argUse) of
                (Just Refl, Just (RecoveredMultTree argTree argSub)) ->
                    case (typeOfD sig (ETerm domLet : g) innerF innerTy, typeOfD sig g f fTy) of
                        (Is rLet, Is (TPi _ _ _ _ resVal)) ->
                            let live = mkLiveLet rLet kmp kdom rhsTy innerTy fresh idx isQ gradeQ rhsUse innerUse su
                             in case preserveNeedLiftRetainedAppTree sig g domLet arg resVal p grade argTy argTree live of
                                    Just lifted ->
                                        case sameLenR (needEvalUseLen fUse) of
                                            Is dfVal ->
                                                let wideSub = subCtxAdd (subCtxRefl dfVal) (subCtxScaleBF p p (typedUsageBF (multTreeUsage argTree)) SMRefl argSub)
                                                 in NAIStep (Is (ELet mpLet domLet rhsLet (EApp innerF (shiftE Zero arg)))) (TNSLift (widenLiveStep wideSub lifted))
                                    Nothing -> NAIStuck
                _ -> NAIStuck
        (TyLet KMultOne kdom rhsTy innerTy fresh idx, NEUSpent rv _ innerUse) ->
            case (matchNeedEvalType sig (ETerm domLet : g) innerF (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy innerUse, recoverMultTreeBudget sig g arg wf argTy argUse) of
                (Just Refl, Just (RecoveredMultTree argTree argSub)) ->
                    case typeOfD sig g f fTy of
                        Is (TPi _ _ _ _ resVal) ->
                            case preserveNeedLiftSpentAppR sig g domLet innerF arg resVal p grade kdom rhsTy rv innerTy fresh idx Refl innerUse argTy argTree of
                                Just lifted ->
                                    case sameLenR (needEvalUseLen fUse) of
                                        Is dfVal ->
                                            let wideSub = subCtxAdd (subCtxRefl dfVal) (subCtxScaleBF p p (typedUsageBF (multTreeUsage argTree)) SMRefl argSub)
                                             in NAIStep (Is (ELet TMultOne domLet rhsLet (EApp innerF (shiftE Zero arg)))) (TNSLiftSpent (widenEvalStep wideSub lifted))
                                Nothing -> NAIStuck
                _ -> NAIStuck
        _ -> NAIStuck
    ELamR mode visLam mpLam domLam body -> case fUse of
        NEULive fLive ->
            let fullTy = TyAppR fTy argTy
                fullUse = TUOAppR isP grade fLive argUse
             in case (letIndexDec mpLam body, recoverMultTreeBudget sig g (EApp f arg) wf fullTy fullUse) of
                    (Just idx, Just (RecoveredMultTree tree sub)) ->
                        case preserveNeedRetainedBetaPacked sig g mode visLam mpLam domLam body arg fullTy tree idx of
                            Just (liveStep, _) -> NAIStep (Is (ELet mpLam domLam arg body)) (TNSLift (widenLiveStep sub liveStep))
                            Nothing -> NAIStuck
                    _ -> NAIStuck
    _ -> case inspectNeedAuto sig g f wf fTy fUse of
        NAIStep (Is f') fStep -> NAIStep (Is (EApp f' arg)) (TNSAppRL isP grade argTy argUse fStep)
        NAIDemand x q focus spine ready -> NAIDemand x (NCApp q (eraseTerm arg)) (DFocusApp focus) (LetSpineApp spine) (NCRApp ready)
        NAIAnswer _ -> NAIStuck
        NAIStuck -> NAIStuck

-- | Dispatch a non-multiplicity erased type application redex.
inspectTLamAppNonMult ::
    forall tm b d u0.
    foreach (sig :: Sig) (g :: List Entry) (kLam :: Kind) (body :: Expr) (t :: Ty) ->
    WfCtx sig g ->
    WfKind sig g kLam ->
    HasType sig (EType kLam : g) body b ->
    HasKind sig g t kLam ->
    TypedUsageOk sig (EType kLam : g) body b (u0 : d) ->
    NeedAutoInspect sig g (ETApp (ETLam tm kLam body) t) (instTy b t) d
inspectTLamAppNonMult sig g kLam body t wf wk bodyTy kt bodyUse =
    case recoverMultTreeBudget sig (EType kLam : g) body (ExtendCtx (TypeEntry wk) wf) bodyTy bodyUse of
        Just (RecoveredMultTree bodyTree (SCCons _ _ _ tailSub)) ->
            case preserveNeedTAppBetaTree sig g kLam t body kt bodyTy bodyTree of
                Just liveStep -> NAIStep (Is (substE Zero (typeRepl t) body)) (TNSUnboxTree (widenLiveStep tailSub liveStep))
                Nothing -> NAIStuck
        _ -> NAIStuck

-- | Dispatch an erased type-lambda application redex (multiplicity or general kind).
inspectTLamApp ::
    forall tm b d u0.
    foreach (sig :: Sig) (g :: List Entry) (kLam :: Kind) (body :: Expr) (t :: Ty) ->
    WfCtx sig g ->
    WfKind sig g kLam ->
    HasKind sig (EType kLam : g) b KType ->
    HasType sig (EType kLam : g) body b ->
    HasKind sig g t kLam ->
    TypedUsageOk sig (EType kLam : g) body b (u0 : d) ->
    SubUsage u0 UZero ->
    NeedAutoInspect sig g (ETApp (ETLam tm kLam body) t) (instTy b t) d
inspectTLamApp sig g kLam body t wf wk kb bodyTy kt bodyUse headSub = case kLam of
    KTy (KClassVal hVal) TMultiplicity -> case eqTy hVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) of
        Just Refl ->
            let lamTy = TyTLam wk kb bodyTy
                lamUse = TUOTLam bodyUse headSub
             in case preserveCheckedNeedMultBeta sig g t body wf (TyTApp lamTy kt) (TUOTApp lamUse) of
                    Just (Pair m (_, liveStep)) ->
                        case sameLenR (typedUsageLen lamUse) of
                            Is dVal -> case checkSubCtx (instantiateUsage (lenCtx g) m dVal) dVal of
                                Just sub -> NAIStep (Is (substE Zero (typeRepl t) body)) (TNSUnboxMult (widenLiveStep sub liveStep))
                                Nothing -> NAIStuck
                    Nothing -> NAIStuck
        Nothing -> inspectTLamAppNonMult sig g kLam body t wf wk bodyTy kt bodyUse
    _ -> inspectTLamAppNonMult sig g kLam body t wf wk bodyTy kt bodyUse

-- | Dispatch an erased type application frame under 'NeedEvalUse'.
inspectTApp ::
    forall tm mf k b d.
    foreach (sig :: Sig) (g :: List Entry) (f :: Expr) (t :: Ty) ->
    WfCtx sig g ->
    HasType sig g f (TAll tm mf k b) ->
    HasKind sig g t k ->
    NeedEvalUse sig g f (TAll tm mf k b) d ->
    NeedAutoInspect sig g (ETApp f t) (instTy b t) d
inspectTApp sig g f t wf fTy kt fUse = case f of
    ELet mpLet domLet rhsLet innerF -> case (fTy, fUse) of
        (TyLet kmp kdom rhsTy innerTy fresh idx, NEULive (TUOLet isQ gradeQ rhsUse innerUse su _)) ->
            case matchNeedEvalType sig (ETerm domLet : g) innerF (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy (NEULive innerUse) of
                Just Refl -> case (typeOfD sig (ETerm domLet : g) innerF innerTy, typeOfD sig g f fTy) of
                    (Is rLet, Is (TAll _ _ _ bVal)) ->
                        let live = mkLiveLet rLet kmp kdom rhsTy innerTy fresh idx isQ gradeQ rhsUse innerUse su
                         in NAIStep (Is (ELet mpLet domLet rhsLet (ETApp innerF (shiftTy Zero t)))) (TNSLift (preserveNeedLiftTApp sig g domLet bVal t kt live))
                Nothing -> NAIStuck
        (TyLet KMultOne kdom rhsTy innerTy fresh idx, NEUSpent rv _ innerUse) ->
            case matchNeedEvalType sig (ETerm domLet : g) innerF (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy innerUse of
                Just Refl -> case typeOfD sig g f fTy of
                    Is (TAll _ _ _ bVal) ->
                        NAIStep (Is (ELet TMultOne domLet rhsLet (ETApp innerF (shiftTy Zero t)))) (TNSLiftSpent (preserveNeedLiftSpentTApp sig g domLet innerF bVal t kt kdom rhsTy rv innerTy fresh idx Refl innerUse))
                Nothing -> NAIStuck
        _ -> NAIStuck
    ETLam _ kLam body -> case (fTy, fUse) of
        (TyTLam wk kb bodyTy, NEULive (TUOTLam bodyUse headSub)) ->
            inspectTLamApp sig g kLam body t wf wk kb bodyTy kt bodyUse headSub
    _ -> case inspectNeedAuto sig g f wf fTy fUse of
        NAIStep (Is f') fStep -> NAIStep (Is (ETApp f' t)) (TNSUnboxCong kt fStep)
        NAIDemand x q focus spine ready -> NAIDemand x (NCUnbox q) (DFocusTApp focus) (LetSpineTApp spine) (NCRUnbox ready)
        NAIAnswer _ -> NAIStuck
        NAIStuck -> NAIStuck

-- | Dispatch a nominal coercion application frame under 'NeedEvalUse'.
inspectCoApp ::
    forall k1 k2 l r b d.
    foreach (sig :: Sig) (g :: List Entry) (f :: Expr) (co :: Co) ->
    WfCtx sig g ->
    HasType sig g f (TCoArr k1 k2 l r b) ->
    CoHas sig g co l r ->
    NeedEvalUse sig g f (TCoArr k1 k2 l r b) d ->
    NeedAutoInspect sig g (ECoApp f co) (instCo b co) d
inspectCoApp sig g f co wf fTy ev fUse = case f of
    ELet mpLet domLet rhsLet innerF -> case (fTy, fUse) of
        (TyLet kmp kdom rhsTy innerTy fresh idx, NEULive (TUOLet isQ gradeQ rhsUse innerUse su _)) ->
            case matchNeedEvalType sig (ETerm domLet : g) innerF (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy (NEULive innerUse) of
                Just Refl -> case (typeOfD sig (ETerm domLet : g) innerF innerTy, typeOfD sig g f fTy) of
                    (Is rLet, Is (TCoArr _ _ _ _ bVal)) ->
                        let live = mkLiveLet rLet kmp kdom rhsTy innerTy fresh idx isQ gradeQ rhsUse innerUse su
                         in NAIStep (Is (ELet mpLet domLet rhsLet (ECoApp innerF (shiftCo Zero co)))) (TNSLift (preserveNeedLiftCoApp sig g domLet bVal co ev live))
                Nothing -> NAIStuck
        (TyLet KMultOne kdom rhsTy innerTy fresh idx, NEUSpent rv _ innerUse) ->
            case matchNeedEvalType sig (ETerm domLet : g) innerF (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy innerUse of
                Just Refl -> case typeOfD sig g f fTy of
                    Is (TCoArr _ _ _ _ bVal) ->
                        NAIStep (Is (ELet TMultOne domLet rhsLet (ECoApp innerF (shiftCo Zero co)))) (TNSLiftSpent (preserveNeedLiftSpentCoApp sig g domLet innerF bVal co ev kdom rhsTy rv innerTy fresh idx Refl innerUse))
                Nothing -> NAIStuck
        _ -> NAIStuck
    ECoLam lLam rLam body -> case (fTy, fUse) of
        (TyCoLam _ _ kl kr _ bodyTy, NEULive (TUOCoLam _ _ bodyUse _)) ->
            case recoverMultTreeBudget sig (ECoer lLam rLam : g) body (ExtendCtx (NomEntry kl kr) wf) bodyTy bodyUse of
                Just (RecoveredMultTree bodyTree (SCCons _ _ _ tailSub)) ->
                    case preserveNeedCoAppBetaTree sig g lLam rLam co body ev bodyTy bodyTree of
                        Just liveStep -> NAIStep (Is (substE Zero (coerRepl co) body)) (TNSCoBeta (widenLiveStep tailSub liveStep))
                        Nothing -> NAIStuck
                _ -> NAIStuck
    _ -> case inspectNeedAuto sig g f wf fTy fUse of
        NAIStep (Is f') fStep -> NAIStep (Is (ECoApp f' co)) (TNSCoAppCong ev fStep)
        NAIDemand x q focus spine ready -> NAIDemand x (NCCoApp q) (DFocusCoApp focus) (LetSpineCoApp spine) (NCRCoApp ready)
        NAIAnswer _ -> NAIStuck
        NAIStuck -> NAIStuck

-- | Dispatch a representational coercion application frame under 'NeedEvalUse'.
inspectCoAppR ::
    forall l r b d.
    foreach (sig :: Sig) (g :: List Entry) (f :: Expr) (co :: RCo) ->
    WfCtx sig g ->
    HasType sig g f (TCoArrR l r b) ->
    RCoHas sig g co l r ->
    NeedEvalUse sig g f (TCoArrR l r b) d ->
    NeedAutoInspect sig g (ECoAppR f co) (instRCo b co) d
inspectCoAppR sig g f co wf fTy ev fUse = case f of
    ELet mpLet domLet rhsLet innerF -> case (fTy, fUse) of
        (TyLet kmp kdom rhsTy innerTy fresh idx, NEULive (TUOLet isQ gradeQ rhsUse innerUse su _)) ->
            case matchNeedEvalType sig (ETerm domLet : g) innerF (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy (NEULive innerUse) of
                Just Refl -> case (typeOfD sig (ETerm domLet : g) innerF innerTy, typeOfD sig g f fTy) of
                    (Is rLet, Is (TCoArrR _ _ bVal)) ->
                        let live = mkLiveLet rLet kmp kdom rhsTy innerTy fresh idx isQ gradeQ rhsUse innerUse su
                         in NAIStep (Is (ELet mpLet domLet rhsLet (ECoAppR innerF (shiftRCo Zero co)))) (TNSLift (preserveNeedLiftCoAppR sig g domLet bVal co ev live))
                Nothing -> NAIStuck
        (TyLet KMultOne kdom rhsTy innerTy fresh idx, NEUSpent rv _ innerUse) ->
            case matchNeedEvalType sig (ETerm domLet : g) innerF (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy innerUse of
                Just Refl -> case typeOfD sig g f fTy of
                    Is (TCoArrR _ _ bVal) ->
                        NAIStep (Is (ELet TMultOne domLet rhsLet (ECoAppR innerF (shiftRCo Zero co)))) (TNSLiftSpent (preserveNeedLiftSpentCoAppR sig g domLet innerF bVal co ev kdom rhsTy rv innerTy fresh idx Refl innerUse))
                Nothing -> NAIStuck
        _ -> NAIStuck
    ECoLamR lLam rLam body -> case (fTy, fUse) of
        (TyCoLamR kl kr _ bodyTy, NEULive (TUOCoLamR bodyUse _)) ->
            case recoverMultTreeBudget sig (ECoerR lLam rLam : g) body (ExtendCtx (RepEntry (liftedResult kl) (liftedResult kr)) wf) bodyTy bodyUse of
                Just (RecoveredMultTree bodyTree (SCCons _ _ _ tailSub)) ->
                    case preserveNeedCoAppRBetaTree sig g lLam rLam co body ev bodyTy bodyTree of
                        Just liveStep -> NAIStep (Is (substE Zero (repRepl co) body)) (TNSCoBetaR (widenLiveStep tailSub liveStep))
                        Nothing -> NAIStuck
                _ -> NAIStuck
    _ -> case inspectNeedAuto sig g f wf fTy fUse of
        NAIStep (Is f') fStep -> NAIStep (Is (ECoAppR f' co)) (TNSCoAppRCong ev fStep)
        NAIDemand x q focus spine ready -> NAIDemand x (NCCoApp q) (DFocusCoAppR focus) (LetSpineCoAppR spine) (NCRCoApp ready)
        NAIAnswer _ -> NAIStuck
        NAIStuck -> NAIStuck

-- | Dispatch a size-order evidence application frame under 'NeedEvalUse'.
inspectSizeOrdApp ::
    forall p r d.
    foreach (sig :: Sig) (g :: List Entry) (f :: Expr) (ev :: SizeOrdEv) ->
    WfCtx sig g ->
    HasType sig g f (TSizeArr p r) ->
    SizeOrdHas sig g ev p ->
    NeedEvalUse sig g f (TSizeArr p r) d ->
    NeedAutoInspect sig g (ESizeOrdApp f ev) r d
inspectSizeOrdApp sig g f ev wf fTy proof fUse = case f of
    ELet mpLet domLet rhsLet innerF -> case (fTy, fUse) of
        (TyLet kmp kdom rhsTy innerTy fresh idx, NEULive (TUOLet isQ gradeQ rhsUse innerUse su _)) ->
            case matchNeedEvalType sig (ETerm domLet : g) innerF (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy (NEULive innerUse) of
                Just Refl -> case (typeOfD sig (ETerm domLet : g) innerF innerTy, typeOfD sig g f fTy) of
                    (Is rLet, Is (TSizeArr _ rVal)) ->
                        let live = mkLiveLet rLet kmp kdom rhsTy innerTy fresh idx isQ gradeQ rhsUse innerUse su
                         in NAIStep (Is (ELet mpLet domLet rhsLet (ESizeOrdApp innerF (shiftSizeOrd Zero ev)))) (TNSLift (preserveNeedLiftSizeOrdApp sig g domLet rVal ev proof live))
                Nothing -> NAIStuck
        (TyLet KMultOne kdom rhsTy innerTy fresh idx, NEUSpent rv _ innerUse) ->
            case matchNeedEvalType sig (ETerm domLet : g) innerF (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy innerUse of
                Just Refl -> case typeOfD sig g f fTy of
                    Is (TSizeArr _ rVal) ->
                        NAIStep (Is (ELet TMultOne domLet rhsLet (ESizeOrdApp innerF (shiftSizeOrd Zero ev)))) (TNSLiftSpent (preserveNeedLiftSpentSizeOrdApp sig g domLet innerF rVal ev proof kdom rhsTy rv innerTy fresh idx Refl innerUse))
                Nothing -> NAIStuck
        _ -> NAIStuck
    ESizeOrdLam pLam body -> case (fTy, fUse) of
        (TySizeOrdLam predForm kp (Is rVal) _ bodyTy, NEULive (TUOSizeOrdLam bodyUse _)) ->
            case recoverMultTreeBudget sig (ESizeOrd pLam : g) body (ExtendCtx (SizeOrdEntry predForm kp) wf) bodyTy bodyUse of
                Just (RecoveredMultTree bodyTree (SCCons _ _ _ tailSub)) ->
                    case preserveNeedSizeOrdAppBetaTree sig g pLam rVal ev body proof bodyTy bodyTree of
                        Just liveStep -> NAIStep (Is (substE Zero (sizeOrdRepl ev) body)) (TNSSizeOrdBeta (widenLiveStep tailSub liveStep))
                        Nothing -> NAIStuck
                _ -> NAIStuck
    _ -> case inspectNeedAuto sig g f wf fTy fUse of
        NAIStep (Is f') fStep -> NAIStep (Is (ESizeOrdApp f' ev)) (TNSSizeOrdAppCong proof fStep)
        NAIDemand x q focus spine ready -> NAIDemand x (NCCoApp q) (DFocusSizeOrdApp focus) (LetSpineSizeOrdApp spine) (NCRCoApp ready)
        NAIAnswer _ -> NAIStuck
        NAIStuck -> NAIStuck

-- | Dispatch an ordinary constructor case frame under 'NeedEvalUse'.
inspectCaseOrd ::
    forall ks cs dCon ts hrT hrU ds da m.
    foreach (sig :: Sig) (g :: List Entry) (q :: Ty) (scrut :: Expr) (r :: Ty) (alts :: List Expr) ->
    WfCtx sig g ->
    HasKind sig g q (KVal TMultiplicity) ->
    Is m ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig dCon ks cs ->
    KArgs sig g ts ks [] ->
    RuntimeType sig g hrT r ->
    AltsOk sig g q alts cs ts hrT r ->
    HasType sig g scrut (tConApp dCon ts) ->
    NeedEvalUse sig g scrut (tConApp dCon ts) ds ->
    TypedAltsUsageOk sig g q alts cs ts hrU r da ->
    NeedAutoInspect sig g (ECase q scrut r alts) r (addCtx (scaleCtx m ds) da)
inspectCaseOrd sig g q scrut r alts wf kq isM@(Is m) gq decl@(LookupAlg ld' _) args kr arms scrutTy scrutUse armsUse = case scrut of
    ELet mpLet domLet rhsLet innerS -> case (scrutTy, scrutUse) of
        (TyLet kmp kdom rhsTy innerTy fresh idx, NEULive (TUOLet isQ gradeQ rhsUse innerUse su _)) ->
            case (matchNeedEvalType sig (ETerm domLet : g) innerS (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy (NEULive innerUse), algConsVal sig decl, conPartsKArgs ld' (typeOfD sig g scrut scrutTy) args) of
                (Just Refl, Is csVal, Is2 dVal tsVal) ->
                    case (typeOfD sig (ETerm domLet : g) innerS innerTy, recoverMultOrdArms sig g q alts csVal tsVal wf arms armsUse) of
                        (Is rLet, Just armTrees) ->
                            let live = mkLiveLet rLet kmp kdom rhsTy innerTy fresh idx isQ gradeQ rhsUse innerUse su
                             in case preserveNeedLiftCaseTree sig g domLet mpLet rhsLet innerS q m dVal tsVal r alts kq gq decl args kr arms armTrees live of
                                    Just lifted -> NAIStep (Is (ELet (floatedLetGrade q mpLet) domLet rhsLet (ECase (shiftTy Zero q) innerS (shiftTy Zero r) (shiftEs Zero alts)))) (TNSLift lifted)
                                    Nothing -> NAIStuck
                        _ -> NAIStuck
                _ -> NAIStuck
        (TyLet KMultOne kdom rhsTy innerTy fresh idx, NEUSpent rv _ innerUse) ->
            case (matchNeedEvalType sig (ETerm domLet : g) innerS (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy innerUse, algConsVal sig decl, conPartsKArgs ld' (typeOfD sig g scrut scrutTy) args) of
                (Just Refl, Is csVal, Is2 dVal tsVal) ->
                    case recoverMultOrdArms sig g q alts csVal tsVal wf arms armsUse of
                        Just armTrees ->
                            case preserveNeedLiftSpentCase sig g domLet rhsLet innerS q m dVal tsVal r alts kq gq decl args kr arms armTrees kdom rhsTy rv innerTy fresh idx Refl innerUse of
                                Just lifted -> NAIStep (Is (ELet TMultOne domLet rhsLet (ECase (shiftTy Zero q) innerS (shiftTy Zero r) (shiftEs Zero alts)))) (TNSLiftSpent lifted)
                                Nothing -> NAIStuck
                        Nothing -> NAIStuck
                _ -> NAIStuck
        _ -> NAIStuck
    ECon d i tsCon ord xs kos es -> case (scrutTy, scrutUse) of
        (TyCon ldCon lcCon kaCon slotsTy, NEULive scrutLive@(TUOCon ldUse lcUse slotsUse)) ->
            case tConAppInjKArgs d tsCon decl args Refl of
                ConAppEq -> case (lookupAlgUnique decl ldCon, lookupAlgUnique decl ldUse) of
                    (AlgEq Refl Refl, AlgEq Refl Refl) ->
                        case (lookupUnique lcCon lcUse, algConsVal sig decl) of
                            (Refl, Is csVal) -> case lookupVal csVal lcCon of
                                Is (MkCon slots) -> case inspectConSlots sig g slots xs kos es (tyArgs (revTys tsCon)) wf slotsTy slotsUse of
                                    CSReady eReady _ ->
                                        let fullTy = TyCase kq scrutTy decl args kr arms
                                            fullUse = TUOCase isM gq decl scrutLive armsUse
                                         in case (lookupAlts alts arms lcCon, recoverMultTreeBudget sig g (ECase q scrut r alts) wf fullTy fullUse) of
                                                (LookupAlt (Is arm) armLookup, Just (RecoveredMultTree tree sub)) ->
                                                    case evalTypedNeedStep (TNSCase (Is sig) (Is g) (Is q) (Is d) (Is i) (Is tsCon) (Is ord) (Is xs) (Is kos) (Is es) (Is r) (Is alts) fullTy tree eReady armLookup) of
                                                        stepEval -> NAIStep (Is (applyOrd ord arm xs kos es)) (TNSLiftSpent (widenEvalStep sub stepEval))
                                                _ -> NAIStuck
                                    CSFloat (Is domF) (Is _) (Is rhsF) (Is fs) fl ->
                                        case preserveNeedLiftConFieldTree sig g domF d i slots tsCon xs kos es ldCon lcCon kaCon slotsTy fl of
                                            Just lifted ->
                                                NAIStep
                                                    (Is (ECase q (ELet TMultMany domF rhsF (ECon d i (shiftTys Zero tsCon) (slotOrder slots) (shiftTys Zero xs) (shiftRArgs Zero kos) fs)) r alts))
                                                    (TNSCaseScrut isM kq gq decl args kr arms armsUse (TNSLift lifted))
                                            Nothing -> NAIStuck
                                    CSStep (Is fs) st ->
                                        NAIStep
                                            (Is (ECase q (ECon d i tsCon (slotOrder slots) xs kos fs) r alts))
                                            (TNSCaseScrut isM kq gq decl args kr arms armsUse (TNSConField (Is slots) ldCon lcCon kaCon st))
                                    CSStuck -> NAIStuck
    _ -> case inspectNeedAuto sig g scrut wf scrutTy scrutUse of
        NAIStep (Is s') sStep -> NAIStep (Is (ECase q s' r alts)) (TNSCaseScrut isM kq gq decl args kr arms armsUse sStep)
        NAIDemand x qCtx focus spine ready -> NAIDemand x (NCCase qCtx (eraseTerms alts)) (DFocusCase focus) (LetSpineCase spine) (NCRCase ready)
        NAIAnswer _ -> NAIStuck
        NAIStuck -> NAIStuck

-- | Dispatch a matchability case frame under 'NeedEvalUse'.
inspectCaseMatch ::
    forall hr q ds dy dn.
    foreach (sig :: Sig) (g :: List Entry) (scrut :: Expr) (r :: Ty) (yes :: Expr) (no :: Expr) ->
    WfCtx sig g ->
    Is q ->
    RuntimeType sig g hr r ->
    HasType sig g scrut TMatchability ->
    HasType sig g yes r ->
    HasType sig g no r ->
    NeedEvalUse sig g scrut TMatchability ds ->
    TypedUsageOk sig g yes r dy ->
    TypedUsageOk sig g no r dn ->
    NeedAutoInspect sig g (ECaseMatch scrut r yes no) r (addCtx (scaleCtx q ds) (supCtx dy dn))
inspectCaseMatch sig g scrut r yes no wf isQ@(Is q) kr scrutTy yesTy noTy scrutUse yesUse noUse = case scrut of
    ELet mpLet domLet rhsLet innerS -> case (scrutTy, scrutUse) of
        (TyLet kmp kdom rhsTy innerTy fresh idx, NEULive (TUOLet isP gradeP rhsUse innerUse su _)) ->
            case ( matchNeedEvalType sig (ETerm domLet : g) innerS (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy (NEULive innerUse)
                 , recoverMultTreeBudget sig g yes wf yesTy yesUse
                 , recoverMultTreeBudget sig g no wf noTy noUse
                 ) of
                (Just Refl, Just (RecoveredMultTree yesTree yesSub), Just (RecoveredMultTree noTree noSub)) ->
                    case typeOfD sig (ETerm domLet : g) innerS innerTy of
                        Is rLet ->
                            let live = mkLiveLet rLet kmp kdom rhsTy innerTy fresh idx isP gradeP rhsUse innerUse su
                             in case q of
                                    MOne -> case preserveNeedLiftCaseMatchTree sig g domLet r yes no MOne KMultOne MOOne kr yesTy noTy yesTree noTree live of
                                        Just lifted ->
                                            case sameLenR (scaleCtxLen MOne (needEvalUseLen scrutUse)) of
                                                Is sVal ->
                                                    let lenYN = sameLenTrans (sameLenSym (typedUsageLen yesUse)) (typedUsageLen noUse)
                                                        wideSub = subCtxAdd (subCtxRefl sVal) (subCtxSupLub (subCtxTrans yesSub (subCtxSupL lenYN)) (subCtxTrans noSub (subCtxSupR lenYN)))
                                                     in NAIStep (Is (ELet (floatedLetGrade TMultOne mpLet) domLet rhsLet (ECaseMatch innerS (shiftTy Zero r) (shiftE Zero yes) (shiftE Zero no)))) (TNSLift (widenLiveStep wideSub lifted))
                                        Nothing -> NAIStuck
                                    MMany -> case preserveNeedLiftCaseMatchTree sig g domLet r yes no MMany KMultMany MOMany kr yesTy noTy yesTree noTree live of
                                        Just lifted ->
                                            case sameLenR (scaleCtxLen MMany (needEvalUseLen scrutUse)) of
                                                Is sVal ->
                                                    let lenYN = sameLenTrans (sameLenSym (typedUsageLen yesUse)) (typedUsageLen noUse)
                                                        wideSub = subCtxAdd (subCtxRefl sVal) (subCtxSupLub (subCtxTrans yesSub (subCtxSupL lenYN)) (subCtxTrans noSub (subCtxSupR lenYN)))
                                                     in NAIStep (Is (ELet (floatedLetGrade TMultMany mpLet) domLet rhsLet (ECaseMatch innerS (shiftTy Zero r) (shiftE Zero yes) (shiftE Zero no)))) (TNSLift (widenLiveStep wideSub lifted))
                                        Nothing -> NAIStuck
                                    _ -> NAIStuck
                _ -> NAIStuck
        (TyLet KMultOne kdom rhsTy innerTy fresh idx, NEUSpent rv _ innerUse) ->
            case ( matchNeedEvalType sig (ETerm domLet : g) innerS (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy innerUse
                 , recoverMultTreeBudget sig g yes wf yesTy yesUse
                 , recoverMultTreeBudget sig g no wf noTy noUse
                 ) of
                (Just Refl, Just (RecoveredMultTree yesTree yesSub), Just (RecoveredMultTree noTree noSub)) ->
                    case preserveNeedLiftSpentCaseMatch sig g domLet innerS r yes no q kr yesTy noTy yesTree noTree kdom rhsTy rv innerTy fresh idx Refl innerUse of
                        Just lifted ->
                            case sameLenR (scaleCtxLen q (needEvalUseLen scrutUse)) of
                                Is sVal ->
                                    let lenYN = sameLenTrans (sameLenSym (typedUsageLen yesUse)) (typedUsageLen noUse)
                                        wideSub = subCtxAdd (subCtxRefl sVal) (subCtxSupLub (subCtxTrans yesSub (subCtxSupL lenYN)) (subCtxTrans noSub (subCtxSupR lenYN)))
                                     in NAIStep (Is (ELet TMultOne domLet rhsLet (ECaseMatch innerS (shiftTy Zero r) (shiftE Zero yes) (shiftE Zero no)))) (TNSLiftSpent (widenEvalStep wideSub lifted))
                        Nothing -> NAIStuck
                _ -> NAIStuck
        _ -> NAIStuck
    EMatch Matchable -> case scrutUse of
        NEULive sLive ->
            NAIStep (Is yes) (TNSCaseMatch (Is sig) (Is g) (Is Matchable) (Is yes) (Is no) (TyCaseMatch scrutTy kr yesTy noTy) (TUOCaseMatch isQ sLive yesUse noUse))
    EMatch Unmatchable -> case scrutUse of
        NEULive sLive ->
            NAIStep (Is no) (TNSCaseMatch (Is sig) (Is g) (Is Unmatchable) (Is yes) (Is no) (TyCaseMatch scrutTy kr yesTy noTy) (TUOCaseMatch isQ sLive yesUse noUse))
    _ -> case inspectNeedAuto sig g scrut wf scrutTy scrutUse of
        NAIStep (Is s') sStep -> NAIStep (Is (ECaseMatch s' r yes no)) (TNSCaseMatchScrut isQ kr yesTy noTy yesUse noUse sStep)
        NAIDemand x qCtx focus spine ready -> NAIDemand x (NCCase qCtx [eraseTerm yes, eraseTerm no]) (DFocusCaseMatch focus) (LetSpineCaseMatch spine) (NCRCase ready)
        NAIAnswer _ -> NAIStuck
        NAIStuck -> NAIStuck

-- | Dispatch a literal case frame under 'NeedEvalUse'.
inspectCaseLit ::
    forall p hr q ds da.
    foreach (sig :: Sig) (g :: List Entry) (scrut :: Expr) (r :: Ty) (ks :: List PrimLit) (arms :: List Expr) (def :: Expr) ->
    WfCtx sig g ->
    Is q ->
    RuntimeType sig g hr r ->
    validKeys p ks :~: True ->
    LitBranches sig (ETerm (TPrim p) : g) ks arms (shiftTy Zero r) ->
    HasType sig (ETerm (TPrim p) : g) def (shiftTy Zero r) ->
    HasType sig g scrut (TPrim p) ->
    NeedEvalUse sig g scrut (TPrim p) ds ->
    TypedLitAltsUsageOk sig g p q ks arms def r da ->
    NeedAutoInspect sig g (ECaseLit scrut r ks arms def) r (addCtx (scaleCtx q ds) da)
inspectCaseLit sig g scrut r ks arms def wf isQ@(Is q) kr valid branches defTy scrutTy scrutUse armsUse = case scrut of
    ELet mpLet domLet rhsLet innerS -> case (scrutTy, scrutUse) of
        (TyLet kmp kdom rhsTy innerTy fresh idx, NEULive (TUOLet isP gradeP rhsUse innerUse su _)) ->
            case (matchNeedEvalType sig (ETerm domLet : g) innerS (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy (NEULive innerUse), typeOfD sig g scrut scrutTy) of
                (Just Refl, Is (TPrim pVal)) ->
                    case (typeOfD sig (ETerm domLet : g) innerS innerTy, recoverMultLitArmsFull sig g pVal arms def (ExtendCtx (TermEntry (SomeRuntimeType (primitiveResult pVal))) wf) branches defTy armsUse) of
                        (Is rLet, Just armTrees) ->
                            let live = mkLiveLet rLet kmp kdom rhsTy innerTy fresh idx isP gradeP rhsUse innerUse su
                             in case q of
                                    MOne -> case preserveNeedLiftCaseLitTree sig g domLet pVal r arms def MOne KMultOne MOOne kr valid branches defTy armTrees live of
                                        Just lifted -> NAIStep (Is (ELet (floatedLetGrade TMultOne mpLet) domLet rhsLet (ECaseLit innerS (shiftTy Zero r) ks (shiftEs (Succ Zero) arms) (shiftE (Succ Zero) def)))) (TNSLift lifted)
                                        Nothing -> NAIStuck
                                    MMany -> case preserveNeedLiftCaseLitTree sig g domLet pVal r arms def MMany KMultMany MOMany kr valid branches defTy armTrees live of
                                        Just lifted -> NAIStep (Is (ELet (floatedLetGrade TMultMany mpLet) domLet rhsLet (ECaseLit innerS (shiftTy Zero r) ks (shiftEs (Succ Zero) arms) (shiftE (Succ Zero) def)))) (TNSLift lifted)
                                        Nothing -> NAIStuck
                                    _ -> NAIStuck
                        _ -> NAIStuck
                _ -> NAIStuck
        (TyLet KMultOne kdom rhsTy innerTy fresh idx, NEUSpent rv _ innerUse) ->
            case (matchNeedEvalType sig (ETerm domLet : g) innerS (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy innerUse, typeOfD sig g scrut scrutTy) of
                (Just Refl, Is (TPrim pVal)) ->
                    case recoverMultLitArmsFull sig g pVal arms def (ExtendCtx (TermEntry (SomeRuntimeType (primitiveResult pVal))) wf) branches defTy armsUse of
                        Just armTrees ->
                            case preserveNeedLiftSpentCaseLit sig g domLet innerS pVal r arms def q kr valid branches defTy armTrees kdom rhsTy rv innerTy fresh idx Refl innerUse of
                                Just lifted -> NAIStep (Is (ELet TMultOne domLet rhsLet (ECaseLit innerS (shiftTy Zero r) ks (shiftEs (Succ Zero) arms) (shiftE (Succ Zero) def)))) (TNSLiftSpent lifted)
                                Nothing -> NAIStuck
                        Nothing -> NAIStuck
                _ -> NAIStuck
        _ -> NAIStuck
    ELit l -> case (scrutTy, scrutUse) of
        (TyLit, NEULive (TUOLit _)) ->
            case recoverMultLitArmsFull sig g (litType l) arms def (ExtendCtx (TermEntry (SomeRuntimeType (primitiveResult (litType l)))) wf) branches defTy armsUse of
                Just armTrees ->
                    case preserveNeedCaseLitTree sig g q l r ks arms def branches defTy armTrees of
                        Just liveStep -> NAIStep (Is (substE Zero (termRepl (ELit l)) (branchAt (findLit l ks) arms def))) (TNSCaseLit liveStep)
                        Nothing -> NAIStuck
                Nothing -> NAIStuck
    _ -> case inspectNeedAuto sig g scrut wf scrutTy scrutUse of
        NAIStep (Is s') sStep -> NAIStep (Is (ECaseLit s' r ks arms def)) (TNSCaseLitScrut isQ kr valid branches defTy armsUse sStep)
        NAIDemand x qCtx focus spine ready -> NAIDemand x (NCCaseLit qCtx ks (eraseTerms arms) (eraseTerm def)) (DFocusCaseLit focus) (LetSpineCaseLit spine) (NCRCaseLit ready)
        NAIAnswer _ -> NAIStuck
        NAIStuck -> NAIStuck

-- | Dispatch a Solo case frame under 'NeedEvalUse'.
inspectCaseSolo ::
    forall q pm a hr r dp da.
    foreach (sig :: Sig) (g :: List Entry) (prod :: Expr) (arm :: Expr) ->
    WfCtx sig g ->
    SoloArmMult q ->
    Is pm ->
    MultOfTy (lenCtx g) q pm ->
    HasType sig g prod (TSolo a) ->
    HasType sig g arm (TArr ModeP unmatchableTy q TypeHeadLifted hr a r) ->
    RuntimeType sig g hr r ->
    NeedEvalUse sig g prod (TSolo a) dp ->
    TypedUsageOk sig g arm (TArr ModeP unmatchableTy q TypeHeadLifted hr a r) da ->
    NeedAutoInspect sig g (ECaseSolo prod arm) r (addCtx da (scaleCtx pm dp))
inspectCaseSolo sig g prod arm wf solo isPm@(Is pm) grade prodTy armTy kr prodUse armUse = case prod of
    ELet mpLet domLet rhsLet innerP -> case (prodTy, prodUse) of
        (TyLet kmp kdom rhsTy innerTy fresh idx, NEULive (TUOLet isQ gradeQ rhsUse innerUse su _)) ->
            case (matchNeedEvalType sig (ETerm domLet : g) innerP (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy (NEULive innerUse), recoverMultTreeBudget sig g arm wf armTy armUse) of
                (Just Refl, Just (RecoveredMultTree armTree armSub)) ->
                    case (typeOfD sig (ETerm domLet : g) innerP innerTy, typeOfD sig g arm armTy) of
                        (Is rLet, Is (TArr _ _ qVal _ _ _ rVal)) ->
                            let live = mkLiveLet rLet kmp kdom rhsTy innerTy fresh idx isQ gradeQ rhsUse innerUse su
                             in case preserveNeedLiftCaseSoloTree sig g domLet arm rVal pm solo grade armTy kr armTree live of
                                    Just lifted ->
                                        case sameLenR (scaleCtxLen pm (needEvalUseLen prodUse)) of
                                            Is spVal ->
                                                let wideSub = subCtxAdd armSub (subCtxRefl spVal)
                                                 in NAIStep (Is (ELet (floatedLetGrade qVal mpLet) domLet rhsLet (ECaseSolo innerP (shiftE Zero arm)))) (TNSLift (widenLiveStep wideSub lifted))
                                    Nothing -> NAIStuck
                _ -> NAIStuck
        (TyLet KMultOne kdom rhsTy innerTy fresh idx, NEUSpent rv _ innerUse) ->
            case (matchNeedEvalType sig (ETerm domLet : g) innerP (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy innerUse, recoverMultTreeBudget sig g arm wf armTy armUse) of
                (Just Refl, Just (RecoveredMultTree armTree armSub)) ->
                    case typeOfD sig g arm armTy of
                        Is (TArr _ _ _ _ _ _ rVal) ->
                            case preserveNeedLiftSpentCaseSolo sig g domLet innerP arm rVal pm solo grade armTy kr armTree kdom rhsTy rv innerTy fresh idx Refl innerUse of
                                Just lifted ->
                                    case sameLenR (scaleCtxLen pm (needEvalUseLen prodUse)) of
                                        Is spVal ->
                                            let wideSub = subCtxAdd armSub (subCtxRefl spVal)
                                             in NAIStep (Is (ELet TMultOne domLet rhsLet (ECaseSolo innerP (shiftE Zero arm)))) (TNSLiftSpent (widenEvalStep wideSub lifted))
                                Nothing -> NAIStuck
                _ -> NAIStuck
        _ -> NAIStuck
    ESolo field -> case (prodTy, prodUse) of
        (TySolo ka fieldTy, NEULive (TUOSolo fieldUse)) ->
            case (typeOfD sig g arm armTy, recoverMultTreeBudget sig g field wf fieldTy fieldUse) of
                (Is (TArr _ _ qVal _ hrVal aVal rVal), Just (RecoveredMultTree fieldTree fieldSub)) ->
                    case preserveNeedCaseSoloValueTree sig g qVal pm aVal rVal field solo grade ka kr fieldTy fieldTree armTy armUse of
                        Just liveStep ->
                            case sameLenR (typedUsageLen armUse) of
                                Is daVal ->
                                    let wideSub = subCtxAdd (subCtxRefl daVal) (subCtxScaleBF pm pm (typedUsageBF (multTreeUsage fieldTree)) SMRefl fieldSub)
                                     in NAIStep (Is (ELet TMultOne (TArr ModeP unmatchableTy qVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) hrVal aVal rVal) arm (EApp (EVar Zero) (shiftE Zero field)))) (TNSLift (widenLiveStep wideSub liveStep))
                        Nothing -> NAIStuck
                _ -> NAIStuck
    _ -> case inspectNeedAuto sig g prod wf prodTy prodUse of
        NAIStep (Is p') pStep -> NAIStep (Is (ECaseSolo p' arm)) (TNSCaseSoloScrut isPm solo grade armTy kr armUse pStep)
        NAIDemand x qCtx focus spine ready -> NAIDemand x (NCApp qCtx (eraseTerm arm)) (DFocusCaseSolo focus) (LetSpineCaseSolo spine) (NCRApp ready)
        NAIAnswer _ -> NAIStuck
        NAIStuck -> NAIStuck

-- | Dispatch a primitive integer addition frame under 'NeedEvalUse'.
inspectIntAdd ::
    forall da db.
    foreach (sig :: Sig) (g :: List Entry) (w :: IntWidth) (a :: Expr) (b :: Expr) ->
    WfCtx sig g ->
    HasType sig g a (TPrim PInt) ->
    HasType sig g b (TPrim PInt) ->
    NeedEvalUse sig g a (TPrim PInt) da ->
    TypedUsageOk sig g b (TPrim PInt) db ->
    NeedAutoInspect sig g (EIntAdd w a b) (TPrim PInt) (addCtx (scaleCtx MMany da) (scaleCtx MMany db))
inspectIntAdd sig g w a b wf aTy bTy aUse bUse = case a of
    ELet mpLet domLet rhsLet innerA -> case (aTy, aUse) of
        (TyLet kmp kdom rhsTy innerTy fresh idx, NEULive (TUOLet isQ gradeQ rhsUse innerUse su _)) ->
            case (matchNeedEvalType sig (ETerm domLet : g) innerA (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy (NEULive innerUse), recoverMultTreeBudget sig g b wf bTy bUse) of
                (Just Refl, Just (RecoveredMultTree bTree bSub)) ->
                    case (typeOfD sig (ETerm domLet : g) innerA innerTy, sameLenR (scaleCtxLen MMany (needEvalUseLen aUse))) of
                        (Is rLet, Is saVal) ->
                            let live = mkLiveLet rLet kmp kdom rhsTy innerTy fresh idx isQ gradeQ rhsUse innerUse su
                                wideSub = subCtxAdd (subCtxRefl saVal) (subCtxScaleBF MMany MMany (typedUsageBF (multTreeUsage bTree)) SMRefl bSub)
                             in case preserveNeedLiftIntAddLeftTree sig g domLet b bTy bTree live of
                                    Just lifted ->
                                        NAIStep (Is (ELet TMultMany domLet rhsLet (EIntAdd w innerA (shiftE Zero b)))) (TNSLift (widenLiveStep wideSub lifted))
                                    Nothing -> NAIStuck
                _ -> NAIStuck
        (TyLet KMultOne kdom rhsTy innerTy fresh idx, NEUSpent rv _ innerUse) ->
            case (matchNeedEvalType sig (ETerm domLet : g) innerA (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy innerUse, recoverMultTreeBudget sig g b wf bTy bUse) of
                (Just Refl, Just (RecoveredMultTree bTree bSub)) ->
                    case sameLenR (scaleCtxLen MMany (needEvalUseLen aUse)) of
                        Is saVal ->
                            let wideSub = subCtxAdd (subCtxRefl saVal) (subCtxScaleBF MMany MMany (typedUsageBF (multTreeUsage bTree)) SMRefl bSub)
                             in case preserveNeedLiftSpentIntAddLeft sig g domLet innerA b bTy bTree kdom rhsTy rv innerTy fresh idx Refl innerUse of
                                    Just lifted ->
                                        NAIStep (Is (ELet TMultOne domLet rhsLet (EIntAdd w innerA (shiftE Zero b)))) (TNSLiftSpent (widenEvalStep wideSub lifted))
                                    Nothing -> NAIStuck
                _ -> NAIStuck
        _ -> NAIStuck
    ELit (LInt n) -> case aUse of
        NEULive (TUOLit _) -> inspectIntAddRight sig g w n b wf bTy (NEULive bUse)
    _ -> case inspectNeedAuto sig g a wf aTy aUse of
        NAIStep (Is a') aStep -> NAIStep (Is (EIntAdd w a' b)) (TNSIntAddLeft bTy bUse aStep)
        NAIDemand x qCtx focus spine ready -> NAIDemand x (NCIntAddLeft w qCtx (eraseTerm b)) (DFocusIntAddLeft focus) (LetSpineIntAddLeft spine) (NCRIntAddLeft ready)
        NAIAnswer _ -> NAIStuck
        NAIStuck -> NAIStuck

-- | Dispatch the right operand of 'EIntAdd' once the left is an integer literal.
inspectIntAddRight ::
    forall db.
    foreach (sig :: Sig) (g :: List Entry) (w :: IntWidth) (n :: Signed) (b :: Expr) ->
    WfCtx sig g ->
    HasType sig g b (TPrim PInt) ->
    NeedEvalUse sig g b (TPrim PInt) db ->
    NeedAutoInspect sig g (EIntAdd w (ELit (LInt n)) b) (TPrim PInt) (addCtx (scaleCtx MMany (zeroCtx g)) (scaleCtx MMany db))
inspectIntAddRight sig g w n b wf bTy bUse = case b of
    ELet mpLet domLet rhsLet innerB -> case (bTy, bUse) of
        (TyLet kmp kdom rhsTy innerTy fresh idx, NEULive (TUOLet isQ gradeQ rhsUse innerUse su _)) ->
            case matchNeedEvalType sig (ETerm domLet : g) innerB (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy (NEULive innerUse) of
                Just Refl -> case typeOfD sig (ETerm domLet : g) innerB innerTy of
                    Is rLet ->
                        let live = mkLiveLet rLet kmp kdom rhsTy innerTy fresh idx isQ gradeQ rhsUse innerUse su
                         in NAIStep (Is (ELet TMultMany domLet rhsLet (EIntAdd w (ELit (LInt n)) innerB))) (TNSLift (preserveNeedLiftIntAddRight g domLet n live))
                Nothing -> NAIStuck
        (TyLet KMultOne kdom rhsTy innerTy fresh idx, NEUSpent rv _ innerUse) ->
            case matchNeedEvalType sig (ETerm domLet : g) innerB (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) innerTy innerUse of
                Just Refl ->
                    NAIStep (Is (ELet TMultOne domLet rhsLet (EIntAdd w (ELit (LInt n)) innerB))) (TNSLiftSpent (preserveNeedLiftSpentIntAddRight sig g domLet n innerB kdom rhsTy rv innerTy fresh idx Refl innerUse))
                Nothing -> NAIStuck
        _ -> NAIStuck
    ELit (LInt m) -> case bUse of
        NEULive (TUOLit _) -> NAIStep (Is (ELit (LInt (addMachineInt w n m)))) (TNSIntAddValues (Is g) (Is w) (Is n) (Is m))
    _ -> case inspectNeedAuto sig g b wf bTy bUse of
        NAIStep (Is b') bStep -> NAIStep (Is (EIntAdd w (ELit (LInt n)) b')) (TNSIntAddRight (Is g) bStep)
        NAIDemand x qCtx focus spine ready -> NAIDemand x (NCIntAddRight w n qCtx) (DFocusIntAddRight focus) (LetSpineIntAddRight spine) (NCRIntAddRight ready)
        NAIAnswer _ -> NAIStuck
        NAIStuck -> NAIStuck

-- | Dispatch a live let binding (administrative RHS lift, body step, force, or deep dereference).
inspectLiveLet ::
    forall p r dr u0 db.
    foreach (sig :: Sig) (g :: List Entry) (mp :: Ty) (dom :: Ty) (rhs :: Expr) (body :: Expr) ->
    WfCtx sig g ->
    HasKind sig g mp (KVal TMultiplicity) ->
    HasKind sig g dom KType ->
    HasType sig g rhs dom ->
    HasType sig (ETerm dom : g) body r ->
    FreshTy Zero r ->
    LetIndexOk mp body ->
    Is p ->
    MultOfTy (lenCtx g) mp p ->
    TypedUsageOk sig g rhs dom dr ->
    NeedEvalUse sig (ETerm dom : g) body r (u0 : db) ->
    SubUsage u0 (UMult p) ->
    LetTermVarOk p body ->
    NeedAutoInspect sig g (ELet mp dom rhs body) (lowerTy r) (addCtx db (scaleCtx p dr))
inspectLiveLet sig g mp dom rhs body wf kmp kdom rhsTy bodyTy fresh idx isP@(Is p) grade rhsUse bodyUse su ltv =
    case rhs of
        ELet mq dom2 rhs2 body2 -> case (rhsTy, rhsUse, collapseLiveNeedEvalUse bodyUse) of
            (TyLet kmq kdom2 rhs2Ty body2Ty fresh2 idx2, TUOLet isQ gradeQ rhs2Use body2Use su2 _, Just bodyLive) ->
                case ( matchNeedEvalType sig (ETerm dom2 : g) body2 (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom2))) wf) body2Ty (NEULive body2Use)
                     , recoverMultTreeBudget sig (ETerm dom : g) body (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) bodyTy bodyLive
                     ) of
                    (Just Refl, Just (RecoveredMultTree bodyTree (SCCons _ u0Old headSub tailSub))) ->
                        case (typeOfD sig (ETerm dom2 : g) body2 body2Ty, typeOfD sig (ETerm dom : g) body bodyTy) of
                            (Is r2, Is rVal) ->
                                let liveInner = mkLiveLet r2 kmq kdom2 rhs2Ty body2Ty fresh2 idx2 isQ gradeQ rhs2Use body2Use su2
                                 in case preserveNeedLiftTree sig g mp p dom dom2 body rVal kmp grade kdom bodyTy fresh idx bodyTree (subUsageTrans u0Old headSub su) liveInner of
                                        Just lifted ->
                                            case sameLenR (scaleCtxLen p (typedUsageLen rhsUse)) of
                                                Is srVal ->
                                                    let wideSub = subCtxAdd tailSub (subCtxRefl srVal)
                                                     in NAIStep (Is (ELet (floatedLetGrade mp mq) dom2 rhs2 (ELet (shiftTy Zero mp) (shiftTy Zero dom) body2 (shiftE (Succ Zero) body)))) (TNSLift (widenLiveStep wideSub lifted))
                                        Nothing -> NAIStuck
                    _ -> NAIStuck
            _ -> NAIStuck
        _ -> case inspectNeedAuto sig (ETerm dom : g) body (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) bodyTy bodyUse of
            NAIAnswer ans -> NAIAnswer (AnsLet ans)
            NAIStep (Is body') bodyStep -> case letIndexDec mp body' of
                Just idx' -> NAIStep (Is (ELet mp dom rhs body')) (TNSLetBodyLive isP kmp kdom rhsTy fresh grade rhsUse su idx' bodyStep)
                Nothing -> NAIStuck
            NAIDemand (Succ x') q focus spine ready ->
                NAIDemand x' (NCLet (eraseTerm rhs) q) (DFocusLet focus) (LetSpineLet spine) (NCRLet ready)
            NAIDemand Zero q focus spine ready ->
                case inspectNeedAuto sig g rhs wf rhsTy (NEULive rhsUse) of
                    NAIAnswer (AnsVal rv) ->
                        case recoverMultTreeBudget sig g rhs wf rhsTy rhsUse of
                            Just (RecoveredMultTree valTree valSub) ->
                                case (mp, grade) of
                                    (TMultOne, MOOne) ->
                                        case preserveNeedDeepDerefEval sig g dom rhs body q focus ready (TyLet kmp kdom rhsTy bodyTy fresh idx) valTree bodyUse su rv of
                                            Just derefStep ->
                                                case (needEvalUseLen bodyUse, scaleOneCtxLocal (typedUsageLen rhsUse)) of
                                                    (SameLenCons _ _ lenB, Refl) ->
                                                        case sameLenR lenB of
                                                            Is dbVal ->
                                                                let wideSub = subCtxAdd (subCtxRefl dbVal) valSub
                                                                 in NAIStep (Is (ELet TMultOne dom rhs (replaceDeepFocusHead q body (shiftE Zero rhs)))) (TNSDerefOneEval (Is q) (widenEvalStep wideSub derefStep))
                                            Nothing -> NAIStuck
                                    (TMultMany, MOMany) ->
                                        case preserveManyNeedDeepDerefEval sig g dom rhs body q focus ready (TyLet kmp kdom rhsTy bodyTy fresh idx) valTree bodyUse rv of
                                            Just derefStep ->
                                                case needEvalUseLen bodyUse of
                                                    SameLenCons _ _ lenB -> case sameLenR lenB of
                                                        Is dbVal ->
                                                            let wideSub = subCtxAdd (subCtxRefl dbVal) (subCtxScaleBF MMany MMany (typedUsageBF (multTreeUsage valTree)) SMRefl valSub)
                                                             in NAIStep (Is (ELet TMultMany dom rhs (replaceDeepFocusHead q body (shiftE Zero rhs)))) (TNSDerefManyEval (Is q) (widenEvalStep wideSub derefStep))
                                            Nothing -> NAIStuck
                                    _ -> NAIStuck
                            Nothing -> NAIStuck
                    NAIAnswer (AnsLet _) -> NAIStuck
                    NAIStep (Is rhs') rhsStep -> case evalTypedNeedStep rhsStep of
                        NeedEvalStep rhsTy' rhsUse' rhsSub rhsEdge -> case collapseLiveNeedEvalUse rhsUse' of
                            Just rhsLive' ->
                                let forceStep = preserveNeedBodyForceEval sig g mp p dom rhs rhs' body q spine ready kmp kdom bodyTy fresh idx grade bodyUse su ltv (LiveNeedStep rhsTy' rhsLive' rhsSub rhsEdge)
                                 in NAIStep (Is (ELet mp dom rhs' body)) (TNSForceEval forceStep)
                            Nothing -> NAIStuck
                    NAIDemand xRhs qRhs focusRhs spineRhs readyRhs ->
                        NAIDemand xRhs (NCLetRhs qRhs q) (DFocusLetRhs focusRhs spine) (LetSpineRhs spineRhs spine) (NCRLetRhs readyRhs ready)
                    NAIStuck -> NAIStuck
            NAIStuck -> NAIStuck
  where
    scaleOneCtxLocal :: SameLen h d0 -> scaleCtx MOne d0 :~: d0
    scaleOneCtxLocal SameLenNil = Refl
    scaleOneCtxLocal (SameLenCons _ u rest) = case (scaleOneUsageLocal u, scaleOneCtxLocal rest) of
        (Refl, Refl) -> Refl

    scaleOneUsageLocal :: foreach (u :: Usage) -> uScale MOne u :~: u
    scaleOneUsageLocal UZero = Refl
    scaleOneUsageLocal UBot = Refl
    scaleOneUsageLocal (UMult MOne) = Refl
    scaleOneUsageLocal (UMult MMany) = Refl
    scaleOneUsageLocal (UMult (MVar _)) = Refl
    scaleOneUsageLocal (UMult (MMul _ _)) = Refl

-- ---------------------------------------------------------------------------
-- 3. Unified automatic single-step dispatcher
-- ---------------------------------------------------------------------------

-- | Automatically inspect a well-typed expression under 'NeedEvalUse'.
inspectNeedAuto ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfCtx sig g ->
    HasType sig g e a ->
    NeedEvalUse sig g e a d ->
    NeedAutoInspect sig g e a d
inspectNeedAuto sig g e wf ty use0 =
    case collapseLiveNeedEvalUse use0 of
        Just live -> inspectNeedAutoCore sig g e wf ty (NEULive live)
        Nothing -> inspectNeedAutoCore sig g e wf ty use0

-- | Core structural dispatcher after collapsing spent-free 'NeedEvalUse' trees to 'NEULive'.
inspectNeedAutoCore ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfCtx sig g ->
    HasType sig g e a ->
    NeedEvalUse sig g e a d ->
    NeedAutoInspect sig g e a d
inspectNeedAutoCore sig g e wf ty use = case e of
    EVar x -> NAIDemand x NCHole (DFocusVar x) LetSpineVar NCRHole
    ELam _ _ _ _ -> NAIAnswer (AnsVal RVLam)
    ELamR _ _ _ _ _ -> NAIAnswer (AnsVal RVLam)
    ETLam _ _ _ -> NAIAnswer (AnsVal RVBox)
    ECoLam _ _ _ -> NAIAnswer (AnsVal RVCoLam)
    ECoLamR _ _ _ -> NAIAnswer (AnsVal RVCoLam)
    ESizeOrdLam _ _ -> NAIAnswer (AnsVal RVCoLam)
    ELit _ -> NAIAnswer (AnsVal RVLit)
    EMatch _ -> NAIAnswer (AnsVal (RVCon ReadyEnd))
    EMultOne -> NAIAnswer (AnsVal (RVCon ReadyEnd))
    EMultMany -> NAIAnswer (AnsVal (RVCon ReadyEnd))
    EMultMul _ _ -> NAIAnswer (AnsVal (RVCon (ReadyLazy LazyTm (ReadyLazy LazyTm ReadyEnd))))
    ESolo _ -> NAIAnswer (AnsVal RVLam)
    EFix aFix body -> case (ty, use) of
        (TyFix _ _, NEULive liveUse) -> NAIStep (Is (ELet TMultMany aFix (EFix aFix body) body)) (TNSFix (Is aFix) ty liveUse)
    ECon dCon iCon tsCon _ xs kos es -> case (ty, use) of
        (TyCon ldCon lcCon kaCon slotsTy, NEULive (TUOCon ldUse lcUse slotsUse)) ->
            case (lookupAlgUnique ldCon ldUse, algConsVal sig ldCon) of
                (AlgEq Refl Refl, Is csVal) -> case lookupUnique lcCon lcUse of
                    Refl -> case lookupVal csVal lcCon of
                        Is (MkCon slots) -> case inspectConSlots sig g slots xs kos es (tyArgs (revTys tsCon)) wf slotsTy slotsUse of
                            CSReady _ rReady -> NAIAnswer (AnsVal (RVCon rReady))
                            CSFloat (Is domF) (Is _) (Is rhsF) (Is fs) fl ->
                                case preserveNeedLiftConFieldTree sig g domF dCon iCon slots tsCon xs kos es ldCon lcCon kaCon slotsTy fl of
                                    Just lifted -> NAIStep (Is (ELet TMultMany domF rhsF (ECon dCon iCon (shiftTys Zero tsCon) (slotOrder slots) (shiftTys Zero xs) (shiftRArgs Zero kos) fs))) (TNSLift lifted)
                                    Nothing -> NAIStuck
                            CSStep (Is fs) st -> NAIStep (Is (ECon dCon iCon tsCon (slotOrder slots) xs kos fs)) (TNSConField (Is slots) ldCon lcCon kaCon st)
                            CSStuck -> NAIStuck
    EApp f arg -> case (ty, use) of
        (TyApp fTy argTy, NEULive (TUOApp isP grade fUse argUse)) ->
            case matchNeedEvalType sig g f wf fTy (NEULive fUse) of
                Just Refl -> inspectAppOrd sig g f arg wf fTy argTy isP grade (NEULive fUse) argUse
                Nothing -> NAIStuck
        (TyApp fTy argTy, NEUApp isP grade fUse argUse) ->
            case matchNeedEvalType sig g f wf fTy fUse of
                Just Refl -> inspectAppOrd sig g f arg wf fTy argTy isP grade fUse argUse
                Nothing -> NAIStuck
        (TyAppR fTy argTy, NEULive (TUOAppR isP grade fUse argUse)) ->
            case matchNeedEvalType sig g f wf fTy (NEULive fUse) of
                Just Refl -> inspectAppRet sig g f arg wf fTy argTy isP grade (NEULive fUse) argUse
                Nothing -> NAIStuck
        (TyAppR fTy argTy, NEUAppR isP grade fUse argUse) ->
            case matchNeedEvalType sig g f wf fTy fUse of
                Just Refl -> inspectAppRet sig g f arg wf fTy argTy isP grade fUse argUse
                Nothing -> NAIStuck
        _ -> NAIStuck
    ETApp f t -> case (ty, use) of
        (TyTApp fTy kt, NEULive (TUOTApp fUse)) ->
            case matchNeedEvalType sig g f wf fTy (NEULive fUse) of
                Just Refl -> inspectTApp sig g f t wf fTy kt (NEULive fUse)
                Nothing -> NAIStuck
        (TyTApp fTy kt, NEUTApp fUse) ->
            case matchNeedEvalType sig g f wf fTy fUse of
                Just Refl -> inspectTApp sig g f t wf fTy kt fUse
                Nothing -> NAIStuck
    ECoApp f co -> case (ty, use) of
        (TyCoApp fTy ev, NEULive (TUOCoApp fUse)) ->
            case matchNeedEvalType sig g f wf fTy (NEULive fUse) of
                Just Refl -> inspectCoApp sig g f co wf fTy ev (NEULive fUse)
                Nothing -> NAIStuck
        (TyCoApp fTy ev, NEUCoApp fUse) ->
            case matchNeedEvalType sig g f wf fTy fUse of
                Just Refl -> inspectCoApp sig g f co wf fTy ev fUse
                Nothing -> NAIStuck
    ECoAppR f co -> case (ty, use) of
        (TyCoAppR fTy ev, NEULive (TUOCoAppR fUse)) ->
            case matchNeedEvalType sig g f wf fTy (NEULive fUse) of
                Just Refl -> inspectCoAppR sig g f co wf fTy ev (NEULive fUse)
                Nothing -> NAIStuck
        (TyCoAppR fTy ev, NEUCoAppR fUse) ->
            case matchNeedEvalType sig g f wf fTy fUse of
                Just Refl -> inspectCoAppR sig g f co wf fTy ev fUse
                Nothing -> NAIStuck
    ESizeOrdApp f ev -> case (ty, use) of
        (TySizeOrdApp fTy proof, NEULive (TUOSizeOrdApp fUse)) ->
            case matchNeedEvalType sig g f wf fTy (NEULive fUse) of
                Just Refl -> inspectSizeOrdApp sig g f ev wf fTy proof (NEULive fUse)
                Nothing -> NAIStuck
        (TySizeOrdApp fTy proof, NEUSizeOrdApp fUse) ->
            case matchNeedEvalType sig g f wf fTy fUse of
                Just Refl -> inspectSizeOrdApp sig g f ev wf fTy proof fUse
                Nothing -> NAIStuck
    ECase q scrut r alts -> case (ty, use) of
        (TyCase kq scrutTy decl1 args kr arms, NEULive liveUse@(TUOCase _ _ _ _ _)) ->
            case recoverMultTreeBudget sig g e wf ty liveUse of
                Just (RecoveredMultTree (MultAppOrdCase _ m dUse _ tsUse _ _ gq decl2 scrutTree armTrees) sub) ->
                    case matchNeedEvalType sig g scrut wf scrutTy (NEULive (multTreeUsage scrutTree)) of
                        Just Refl -> case tConAppInjKArgs dUse tsUse decl1 args Refl of
                            ConAppEq -> case lookupAlgUnique decl1 decl2 of
                                AlgEq Refl Refl ->
                                    widenInspect sub (inspectCaseOrd sig g q scrut r alts wf kq (Is m) gq decl1 args kr arms scrutTy (NEULive (multTreeUsage scrutTree)) (multOrdArmsUsage armTrees))
                        Nothing -> NAIStuck
                _ -> NAIStuck
        (TyCase kq scrutTy decl1@(LookupAlg ld1 _) args1 kr arms, NEUCase isM gq decl2 args2 scrutUse armsUse) ->
            case (matchNeedEvalType sig g scrut wf scrutTy scrutUse, conPartsKArgs ld1 (typeOfD sig g scrut scrutTy) args1) of
                (Just Refl, Is2 d1Val ts1Val) ->
                    case tConAppInjKArgs d1Val ts1Val decl2 args2 Refl of
                        ConAppEq -> case lookupAlgUnique decl1 decl2 of
                            AlgEq Refl Refl ->
                                inspectCaseOrd sig g q scrut r alts wf kq isM gq decl1 args1 kr arms scrutTy scrutUse armsUse
                _ -> NAIStuck
    ECaseR q idx scrut co r alts -> case (ty, use) of
        (TyCaseR _ (TyCon ldCon lcCon _ _) _ _ ldCase kaCase _ altsTy, NEULive liveUse@(TUOCaseR _ _ _ _ _)) ->
            case scrut of
                ECon dCon iCon tsCon ord xs kos es ->
                    case tConAppInjKArgs dCon tsCon ldCase kaCase Refl of
                        ConAppEq -> case lookupAlgUnique ldCase ldCon of
                            AlgEq Refl Refl ->
                                case (lookupAltsR alts altsTy lcCon, recoverMultTreeBudget sig g e wf ty liveUse) of
                                    (LookupAlt (Is arm) armLookup, Just (RecoveredMultTree tree sub)) ->
                                        case evalTypedNeedStep (TNSCaseR (Is sig) (Is g) (Is q) (Is idx) (Is dCon) (Is iCon) (Is tsCon) (Is ord) (Is xs) (Is kos) (Is es) (Is co) (Is r) (Is alts) ty tree armLookup) of
                                            stepEval -> NAIStep (Is (ECoApp (applyOrd ord arm xs kos es) co)) (TNSLiftSpent (widenEvalStep sub stepEval))
                                    _ -> NAIStuck
        _ -> NAIStuck
    ECaseMatch scrut r yes no -> case (ty, use) of
        (TyCaseMatch scrutTy kr yesTy noTy, NEULive (TUOCaseMatch isQ scrutUse yesUse noUse)) ->
            inspectCaseMatch sig g scrut r yes no wf isQ kr scrutTy yesTy noTy (NEULive scrutUse) yesUse noUse
        (TyCaseMatch scrutTy kr yesTy noTy, NEUCaseMatch isQ scrutUse yesUse noUse) ->
            inspectCaseMatch sig g scrut r yes no wf isQ kr scrutTy yesTy noTy scrutUse yesUse noUse
    ECaseLit scrut r ks arms def -> case (ty, use) of
        (TyCaseLit scrutTy kr valid branches defTy, NEULive (TUOCaseLit isQ scrutUse armsUse)) ->
            case matchNeedEvalType sig g scrut wf scrutTy (NEULive scrutUse) of
                Just Refl -> inspectCaseLit sig g scrut r ks arms def wf isQ kr valid branches defTy scrutTy (NEULive scrutUse) armsUse
                Nothing -> NAIStuck
        (TyCaseLit scrutTy kr valid branches defTy, NEUCaseLit isQ scrutUse armsUse) ->
            case matchNeedEvalType sig g scrut wf scrutTy scrutUse of
                Just Refl -> inspectCaseLit sig g scrut r ks arms def wf isQ kr valid branches defTy scrutTy scrutUse armsUse
                Nothing -> NAIStuck
    ECaseSolo prod arm -> case (ty, use) of
        (TyCaseSolo solo prodTy armTy kr, NEULive (TUOCaseSolo isPm grade prodUse armUse)) ->
            case (matchNeedEvalType sig g prod wf prodTy (NEULive prodUse), matchNeedEvalType sig g arm wf armTy (NEULive armUse)) of
                (Just Refl, Just Refl) -> inspectCaseSolo sig g prod arm wf solo isPm grade prodTy armTy kr (NEULive prodUse) armUse
                _ -> NAIStuck
        (TyCaseSolo solo prodTy armTy kr, NEUCaseSolo isPm grade prodUse armUse) ->
            case (matchNeedEvalType sig g prod wf prodTy prodUse, matchNeedEvalType sig g arm wf armTy (NEULive armUse)) of
                (Just Refl, Just Refl) -> inspectCaseSolo sig g prod arm wf solo isPm grade prodTy armTy kr prodUse armUse
                _ -> NAIStuck
    EIntAdd w a b -> case (ty, use) of
        (TyIntAdd aTy bTy, NEULive (TUOIntAdd aUse bUse)) -> inspectIntAdd sig g w a b wf aTy bTy (NEULive aUse) bUse
        (TyIntAdd aTy bTy, NEUIntAddLeft aUse bUse) -> inspectIntAdd sig g w a b wf aTy bTy aUse bUse
        (TyIntAdd _ bTy, NEUIntAddRight _ bUse) -> case a of
            ELit (LInt n) -> inspectIntAddRight sig g w n b wf bTy bUse
    ELet mp dom rhs body -> case (ty, use) of
        (TyLet kmp kdom rhsTy bodyTy fresh idx, NEULive (TUOLet isP grade rhsUse bodyUse su ltv)) ->
            case matchNeedEvalType sig (ETerm dom : g) body (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) bodyTy (NEULive bodyUse) of
                Just Refl -> inspectLiveLet sig g mp dom rhs body wf kmp kdom rhsTy bodyTy fresh idx isP grade rhsUse (NEULive bodyUse) su ltv
                Nothing -> NAIStuck
        (TyLet kmp kdom rhsTy bodyTy fresh idx, NEULet isP grade rhsUse bodyUse su ltv) ->
            case matchNeedEvalType sig (ETerm dom : g) body (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) bodyTy bodyUse of
                Just Refl -> inspectLiveLet sig g mp dom rhs body wf kmp kdom rhsTy bodyTy fresh idx isP grade rhsUse bodyUse su ltv
                Nothing -> NAIStuck
        (TyLet KMultOne kdom rhsTy bodyTy fresh _, NEUSpent rv _ bodyUse) ->
            case matchNeedEvalType sig (ETerm dom : g) body (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) bodyTy bodyUse of
                Just Refl -> case inspectNeedAuto sig (ETerm dom : g) body (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kdom))) wf) bodyTy bodyUse of
                    NAIAnswer ans -> NAIAnswer (AnsLet ans)
                    NAIStep (Is body') bodyStep -> case letIndexDec TMultOne body' of
                        Just idx' -> NAIStep (Is (ELet TMultOne dom rhs body')) (TNSLetBodySpent kdom rhsTy rv fresh idx' bodyStep)
                        Nothing -> NAIStuck
                    NAIDemand Zero _ _ spine ready -> case spentOneEvalNotDemanded spine ready bodyUse of {}
                    NAIDemand (Succ x') q focus spine ready -> NAIDemand x' (NCLet (eraseTerm rhs) q) (DFocusLet focus) (LetSpineLet spine) (NCRLet ready)
                    NAIStuck -> NAIStuck
                Nothing -> NAIStuck
        _ -> NAIStuck
    _ -> NAIStuck

-- | Alias for 'inspectNeedAuto' exposing the automatic typed step dispatcher.
stepTypedNeed ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfCtx sig g ->
    HasType sig g e a ->
    NeedEvalUse sig g e a d ->
    NeedAutoInspect sig g e a d
stepTypedNeed = inspectNeedAuto

-- ---------------------------------------------------------------------------
-- 4. Closed demand impossibility and erased needProgress bridge
-- ---------------------------------------------------------------------------

-- | Witness that de Bruijn index @x@ is in bounds of context @g@.
type FocusInCtx :: List Entry -> Nat -> Type
data FocusInCtx g x where
    FCHere :: FocusInCtx (e : g) Zero
    FCThere :: FocusInCtx g x -> FocusInCtx (e : g) (Succ x)

-- | Project 'LookupEntry' to 'FocusInCtx'.
lookupToFocus :: LookupEntry g x e -> FocusInCtx g x
lookupToFocus EHere = FCHere
lookupToFocus (EThere l) = FCThere (lookupToFocus l)

-- | Every 'NeedDeepFocus' in a well-typed term targets an in-bounds variable.
deepFocusInCtx :: NeedDeepFocus x e q -> HasType sig g e a -> FocusInCtx g x
deepFocusInCtx (DFocusVar _) (TyVar l) = lookupToFocus l
deepFocusInCtx (DFocusVar _) (TyVarR l) = lookupToFocus l
deepFocusInCtx (DFocusVar _) (TyVarTR l) = lookupToFocus l
deepFocusInCtx (DFocusApp inner) (TyApp fTy _) = deepFocusInCtx inner fTy
deepFocusInCtx (DFocusApp inner) (TyAppR fTy _) = deepFocusInCtx inner fTy
deepFocusInCtx (DFocusTApp inner) (TyTApp fTy _) = deepFocusInCtx inner fTy
deepFocusInCtx (DFocusCoApp inner) (TyCoApp fTy _) = deepFocusInCtx inner fTy
deepFocusInCtx (DFocusCoAppR inner) (TyCoAppR fTy _) = deepFocusInCtx inner fTy
deepFocusInCtx (DFocusSizeOrdApp inner) (TySizeOrdApp fTy _) = deepFocusInCtx inner fTy
deepFocusInCtx (DFocusCase inner) (TyCase _ sTy _ _ _ _) = deepFocusInCtx inner sTy
deepFocusInCtx (DFocusCaseMatch inner) (TyCaseMatch sTy _ _ _) = deepFocusInCtx inner sTy
deepFocusInCtx (DFocusCaseLit inner) (TyCaseLit sTy _ _ _ _) = deepFocusInCtx inner sTy
deepFocusInCtx (DFocusCaseSolo inner) (TyCaseSolo _ pTy _ _) = deepFocusInCtx inner pTy
deepFocusInCtx (DFocusIntAddLeft inner) (TyIntAdd aTy _) = deepFocusInCtx inner aTy
deepFocusInCtx (DFocusIntAddRight inner) (TyIntAdd _ bTy) = deepFocusInCtx inner bTy
deepFocusInCtx (DFocusLet inner) (TyLet _ _ _ bodyTy _ _) = case deepFocusInCtx inner bodyTy of
    FCThere rest -> rest
deepFocusInCtx (DFocusLetRhs inner _) (TyLet _ _ rhsTy _ _ _) = deepFocusInCtx inner rhsTy

-- | A closed well-typed term can never demand a free variable.
closedDeepFocusAbsurd :: NeedDeepFocus x e q -> HasType sig [] e a -> Void
closedDeepFocusAbsurd focus ty = case deepFocusInCtx focus ty of {}

-- | An 'Answer' flattens to an 'RValue' and therefore cannot take a call-by-name 'RStep'.
answerNoRStep :: foreach (e :: RTerm) -> Answer e -> RStep (flatten e) out -> Absurd
answerNoRStep e ans rstep = rValueNoStep (flattenAnswer e ans) rstep

-- | Result of bridging an erased call-by-name 'RStep' ('needProgress') with 'stepTypedNeed'.
type ClosedProgressStep :: Sig -> Expr -> Ty -> Type
data ClosedProgressStep sig e a where
    CPStep ::
        forall {sig} {e} {e'} {a}.
        Is e' ->
        NeedCanStep (eraseTerm e) ->
        TypedNeedStep sig [] e e' a [] ->
        ClosedProgressStep sig e a
    CPBoundary ::
        NeedCanStep (eraseTerm e) ->
        ClosedProgressStep sig e a

{- | Connect erased 'needProgress' directly with 'stepTypedNeed' on a closed
well-typed term under 'NeedEvalUse', refuting both 'NAIAnswer' (via
'answerNoRStep') and 'NAIDemand' (via 'closedDeepFocusAbsurd').
-}
stepClosedFromProgress ::
    foreach (sig :: Sig) (e :: Expr) ->
    HasType sig [] e a ->
    NeedEvalUse sig [] e a [] ->
    RStep (flatten (eraseTerm e)) out ->
    ClosedProgressStep sig e a
stepClosedFromProgress sig e ty use rstep =
    let erasedStep = needProgress (eraseTerm e) rstep
     in case stepTypedNeed sig [] e EmptyCtx ty use of
            NAIAnswer ans -> case answerNoRStep (eraseTerm e) ans rstep of {}
            NAIDemand _ _ focus _ _ -> case closedDeepFocusAbsurd focus ty of {}
            NAIStep isE' step -> CPStep isE' erasedStep step
            NAIStuck -> CPBoundary erasedStep

-- ---------------------------------------------------------------------------
-- 5. Automatic multi-step evaluator closing over typedNeedPreserveStar
-- ---------------------------------------------------------------------------

-- | Outcome of automatic multi-step call-by-need evaluation within budget @bound@.
type NeedAutoResult :: Sig -> List Entry -> Expr -> Ty -> UsageCtx -> Type
data NeedAutoResult sig g e a bound where
    NARAnswer ::
        forall {sig} {g} {e} {e'} {a} {bound}.
        Is e' ->
        NeedEvalState sig g e' a bound ->
        TypedNeedTrace sig g e e' a bound ->
        NeedStepsTo (eraseTerm e) (eraseTerm e') ->
        Answer (eraseTerm e') ->
        NeedSoundResult (eraseTerm e) (eraseTerm e') ->
        NeedAutoResult sig g e a bound
    NARFuel ::
        forall {sig} {g} {e} {e'} {a} {bound}.
        Is e' ->
        NeedEvalState sig g e' a bound ->
        TypedNeedTrace sig g e e' a bound ->
        NeedStepsTo (eraseTerm e) (eraseTerm e') ->
        NeedAutoResult sig g e a bound
    NARBoundary ::
        forall {sig} {g} {e} {e'} {a} {bound}.
        Is e' ->
        NeedEvalState sig g e' a bound ->
        TypedNeedTrace sig g e e' a bound ->
        NeedStepsTo (eraseTerm e) (eraseTerm e') ->
        NeedAutoResult sig g e a bound

-- | Intermediate trace accumulator so 'typedNeedPreserveStar' runs once in O(N).
type AutoTraceBuild :: Sig -> List Entry -> Expr -> Ty -> UsageCtx -> Type
data AutoTraceBuild sig g e a bound where
    ATBAnswer ::
        forall {sig} {g} {e} {e'} {a} {bound}.
        Is e' ->
        TypedNeedTrace sig g e e' a bound ->
        Answer (eraseTerm e') ->
        AutoTraceBuild sig g e a bound
    ATBFuel ::
        forall {sig} {g} {e} {e'} {a} {bound}.
        Is e' ->
        TypedNeedTrace sig g e e' a bound ->
        AutoTraceBuild sig g e a bound
    ATBBoundary ::
        forall {sig} {g} {e} {e'} {a} {bound}.
        Is e' ->
        TypedNeedTrace sig g e e' a bound ->
        AutoTraceBuild sig g e a bound

buildAutoTrace ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    Nat ->
    WfCtx sig g ->
    HasType sig g e a ->
    NeedEvalUse sig g e a d ->
    AutoTraceBuild sig g e a d
buildAutoTrace sig g e fuel wf ty use =
    case sameLenR (needEvalUseLen use) of
        Is dVal ->
            let initSt = NeedEvalState ty use (subCtxRefl dVal)
             in case stepTypedNeed sig g e wf ty use of
                    NAIAnswer ans -> ATBAnswer (Is e) (TNTNil initSt) ans
                    NAIStep (Is mid) step -> case fuel of
                        Zero -> ATBFuel (Is e) (TNTNil initSt)
                        Succ fuel' -> case typedNeedPreserve step of
                            (NeedEvalState midTy midUse stepSub, _) ->
                                case buildAutoTrace sig g mid fuel' wf midTy midUse of
                                    ATBAnswer isEnd restTrace ans -> ATBAnswer isEnd (TNTCons step restTrace stepSub) ans
                                    ATBFuel isEnd restTrace -> ATBFuel isEnd (TNTCons step restTrace stepSub)
                                    ATBBoundary isEnd restTrace -> ATBBoundary isEnd (TNTCons step restTrace stepSub)
                    NAIDemand _ _ _ _ _ -> ATBBoundary (Is e) (TNTNil initSt)
                    NAIStuck -> ATBBoundary (Is e) (TNTNil initSt)

-- | Iterate 'stepTypedNeed' up to @fuel@ steps, closing over 'typedNeedPreserveStar' and 'needSound'.
runTypedNeedAuto ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    Nat ->
    WfCtx sig g ->
    HasType sig g e a ->
    NeedEvalUse sig g e a d ->
    NeedAutoResult sig g e a d
runTypedNeedAuto sig g e fuel wf ty use =
    case buildAutoTrace sig g e fuel wf ty use of
        ATBAnswer (Is end) fullTrace ans ->
            case typedNeedPreserveStar fullTrace of
                (finalSt, fullEdges) ->
                    NARAnswer (Is end) finalSt fullTrace fullEdges ans (needSound (eraseTerm e) (eraseTerm end) fullEdges ans)
        ATBFuel isEnd fullTrace ->
            case typedNeedPreserveStar fullTrace of
                (finalSt, fullEdges) -> NARFuel isEnd finalSt fullTrace fullEdges
        ATBBoundary isEnd fullTrace ->
            case typedNeedPreserveStar fullTrace of
                (finalSt, fullEdges) -> NARBoundary isEnd finalSt fullTrace fullEdges

{- | Fully automatic closed-program call-by-need operational preservation and
soundness from a typing derivation alone (via 'checkMultAppTree',
'stepTypedNeed', 'typedNeedPreserveStar', and 'needSound').
-}
evalClosedMultAppTree ::
    foreach (sig :: Sig) (e :: Expr) ->
    Nat ->
    HasType sig [] e a ->
    Maybe (NeedAutoResult sig [] e a [])
evalClosedMultAppTree sig e fuel ty =
    case checkMultAppTree sig [] e ty of
        Nothing -> Nothing
        Just (CheckedMultAppTree [] tree) ->
            Just (runTypedNeedAuto sig [] e fuel EmptyCtx ty (NEULive (multTreeUsage tree)))
        Just (CheckedMultAppTree (_ : _) tree) -> case typedUsageLen (multTreeUsage tree) of {}
